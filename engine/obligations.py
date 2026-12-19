"""Recover finite subproblems from failed jobs without access to the grader.

Adapted from the V114 interval idea and V194 necessary-support obligations.
Only necessary conditions justify restrictions. A union must cover every arm.
"""
from collections import Counter
from fractions import Fraction

import invention
import own_cases as C
import prefix_fold
import vocabulary as V
from bound_methods import Lab
from psolve import base_objects as B, base_engine
from psolve.program_kernel import Invalid
from psolve.universal_discovery import Meter, Exhausted


def clauses(t):
    if t.op == 'term/and':
        for c in t.args:
            yield from clauses(c)
    else:
        yield t


def integer(x):
    if type(x) is not int:
        raise C.Unsupported('integer needed')
    return x


def literal(t):
    if t.op == 'term/const':
        return t.args[0].atom


def affine(t, axes, meter):
    """Return constant and sparse coefficients in the active coordinates."""
    meter.pay('affine_read')
    if t in axes:
        return 0, {axes[t]: 1}
    if type(literal(t)) is int:
        return literal(t), {}
    if t.op == 'term/neg':
        c, a = affine(t.args[0], axes, meter)
        return -c, {i: -v for i, v in a.items()}
    if t.op not in ('term/add', 'term/sub', 'term/mul'):
        raise C.Unsupported('nonlinear guard')
    (c, a), (d, b) = [affine(x, axes, meter) for x in t.args]
    meter.pay('affine_combine', len(a)+len(b)+1)
    if t.op == 'term/mul':
        if a and b:
            raise C.Unsupported('cross term')
        if b:
            c, a, d = d, b, c
        return c*d, {i: d*v for i, v in a.items() if d*v}
    sign = 1 if t.op == 'term/add' else -1
    for i, v in b.items():
        a[i] = a.get(i, 0)+sign*v
    return c+sign*d, {i: v for i, v in a.items() if v}


def inequalities(a, cond, axes, opaque):
    for part in clauses(cond):
        a.m.pay('read_guard')
        if part.op not in ('term/le', 'term/lt', 'term/eq'):
            opaque.append(part)
            continue
        try:
            c, row = affine(a.call('term/sub', *part.args), axes, a.m)
        except C.Unsupported:
            opaque.append(part)
            continue
        if not row:
            opaque.append(part)
        else:
            yield -c-int(part.op == 'term/lt'), row
            if part.op == 'term/eq':
                yield c, {i: -v for i, v in row.items()}


def propagate(lab, rows, box, evidence):
    """Project a necessary inequality using the least possible other terms.

    A learned plan selects (constraint, coordinate) requests to issue first.
    Never trust its indices, coefficients, bounds or completeness.
    """
    m = lab.a.m
    steps = [(j, i) for j, (_, row) in enumerate(rows) for i in row]
    m.pay('request_index', 1+len(steps))
    shape = invention.digest([len(box), [sorted((i, 1 if v > 0 else -1)
                                                for i, v in row.items()) for _, row in rows]])
    evidence['shape'] = shape
    saved = lab.data['plans'].get(shape)
    pending = lab.data['pending'].get(shape)
    if saved and lab.mode not in ('fixed', 'direct'):
        preferred = [tuple(p) for p in saved['order']]
        if all(p in steps for p in preferred):
            steps = list(dict.fromkeys(preferred+steps))
            evidence['replayed'] = True
    elif pending and lab.mode not in ('fixed', 'direct'):
        steps.sort(key=lambda p: p[1] not in pending['open_axes'])
        evidence['prior_failure'] = pending['task']
    order = []
    # Terminate even for inconsistent constraints that shrink indefinitely.
    for _ in range(len(box)+1):
        changed = False
        for j, i in steps:
            limit, row = rows[j]
            m.pay('bound_obligation', len(row)+1)
            rest = 0
            for h, coeff in row.items():
                if h != i:
                    edge = box[h][int(coeff < 0)]
                    if edge is None:
                        break
                    rest += coeff*edge
            else:
                k = row[i]
                side = int(k > 0)
                # For negative coefficients ask the same question about -x.
                old = box[i][side]
                if old is not None and k*old+rest <= limit:
                    continue
                cut = lab.cut((limit, rest, abs(k)), len(row) > 1)
                box[i][side] = cut if side else -cut
                changed = True
                if len(order) < 65:
                    order.append([j, i])
                lo, hi = box[i]
                if lo is not None and hi is not None and lo > hi:
                    return False
        if not changed:
            break
    evidence.update(order=order, open_axes=[i for i, b in enumerate(box) if None in b])
    return True


def union_support(lab, axes, box, opaque, rows, evidence):
    """Split an outstanding disjunction with the other guards in scope.

    Take a hull only if every possible arm is bounded. The caller enumerates
    that hull once with the entire original predicate, even for overlapping arms.
    """
    a = lab.a
    pending = [(box, opaque, rows)]
    hull = None
    branches = 0
    while pending:
        current, constraints, inherited = pending.pop()
        a.m.pay('split_obligation', 1+len(current)+len(constraints)+len(inherited))
        if all(None not in pair for pair in current):
            if hull is None:
                hull = [pair[:] for pair in current]
            else:
                for target, (lo, hi) in zip(hull, current):
                    target[0] = min(target[0], lo)
                    target[1] = max(target[1], hi)
            continue
        choice = next((part for part in constraints if part.op == 'term/or'), None)
        if choice is None:
            return
        for arm in choice.args:
            branches += 1
            a.m.pay('branch', 1+len(current)+len(constraints)+len(inherited))
            child = [pair[:] for pair in current]
            remaining = [c for c in constraints if c is not choice]
            guards = inherited+list(inequalities(a, arm, axes, remaining))
            if propagate(lab, guards, child, {}):
                pending.append((child, remaining, guards))
    evidence['branches'] = branches
    evidence['open_axes'] = []
    return hull if hull is not None else [[1, 0] for _ in box]


def count_scoped(lab, rows, box, evidence):
    """Two prefixes with the same row sums have exactly the same completions.

    Count suffixes once per projected vector. On the final coordinate each
    remaining inequality is an interval, so only its checked endpoint is needed.
    Never call this with even one untranslated guard.
    """
    meter = lab.a.m
    if any(lo > hi for lo, hi in box):
        return 0
    order = sorted(range(len(box)), key=lambda i: box[i][1]-box[i][0])
    states = {(0,)*len(rows): 1}
    peak = 1
    for axis in order[:-1]:
        lo, hi = box[axis]
        after = Counter()
        for partial, ways in states.items():
            for v in range(lo, hi+1):
                meter.pay('project_rows', 1+len(rows)*2+ways.bit_length()//64)
                key = tuple(prev+row.get(axis, 0)*v for prev, (_, row) in zip(partial, rows))
                after[key] += ways
        states = after
        peak = max(peak, len(states))
    i = order[-1]
    answer = 0
    for partial, ways in states.items():
        lo, hi = box[i]
        for rest, (limit, row) in zip(partial, rows):
            meter.pay('residual_guard', 3)
            k = row.get(i, 0)
            if k == 0:
                if rest > limit:
                    hi = lo-1
                    break
            elif k*(hi if k > 0 else lo)+rest > limit:
                cut = lab.cut((limit, rest, abs(k)), len(row) > 1)
                if k > 0:
                    hi = min(hi, cut)
                else:
                    lo = max(lo, -cut)
            if lo > hi:
                break
        meter.pay('aggregate', 2+ways.bit_length()//64)
        answer += ways*max(0, hi-lo+1)
    evidence['projection'] = dict(axes=order, peak=peak, rows=len(rows))
    return answer


def polynomial(t, x, m):
    m.pay('polynomial_scope')
    if t is x or type(literal(t)) is int:
        return True
    if t.op == 'term/pow':
        k = literal(t.args[1])
        return type(k) is int and 0 <= k <= 16 and polynomial(t.args[0], x, m)
    return (t.op in ('term/add', 'term/sub', 'term/mul', 'term/neg')
            and all(polynomial(c, x, m) for c in t.args))


def divisor_bound(run, x, lo, pred):
    # For integer P and d = x+b, P(x) = P(-b) mod d. A nonzero remainder
    # bounds |d|. Require positive divisor throughout the original domain.
    for part in clauses(pred):
        if part.op != 'term/eq':
            continue
        for mod, zero in (part.args, part.args[::-1]):
            if mod.op != 'term/mod' or type(literal(zero)) is not int or literal(zero) != 0:
                continue
            p, d = mod.args
            try:
                b, row = affine(d, {x: 0}, run.m)
            except C.Unsupported:
                continue
            if row != {0: 1} or lo+b <= 0 or not polynomial(p, x, run.m):
                continue
            value = integer(run.value(p, {x.args[0].atom: -b}))
            if value:
                run.evidence['divisor'] = dict(offset=b, remainder=value)
                return abs(value)-b


class Exact(C.Run):
    """Run the existing B fold interpreter recursively on restricted domains."""
    def __init__(self, lab, vocabulary, evidence):
        super().__init__(lab.a.m)
        self.a, self.lab, self.vocabulary, self.evidence = lab.a, lab, vocabulary, evidence
        self.powers = {}

    def const(self, x):
        return self.a.call('term/const', self.a.atom(x))

    def reuse(self, expr, x):
        # Only use a promoted V2 definition whose expansion is identical
        # in this arena. The independent equality check uses the original.
        if expr not in self.powers:
            self.powers[expr] = None
            for name in sorted(V.available(self.vocabulary)):
                self.m.pay('lookup_power')
                if len(self.vocabulary['definitions'][name]['inputs']) != 1:
                    continue
                try:
                    tree = V.compile_term(self.vocabulary, self.a, self.a.call(name, x), self.m)
                except Invalid:
                    continue
                if tree is expr:
                    self.powers[expr] = tree
                    self.evidence.setdefault('v2_calls', []).append(name)
                    break
        return self.powers[expr] or expr

    def inverse(self, x, lo, pred, env):
        """Exact inverse of a positive power over the nonnegative integers."""
        if lo < 0:
            return
        for part in clauses(pred):
            if part.op != 'term/eq':
                continue
            for expr, rhs in (part.args, part.args[::-1]):
                if not prefix_fold.independent(rhs, x, self.m):
                    continue
                if expr.op == 'term/pow' and expr.args[0] is x:
                    k = literal(expr.args[1])
                    if type(k) is not int or not 1 <= k <= 32:
                        continue
                elif expr.op != 'term/mul' or expr.args != (x, x):
                    continue
                target = integer(self.value(rhs, env))
                test = self.reuse(expr, x)
                def apply(i):
                    return self.value(test, {x.args[0].atom: i})
                left, right = lo, max(1, lo)
                while apply(right) < target:
                    right *= 2
                while left < right:
                    mid = (left+right)//2
                    if apply(mid) < target:
                        left = mid+1
                    else:
                        right = mid
                self.evidence['inversions'] = self.evidence.get('inversions', 0)+1
                # The singleton may still fail. The parent checks every conjunct.
                return left

    def fold(self, t, env):
        kind, x, enum, body, pred = t.args
        d = enum.args[0]
        if kind.atom not in ('count', 'total', 'exists', 'maximum', 'minimum'):
            return super().fold(t, env)
        tupled = d.op == 'term/dom_tuples'
        domains = d.args if tupled else (d,)
        if not domains or any(c.op != 'term/dom_integers' for c in domains):
            return super().fold(t, env)
        box = [[self.value(t, env) for t in c.args] for c in domains]
        linear_count = tupled and kind.atom == 'count'
        if all(None not in pair for pair in box) and not linear_count:
            return super().fold(t, env)
        if any(v is not None and type(v) is not int for pair in box for v in pair):
            raise C.Unsupported('non-integer endpoint')
        if not tupled and box[0][0] is not None:
            lo = box[0][0]
            root = self.inverse(x, lo, pred, env)
            if root is not None:
                box[0] = [root, root]
            else:
                box[0][1] = divisor_bound(self, x, lo, pred)
        if linear_count or any(None in pair for pair in box):
            axes = ({self.a.call('term/index', x, self.const(i)): i for i in range(len(box))}
                    if tupled else {x: 0})
            opaque = []
            rows = list(inequalities(self.a, pred, axes, opaque))
            if rows:
                if not propagate(self.lab, rows, box, self.evidence):
                    # Empty product. No coordinate has to be enumerated.
                    box = [[1, 0] for _ in box]
            if any(None in pair for pair in box) and any(t.op == 'term/or' for t in opaque):
                support = union_support(self.lab, axes, box, opaque, rows, self.evidence)
                if support is not None:
                    box = support
            if any(None in pair for pair in box):
                if (not tupled and box[0][0] is not None and
                        (kind.atom == 'exists' or (kind.atom == 'minimum' and body is x))):
                    return super().fold(t, env)
                raise C.Unsupported('missing finite support')
        if linear_count and rows and not opaque:
            self.evidence['box'] = box
            return count_scoped(self.lab, rows, box, self.evidence)
        self.m.pay('restrict', len(box))
        if 'box' not in self.evidence:
            self.evidence['box'] = box
        parts = [self.a.call('term/dom_integers', self.const(lo), self.const(hi)) for lo, hi in box]
        domain = self.a.call('term/dom_tuples', *parts) if tupled else parts[0]
        child = self.a.call('prog/fold', kind, x, self.a.call('prog/enumerate', domain), body, pred)
        return super().fold(child, env)


def resolve(mission, cap, data, vocabulary, mode, task):
    meter = Meter(cap)
    a = B.Arena(meter)
    lab = Lab(a, data, mode, task)
    evidence = dict(samples=lab.samples, trace=lab.trace)
    out = dict(name='obligations', status='no_candidate', evidence=evidence)
    try:
        q = base_engine.mission_task(a, mission)
        tree = base_engine.freeze_params(a, q.args[0], a.value(q.args[1]))
        program = C.plan(a, tree)
        if tree.op == 'term/count' and tree.args[1].op == 'term/dom_sequences':
            evidence['request'] = 'prefix summaries'
            answer, evidence['projection'] = prefix_fold.count(program, meter)
        else:
            evidence['request'] = 'finite support'
            answer = Exact(lab, vocabulary, evidence).value(program, {})
        if isinstance(answer, Fraction) and answer.denominator == 1:
            answer = int(answer)
        if type(answer) not in (int, bool):
            raise C.Unsupported('no scalar result')
        out.update(status='candidate', kind='computed', answer=answer)
    except Exhausted:
        out['reason'] = 'obligation budget'
    except (Invalid, C.Unsupported, C.NotYet, ArithmeticError, ValueError, IndexError, RecursionError) as exc:
        out['reason'] = str(exc) or type(exc).__name__
    if 'reason' in out:
        evidence['reason'] = out['reason']
    return dict(out, paid=meter.paid, ledger=dict(meter.count))
