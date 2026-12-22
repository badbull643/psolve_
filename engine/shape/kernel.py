"""Exact cover of an integer interval. A researcher may choose partitions,
never a leaf value, a domain, or a stopping certificate.

Inside each cell i = start + step*t, 0 <= t < length, numbers are integer
polynomials in t. A predicate must be constant over the ENTIRE cell.
"""
from math import comb

from inquiry.spaces import require, statement, UNSUPPORTED
from inquiry.lab import identity
from openlab.machine import VM, Fault, size
from psolve import base_objects as B
from psolve.universal_discovery import Exhausted, Meter


# Splits in the order the cover visits them. The boundary replays them with
# its own arithmetic. Longer covers are still computed but travel without one.
CERTIFICATE = 'integer_cover/v1'
CERTIFICATE_LIMIT = 20000


def take_certificate(evidence):
    """Detach the proof from the evidence kept in reports and journals."""
    return evidence.pop('certificate', None) if type(evidence) is dict else None


def poly(xs):
    require(type(xs) in (tuple, list) and 0 < len(xs) <= 13, 'degree limit')
    require(all(type(v) is int and v.bit_length() <= 512 for v in xs), 'coefficient limit')
    k = len(xs)
    while k > 1 and xs[k-1] == 0:
        k -= 1
    return tuple(xs[:k])


def number(x):
    require(type(x) is tuple, 'expected an integer polynomial')
    return x


def truth(x):
    require(type(x) is bool, 'expected a predicate')
    return x


def combine(a, b, op, m):
    number(a)
    number(b)
    m.pay('shape_algebra', len(a)*len(b))
    if op == 'mul':
        out = [0]*(len(a)+len(b)-1)
        for i, v in enumerate(a):
            for j, w in enumerate(b):
                out[i+j] += v*w
    else:
        out = [0]*max(len(a), len(b))
        out[:len(a)] = a
        for j, w in enumerate(b):
            out[j] += w if op == 'add' else -w
    return poly(out)


def bounds(p, n):
    # Interval enclosure using nonnegative powers. Loose bounds cost further
    # questions, never permission to skip an uncertain branch.
    lo = hi = p[0]
    for j, v in enumerate(p[1:], 1):
        edge = v*(n-1)**j
        lo += min(0, edge)
        hi += max(0, edge)
    return lo, hi


def at(p, i):
    v = 0
    for x in reversed(p):
        v = v*i+x
    return v


def integrate(p, n, m):
    # Newton's forward expansion and the hockey-stick identity. This is a
    # polynomial by construction. Samples are used only to change basis.
    m.pay('shape_difference', 2*len(p)**2)
    row = [at(p, j) for j in range(len(p))]
    answer = 0
    for k in range(1, len(p)+1):
        answer += row[0]*comb(n, k)
        row = [b-a for a, b in zip(row, row[1:])]
    return answer


class Question(Exception):
    def __init__(self, op, p, d=0, other=None):
        self.op, self.p, self.d, self.other = op, p, d, other

    def observe(self, t):
        v = at(self.p, t)
        if self.other is not None:
            return v//at(self.other, t)
        if self.d:
            return v % self.d
        if self.op in ('lt', 'abs'):
            return int(v < 0)
        if self.op == 'le':
            return int(v <= 0)
        return int(v == 0)


def expression(node, var, x, n, m):
    m.pay('shape_node')
    op = node.op[5:]
    args = node.args
    if op == 'var':
        require(node is var, 'free variable')
        return x
    if op == 'const':
        v = args[0].atom
        return v if type(v) is bool else poly([v])

    if op == 'count' and var is not None:
        from .projection import project
        return project(node,var,x,n,m)

    def read(i):
        return expression(args[i], var, x, n, m)

    require(op in ('if','and','or','not','neg','abs','mul','add','sub','lt',
                   'le','eq','ne','mod','floordiv','pow'), 'unsupported scalar '+op)
    a = read(0)
    if op == 'if':
        return read(1 if truth(a) else 2)
    if op == 'and':
        return truth(a) and truth(read(1))
    if op == 'or':
        return truth(a) or truth(read(1))
    if op == 'not':
        return not truth(a)
    number(a)
    if op == 'neg':
        return tuple(-v for v in a)
    if op == 'abs':
        lo, hi = bounds(a, n)
        if lo < 0 < hi:
            raise Question(op, a)
        return a if lo >= 0 else tuple(-v for v in a)
    b = number(read(1))
    if op in ('add','sub','mul'):
        return combine(a, b, op, m)
    if op == 'pow':
        require(len(b) == 1 and 0 <= b[0] <= 12, 'power outside kernel')
        p = (1,)
        for _ in range(b[0]):
            p = combine(p, a, 'mul', m)
        return p
    if op in ('mod','floordiv'):
        den, top = bounds(b, n)
        require(den > 0, 'need positive divisor')
        if len(b) == 1:
            d = b[0]
            if all(v % d == 0 for v in a[1:]):
                return (a[0] % d,) if op == 'mod' else poly([v//d for v in a])
        lo, hi = bounds(a, n)
        corners = {v//w for v in (lo, hi) for w in (den, top)}
        if len(corners) == 1:
            q = (corners.pop(),)
            if op == 'floordiv':
                return q
            return combine(a, combine(q, b, 'mul', m), 'sub', m)
        if len(b) == 1:
            raise Question(op, a, b[0])
        raise Question('quotient', a, other=b)
    diff = combine(a, b, 'sub', m)
    lo, hi = bounds(diff, n)
    if op == 'lt' and (hi < 0 or lo >= 0):
        return hi < 0
    if op == 'le' and (hi <= 0 or lo > 0):
        return hi <= 0
    if op in ('eq','ne') and (lo == hi or hi < 0 or lo > 0):
        return (lo == hi == 0) == (op == 'eq')
    raise Question(op, diff)


def partition(question, cell, policy, m, ev):
    start, step, n = cell
    p = question.p
    info = dict(op=question.op, start=start, step=step, length=n,
                d=question.d, slope=p[1] if len(p)>1 else 0, degree=len(p)-1)
    if len(ev['questions']) < 12:
        ev['questions'].append(info)
    if question.op not in ev['obstructions']:
        ev['obstructions'].append(question.op)
    if 'residual' in ev:
        ev['residual'] = dict(info, coefficients=list(p))
    env = {'$'+key: value for key, value in info.items()}

    def observe(i):
        if type(i) is not int or not 0 <= i < n:
            raise Fault()
        m.pay('shape_probe', len(p)+len(question.other or ()))
        return question.observe(i)

    # Observations influence the proposed partition only. Nonmonotone
    # signals and misleading guesses cannot invalidate a successful cover.
    action = VM(m, 16000, observe).run(policy, env)
    require(type(action) is list and len(action) == 2, 'no splitting question')
    kind, k = action
    require(type(k) is int and 0 < k, 'invalid split')
    if kind == 'cut':
        require(k < n, 'empty cut')
        parts = [(start, step, k), (start+k*step, step, n-k)]
    else:
        require(kind == 'stride' and 2 <= k <= 128, 'invalid stride')
        k = min(k,n)  # omit empty residue classes when the cell is short
        m.pay('shape_residues', k)
        parts = [(start+j*step, step*k, 1+(n-1-j)//k) for j in range(k)]
    info['action'] = action
    ev['tree'].append([kind, k])
    ev['splits'] += 1
    return parts


def evaluate(tree, policy, m, ev):
    require(tree.op in ('term/total','term/count','term/minimum','term/maximum',
                        'term/exists','term/forall'), 'need finite fold')
    op = tree.op[5:]
    var, dom, *body, guard = tree.args
    require(dom.op == 'term/dom_integers', 'need integer range')
    lo, hi = [number(expression(t, None, None, 1, m))[0] for t in dom.args]
    require(max(abs(lo),abs(hi)).bit_length() <= 48, 'range limit')
    ev.update(root=op, interval=[lo,hi])
    queue = [(lo, 1, hi-lo+1)] if hi >= lo else []
    total = covered = 0
    best = None
    while queue:
        m.pay('shape_cell')
        start, step, n = cell = queue.pop()
        x = (start,step) if n > 1 else (start,)
        try:
            include = truth(expression(guard, var, x, n, m))
            if include and body:
                p = number(expression(body[0], var, x, n, m))
                if op == 'total':
                    total += integrate(p,n,m)
                else:
                    # Coefficients of one sign imply monotonicity on t >= 0.
                    if min(p[1:],default=0) < 0 < max(p[1:],default=0):
                        raise Question('extremum', p)
                    choose = min if op == 'minimum' else max
                    v = choose(p[0], at(p,n-1))
                    best = v if best is None else choose(best,v)
            elif include:
                total += n
        except Question as q:
            require(n > 1 and ev['splits'] < 4096, 'partition limit')
            queue.extend(reversed(partition(q,cell,policy,m,ev)))
            continue
        covered += n
        ev['cells'] += 1
        ev['tree'].append(0)
    ev['covered'] = covered
    require(covered == max(0,hi-lo+1), 'incomplete cover')
    if op in ('minimum','maximum'):
        require(best is not None, 'empty extrema')
        return best
    if op == 'forall':
        return total == covered
    if op == 'exists':
        return total > 0
    return total


def attempt(mission, policy, cap, *, explain=False, prepared=None):
    m = Meter(cap)
    ev = dict(questions=[], obstructions=[], cells=0, splits=0, tree=[])
    if explain:
        ev['residual'] = None
    result = dict(name='shape', status='no_candidate', evidence=ev)
    try:
        require(mission.get('kind') == 'evaluate', 'need evaluation')
        if prepared is None:
            a = B.Arena(m)
            tree = statement(a, mission)
            ev['task'] = identity(a,tree)
        else:
            m.pay('shape_input')
            tree, ev['task'] = prepared
        m.pay('shape_policy', size(policy))
        answer = evaluate(tree, policy, m, ev)
        result.update(status='candidate', answer=answer, kind='computed')
    except (Exhausted, Fault, TypeError, *UNSUPPORTED) as exc:
        result['reason'] = 'shape budget' if isinstance(exc, Exhausted) else str(exc)[:120] or 'declined'
    tree = ev.pop('tree')
    if result['status'] == 'candidate' and len(tree) <= CERTIFICATE_LIMIT:
        ev['certificate'] = dict(kind=CERTIFICATE, tree=tree)
    return dict(result, paid=m.paid, ledger=dict(m.count))
