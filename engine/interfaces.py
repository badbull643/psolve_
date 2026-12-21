"""Finite counting by checked dependency projections.

Supplied generic operations, inspired by the N-series and V112/V188. No
family names, parameter names, expected answers or generator dependencies.
A fold may discard a coordinate only after its last possible read. Equal
summaries have identical outstanding tests, aggregate updates and choices.
"""
from collections import Counter
from itertools import chain

import own_cases as C
from psolve.base_objects import Arena
from psolve.universal_discovery import Meter, Exhausted


def require(test, reason):
    if not test:
        raise C.Unsupported(reason)


def name(x):
    require(x.op == 'term/var', 'expected variable')
    return x.args[0].atom


class Reader(C.Run):
    """A terminal check sees additive summaries in place of their subtrees."""
    def __init__(self, m):
        super().__init__(m)
        self.summary = {}

    def value(self, node, env):
        if node in self.summary:
            self.m.pay('read_summary')
            return self.summary[node]
        return super().value(node, env)


class Projection:
    def __init__(self, task, cap, *, arena=None):
        self.m = Meter(cap) if arena is None else arena.m
        if self.m is None or self.m.cap - self.m.paid != cap:
            raise ValueError('projection needs the remaining arena budget')
        self.r = Reader(self.m)
        self.arena = Arena(self.m) if arena is None else arena
        self.witnesses = []
        self.task = task
        self.stats = dict(states=0, merges=0, transitions=0, peak=0, discarded=0)
        self.checks, self.fields, self.final = [], [], []

    def domain(self):
        require(self.task.op in ('term/count', 'term/maximum', 'term/minimum'), 'requires a finite fold')
        x, d, *rest = self.task.args
        cond = rest[-1]
        self.objective = rest[0] if len(rest) == 2 else None
        self.cardinality = None
        self.var = name(x)
        self.subset = d.op == 'term/dom_subsets'
        self.unique = d.op == 'term/dom_permutations'
        mapping = d.op in ('term/dom_functions', 'term/dom_colourings')
        require(self.subset or self.unique or mapping or d.op == 'term/dom_sequences', 'no product representation')
        items = self.r.finite(d.args[0], {})
        require(all(type(i) is int for i in items) and len(set(items)) == len(items),
                'requires distinct integer elements')
        self.choices = (False, True) if self.subset else tuple(items)
        if mapping:
            if d.op == 'term/dom_functions':
                self.choices = tuple(self.r.finite(d.args[1], {}))
            else:
                colours = self.r.value(d.args[1], {})
                require(type(colours) is int and 0 <= colours <= 4096, 'colour dimension')
                self.choices = range(colours)
        n = len(items) if self.subset or self.unique or mapping else self.r.value(d.args[1], {})
        require(type(n) is int and 0 <= n <= 512, 'product dimension')
        self.coords = tuple(items) if self.subset or mapping else tuple(range(n))
        self.positions = {k: i for i, k in enumerate(self.coords)}
        if self.subset:
            self.cardinality = self.r.value(d.args[1], {})
            if self.cardinality is not None:
                require(type(self.cardinality) is int, 'invalid subset size')
                self.fields.append((None, [1] * n))
        if self.objective is not None:
            require(self.subset, 'needs an additive objective')
            self.objective = C.plan(self.arena, self.objective)
            self.additive(self.objective)
        return C.plan(self.arena, cond)

    def bindings(self, t, env):
        kind, v, enum, body, condition = t.args
        key, d = name(v), enum.args[0]
        require(key != self.var, 'shadowed object')
        if d.op == 'term/var' and name(d) == self.var and self.subset:
            source = ((c, self.positions[c]) for c in self.coords)
        else:
            require(d.op == 'term/dom_integers', 'nonliteral binder domain')
            source = ((c, None) for c in self.r.finite(d, env))
        for c, guard in source:
            self.m.pay('bind')
            yield dict(env, **{key: c}), guard

    def reads(self, t, env, positions):
        """Conservative support, including reads skipped by short-circuiting."""
        self.m.pay('support')
        if t.op == 'term/var':
            require(name(t) != self.var, 'whole object read')
        elif t.op in ('term/index', 'term/member'):
            target, index = t.args if t.op == 'term/index' else t.args[::-1]
            require(name(target) == self.var and self.subset == (t.op == 'term/member'), 'indirect read')
            c = self.r.value(index, env)
            require(type(c) is int, 'noninteger coordinate')
            if c in self.positions:
                positions.add(self.positions[c])
            else:
                require(self.subset, 'out of range')
        elif t.op == 'prog/fold':
            require(t.args[0].atom in ('forall', 'exists'), 'nonlocal fold')
            for local, guard in self.bindings(t, env):
                if guard is not None:
                    positions.add(guard)
                self.reads(t.args[4], local, positions)
        else:
            for child in t.args:
                if child.kind == 'apply':
                    self.reads(child, env, positions)

    def additive(self, t):
        """Recognise only independent per-element contributions. Fail closed."""
        self.m.pay('analyse')
        if t.op == 'term/card' and name(t.args[0]) == self.var:
            self.fields.append((t, [1] * len(self.coords)))
            self.m.pay('components', len(self.coords))
        elif t.op == 'prog/fold':
            kind, v, enum, body, cond = t.args
            require(kind.atom in ('count', 'total') and name(enum.args[0]) == self.var
                    and name(v) != self.var, 'dependent summary')
            values = []
            for c in self.coords:
                local = {name(v): c}
                ok = True if cond.op == 'term/const' and cond.args[0].atom is None else self.r.value(cond, local)
                require(type(ok) is bool, 'condition')
                value = 0 if not ok else 1 if kind.atom == 'count' else self.r.value(body, local)
                require(type(value) is int, 'nonintegral contribution')
                values.append(value)
            self.fields.append((t, values))
        elif t.op == 'term/var':
            raise C.Unsupported('free object in summary')
        else:
            for child in t.args:
                if child.kind == 'apply':
                    self.additive(child)

    def split(self, t, env, guards=()):
        self.m.pay('split')
        if t.op == 'term/and':
            for child in t.args:
                self.split(child, env, guards)
        elif t.op == 'prog/fold' and t.args[0].atom == 'forall':
            for local, guard in self.bindings(t, env):
                self.split(t.args[4], local, guards if guard is None else guards + (guard,))
        elif self.subset and not env and t.op != 'term/member':
            # Only use an aggregate when the entire clause is reconstructible.
            before = len(self.fields)
            try:
                self.additive(t)
            except C.Unsupported:
                del self.fields[before:]
                self.local(t, env, guards)
            else:
                self.final.append(t)
        else:
            self.local(t, env, guards)

    def local(self, t, env, guards):
        scope = set(guards)
        self.reads(t, env, scope)
        self.checks.append((tuple(sorted(scope)), guards, t, env, {}))

    def valid(self, clause, assigned):
        scope, guards, t, env, cache = clause
        self.m.pay('test', 1 + len(scope))
        key = tuple(assigned[i] for i in scope)
        if key not in cache:
            if any(not assigned[g] for g in guards):
                return True
            obj = (frozenset(self.coords[i] for i in scope if assigned[i])
                   if self.subset else {self.coords[i]: assigned[i] for i in scope})
            ok = self.r.value(t, dict(env, **{self.var: obj}))
            require(type(ok) is bool, 'not a predicate')
            cache[key] = ok
        return cache[key]

    def synthesize(self, indices, last, freq, library, *, examples=()):
        """Find a smallest live set by testing B predicates of two scalars.

        A rejected deletion carries a specific pending read. Historical
        predicates get priority but must re-discharge the entire obligation.
        The verifier only needs a variable until its final syntactic use.
        """
        from itertools import permutations
        names = ('step', 'position', 'frequency', 'last')
        def forms():
            yield from library
            yield ['lt', 'step', 'step']         # try discarding everything
            for op in ('eq', 'lt', 'le'):
                for x, y in permutations(names, 2):
                    yield [op, x, y]
        def env(k, pos, i):
            return dict(step=k, position=pos, frequency=freq[i], last=last[i])
        def evaluate(rule, k, pos, i):
            return self.r.value(rule, env(k, pos, i)) is True
        # Keep the complete trace even when the fold later runs out of work.
        seen = set()
        self.witnesses = witnesses = list(examples)
        seeded = len(witnesses)
        first = None
        self.stats.update(counterexamples=seeded, tested=0)
        a = self.arena
        for form in forms():
            require(len(form) == 3 and form[0] in ('lt', 'eq', 'le') and
                    all(x in names for x in form[1:]), 'invalid projection program')
            if tuple(form) in seen:
                continue
            seen.add(tuple(form))
            self.stats['tested'] += 1
            rule = a.call('term/' + form[0], *(a.call('term/var', a.datum(x)) for x in form[1:]))
            conflict = next((j for j, (k, pos, i, need) in enumerate(witnesses)
                             if evaluate(rule, k, pos, i) != need), None)
            if conflict is not None:
                if conflict < seeded:
                    self.stats['shared_rejections'] = self.stats.get('shared_rejections', 0) + 1
                continue
            for k in range(len(indices)):
                for pos, i in enumerate(indices[:k + 1]):
                    need = last[i] > k
                    if evaluate(rule, k, pos, i) != need:
                        witnesses.append((k, pos, i, need))
                        if first is None:
                            first = dict(step=k, coordinate=i, last=last[i], must_retain=need)
                        self.stats.update(counterexamples=len(witnesses), first_witness=first)
                        break
                else:
                    continue
                break
            else:
                self.stats.update(projection=form, reused=form in library)
                return lambda k, pos, i: evaluate(rule, k, pos, i)
        raise C.Unsupported('no verified representation')

    def count(self, order, forget, library, observation=None):
        if self.arena.rows.get(self.task.ref.slot) is not self.task:
            self.task = self.arena.unpack(Arena(self.m).pack(self.task))
        condition = self.domain()
        self.split(condition, {})
        n = len(self.coords)
        freq = Counter(chain.from_iterable(c[0] for c in self.checks))
        indices = list(range(n))
        if isinstance(order, tuple):
            require(all(type(i) is int for i in order) and sorted(order) == indices, 'order')
            indices = list(order)
        elif order == 'reverse':
            indices.reverse()
        elif order == 'connected':
            indices.sort(key=lambda i: (-freq[i], i))
        else:
            require(order == 'forward', 'order')
        pos = {i: k for k, i in enumerate(indices)}
        ends = [[] for _ in indices]
        last = None if forget and observation is not None else dict(pos)
        for clause in self.checks:
            if not clause[0]:
                if not self.valid(clause, {}):
                    require(self.objective is None, 'empty optimum')
                    return 0
                continue
            end = max(pos[i] for i in clause[0])
            ends[end].append(clause)
            if last is not None:
                for i in clause[0]:
                    last[i] = max(last[i], end)
        self.stats.update(clauses=len(self.checks), fields=len(self.fields), coordinates=n, order=indices)
        if last is None:
            from observations import plan
            scopes = (tuple(pos[i] for i in c[0]) for c in self.checks)
            schedule = plan(self.m, n, scopes, observation, self.stats)
        else:
            self.stats['last_read'] = [last[i] for i in indices]
            keep = self.synthesize(indices, last, freq, library) if forget else lambda k, pos, i: True
        # Counter values are multiplicities. Only retained coordinates, the
        # unused-choice constraint and additive fields can affect a suffix.
        layer = {((), 0, (0,) * len(self.fields)): 1}
        kept = ()
        for k, i in enumerate(indices):
            if last is None:
                live = tuple(indices[p] for p in schedule[k])
            else:
                live = tuple(j for j in kept + (i,) if keep(k, pos[j], j))
            self.m.pay('projection', 1 + len(kept))
            self.stats['discarded'] += len(kept) + 1 - len(live)
            new = Counter()
            for (values, used, totals), ways in layer.items():
                self.m.pay('state', 1 + len(kept))
                self.stats['states'] += 1
                assigned = dict(zip(kept, values))
                for j, x in enumerate(self.choices):
                    self.m.pay('choice')
                    if self.unique and used & (1 << j):
                        continue
                    assigned[i] = x
                    if not all(self.valid(c, assigned) for c in ends[k]):
                        continue
                    self.m.pay('extend', 2 + len(live) + len(totals) + ways.bit_length() // 64)
                    updated = tuple(s + field[i] for s, (_, field) in zip(totals, self.fields)) if x else totals
                    key = (tuple(assigned[j] for j in live), used | (1 << j) if self.unique else 0, updated)
                    self.stats['transitions'] += 1
                    if key in new:
                        self.stats['merges'] += 1
                    new[key] += ways
            kept, layer = live, new
            self.stats['peak'] = max(self.stats['peak'], len(layer))
        result = 0 if self.objective is None else None
        for (_, _, totals), ways in layer.items():
            self.m.pay('return', 1 + len(totals))
            self.r.summary = {t: v for (t, _), v in zip(self.fields, totals)}
            if self.cardinality is not None and totals[0] != self.cardinality:
                continue
            if not all(self.r.value(test, {}) is True for test in self.final):
                continue
            if self.objective is None:
                result += ways
            else:
                value = self.r.value(self.objective, {})
                require(type(value) is int, 'noninteger objective')
                combine = max if self.task.op == 'term/maximum' else min
                result = value if result is None else combine(result, value)
        require(result is not None, 'empty optimum')
        return result


def evaluate(task, cap, order, forget=True, library=(), observation=None):
    p = Projection(task, cap)
    try:
        answer = p.count(order, forget, library, observation)
        return dict(status='done', value=answer, work=p.m.paid, trace=p.stats)
    except Exhausted:
        return dict(status='too_costly', work=cap, trace=p.stats)
    except (C.Unsupported, ZeroDivisionError, KeyError, IndexError, TypeError, ValueError) as exc:
        return dict(status='unsupported', reason=str(exc), work=p.m.paid, trace=p.stats)
