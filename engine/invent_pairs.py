"""For reciprocal reads, fit an elimination index to the measured dependency graph."""
from functools import lru_cache
from itertools import permutations

from invention import need
from translations import literals


def repair_pairs(lab):
    q = lab.task
    need(q.op == 'term/count' and q.args[1].op == 'term/dom_functions', 'not a map')
    f, dom, condition = q.args
    domain, codomain = dom.args
    need(domain is codomain and domain.op == 'term/dom_integers' and
         condition.op == 'term/forall', 'not a universally constrained self-map')
    i, indexed, clause = condition.args
    need(indexed is domain and i is not f and clause.op == 'term/and', 'not pointwise')
    inv, guard = clause.args
    slot = lab.t('index', f, i)
    need(inv is lab.t('eq', lab.t('index', f, slot), i), 'no reciprocal equality')
    features = [i]
    def local(t):
        lab.m.pay('locality')
        if t is slot:
            return False
        need(t is not f and t.op not in ('term/count', 'term/forall', 'term/exists',
             'term/minimum', 'term/maximum', 'term/total'), 'nonlocal guard')
        independent = all([local(c) for c in t.args])
        if independent and t.op in ('term/floordiv', 'term/mod', 'term/add', 'term/sub', 'term/mul'):
            if t not in features:
                features.append(t)
        return independent
    local(guard)
    items = lab.run.finite(domain, {})
    n = len(items)
    need(0 < n <= 128, 'map size limit')
    keys = [i.args[0].atom, f.args[0].atom]
    allowed = {}
    coordinates = {}
    for x in items:
        env = {keys[0]: x}
        coordinates[x] = {'u'+str(k): lab.apply(c, **env) for k,c in enumerate(features)}
        allowed[x] = {y for y in items if lab.apply(guard, **{**env, keys[1]: {x:y}}) is True}
    edges = {x: sorted(y for y in items if x in allowed[y] and y in allowed[x]) for x in items}

    def candidates():
        slots = [lab.var('u'+str(k)) for k in range(len(features))]
        yield from slots
        factors = sorted({1, *literals(guard, lab.m)})
        # If literal multipliers fail, try observed coordinate cardinalities.
        # This works even when the task never states the shorter dimension.
        lab.m.pay('feature_sizes', n * len(features))
        cardinalities = {len({coordinates[x]['u'+str(k)] for x in items}) for k in range(len(features))}
        for c in factors + sorted(cardinalities.difference(factors)):
            for a,b in permutations(slots, 2):
                z = lab.t('mul', b, lab.const(c))
                for op in ('add', 'sub'):
                    yield lab.t(op, a, z)

    def project(order):
        open_set = set()
        peak = 0
        used = set()
        for x in order:
            lab.m.pay('crossing', 1+len(edges[x]))
            used.add(x)
            open_set.discard(x)
            open_set.update(y for y in edges[x] if y not in used)
            peak = max(peak, len(open_set))
        return peak

    width = project(items)
    def verify(tree):
        inverse = {}
        for x in items:
            pos = lab.apply(tree, **coordinates[x])
            if pos in inverse or not 0 <= pos < n:
                return dict(coordinate=x, position=pos, previous=inverse.get(pos))
            inverse[pos] = x
        peak = project([inverse[j] for j in range(n)])
        if peak >= width:
            return dict(unimproved_peak=peak)
    tree = lab.discover('compact reindexing', dict(obstruction='indirect reciprocal read',
                        initial_width=width, inputs=[str(k) for k in range(len(features))]),
                        candidates(), verify,
                        'A checked bijection of the finite domain reduces the number of open '
                        'neighbours. Reciprocal choices are tested at both endpoints.')
    order = sorted(items, key=lambda x: lab.apply(tree, **coordinates[x]))
    pos = {x: k for k,x in enumerate(order)}
    neighbours = [[1 << pos[y] for y in edges[x]] for x in order]
    from psolve.base_objects import show
    lab.detail.update(width=project(order), features=[show(t) for t in features])
    @lru_cache(None)
    def solve(mask):
        lab.m.pay('residual', 3)
        if not mask:
            return 1
        bit = mask & -mask
        total = 0
        for other in neighbours[bit.bit_length()-1]:
            lab.m.pay('pair', 3)
            if mask & other:
                total += solve(mask & ~(bit | other))
        return total
    result = solve((1 << n)-1)
    lab.detail['residuals'] = solve.cache_info().currsize
    return result
