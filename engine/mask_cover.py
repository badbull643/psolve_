"""Weighted exact covers for reciprocal assignments with arbitrary binary conflicts.

The graph is derived from the predicate. Splitting uses actual connected
components of the remaining conflict graph, with no ordering assumption.
"""
from functools import lru_cache
from itertools import combinations_with_replacement
import operator

from invention import need
from mask_relations import clauses, integer, interval
import mask_programs as programs

CMP = dict(lt=operator.lt, le=operator.le, eq=operator.eq, ne=operator.ne)


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b


def cover(lab, incident, conflict, weights, target, allowed):
    """Return a polynomial counting covers by their summed tile weights."""
    words = (len(conflict)+63)//64
    splits = 0
    pairs_only = all(v.bit_count() == 2 for v, _ in weights)

    @lru_cache(None)
    def summary(mask):
        if not mask:
            return 0, 0
        lab.m.pay('union', words+1)
        i = next(bits(mask))
        rest, reach = summary(mask ^ (1 << i))
        return rest | weights[i][0], reach | conflict[i]

    @lru_cache(None)
    def solve(active, remaining):
        nonlocal splits
        lab.m.pay('residual', words+1)
        if not remaining:
            return (1,)
        if summary(active)[0] != remaining:
            return ()
        pivot = next(bits(remaining))
        choices = active & incident[pivot]
        if not choices:
            return ()
        # A component must contain all tiles touching any of its vertices.
        component = choices
        while component != active:
            lab.m.pay('closure', words)
            larger = summary(component)[1] & active
            if larger == component:
                break
            component = larger
        result = [0]*(target+1)
        if component != active:
            splits += 1
            vertices = summary(component)[0]
            if pairs_only and vertices.bit_count() % 2:
                return ()
            left = solve(component, vertices)
            if not left:
                return ()
            right = solve(active ^ component, remaining ^ vertices)
            for i, a in enumerate(left):
                for j, b in enumerate(right[:target+1-i]):
                    lab.m.pay('coefficient')
                    result[i+j] += a*b
        else:
            for z in bits(choices):
                vertices, w = weights[z]
                lab.m.pay('select', words+1)
                if w <= target:
                    child = solve(active & ~conflict[z], remaining ^ vertices)
                    for i, c in enumerate(child[:target+1-w]):
                        lab.m.pay('coefficient')
                        result[i+w] += c
        while result and result[-1] == 0:
            result.pop()
        return tuple(result)

    histogram = solve(allowed, (1 << len(incident))-1)
    lab.detail.update(mask_plan='weighted cover', components=splits, residuals=solve.cache_info().currsize,
                      tiles=len(conflict), viable=allowed.bit_count())
    return histogram[target] if target < len(histogram) else 0


def comparisons(lab, atoms, ports, tiles, domain, i, n):
    """Compile comparisons over two directed assignments by tabulating columns."""
    full = (1 << len(tiles))-1
    lab.m.pay('orientations', len(tiles))
    tables = {}

    def index(t):
        need(t in ports or t.op == 'term/const', 'not a single coordinate comparison')
        if t in ports:
            return ports.index(t)
        return 4, integer(lab, t)

    tests = [(CMP[t.op[5:]], *map(index, t.args)) for t in atoms]

    @lru_cache(None)
    def column(op, a, b, rev):
        lab.m.pay('column_test', len(tiles))
        mask = 0
        for z, pair in enumerate(tiles):
            def val(p):
                return p[1] if isinstance(p, tuple) else pair[(p-2)^rev]
            if op(val(a), val(b)):
                mask |= 1 << z
        return mask

    need(domain.op == 'term/dom_integers', 'missing inner interval')
    # All inner indices are dereferenced in the compiled representation.
    # Never quietly intersect an out-of-bounds source range with the axis.
    for x in range(n):
        lo, hi = [integer(lab, t, {i.args[0].atom: x}) for t in domain.args]
        need(lo > hi or 0 <= lo <= hi < n, 'inner range outside coordinate domain')
        tables[x] = lo, hi

    def get(x, y, rev):
        lo, hi = tables[x]
        gate = column(operator.le, (4, lo), 2, rev) & column(operator.le, 2, (4, hi), rev)
        def bind(p):
            return (4, (x, y)[p]) if p in (0, 1) else p
        lab.m.pay('bind_edge', len(tests)+1)
        return gate, [column(op, bind(a), bind(b), rev) for op, a, b in tests]
    return full, get


def reciprocal(lab):
    p, domain, predicate = lab.task.args
    lower, high = interval(lab, domain.args[0])
    need(lower == 0 and high < 40, 'requires zero-based coordinates of size at most 48')
    n = high+1
    index = lambda v: lab.t('index', p, v)
    unary, pairs, count = [], [], None
    has_inverse = False
    for clause in clauses(predicate):
        if clause.op == 'term/eq' and clause.args[0].op == 'term/count':
            need(count is None, 'more than one aggregate')
            u, d, body = clause.args[0].args
            lo, hi = interval(lab, d)
            target = integer(lab, clause.args[1])
            need(u is not p and 0 <= lo <= hi < n and 0 <= target <= n, 'aggregate domain')
            count = (u, lo, hi, body)
            continue
        need(clause.op == 'term/forall', 'requires local constraints')
        i, d, body = clause.args
        need(i is not p and interval(lab, d) == (0, high), 'requires full outer range')
        for t in clauses(body):
            if t is lab.t('eq', index(index(i)), i) or t is lab.t('eq', i, index(index(i))):
                has_inverse = True
            elif t.op == 'term/forall':
                j, subdomain, term = t.args
                need(j not in (p, i), 'shadowed binding')
                pairs.append((i, j, subdomain, term))
            else:
                unary.append((i, t))
    need(has_inverse and pairs, 'needs reciprocal assignments and binary constraints')
    if count is None:
        target = 0

    def local(t, var):
        if t is index(var) or t is var:
            return
        if t.op == 'term/const':
            integer(lab, t)
            return
        need(t.op[5:] in (*CMP, 'add', 'sub', 'neg', 'and', 'or', 'not'), 'nonlocal tile label')
        for c in t.args:
            local(c, var)
    for i, t in unary:
        local(t, i)
    if count:
        local(count[3], count[0])

    def holds(x, y, i, term):
        v = lab.run.value(term, {i.args[0].atom: x, p.args[0].atom: {x:y}})
        need(type(v) is bool, 'non-Boolean test')
        return v

    tiles, weights = [], []
    incident = [0]*n
    for x, y in combinations_with_replacement(range(n), 2):
        directions = [(x, y)] if x == y else [(x, y), (y, x)]
        lab.m.pay('tile')
        if not all(holds(a, b, i, t) for a, b in directions for i, t in unary):
            continue
        w = 0
        if count:
            u, lo, hi, body = count
            w = sum(holds(a, b, u, body) for a, b in directions if lo <= a <= hi)
        for v in (x, y):
            incident[v] |= 1 << len(tiles)
        tiles.append((x, y))
        weights.append(((1 << x) | (1 << y), w))
    conflict = [incident[x] | incident[y] for x, y in tiles]
    allowed = (1 << len(tiles))-1
    for i, j, d, term in pairs:
        atoms, tree = programs.synthesize(lab, term, lab.memory)
        full, get = comparisons(lab, atoms, (i, index(i), j, index(j)), tiles, d, i, n)
        for z, (x, y) in enumerate(tiles):
            bad = 0
            for a, b in ((x, y), (y, x)):
                for rev in (0, 1):
                    valid, args = get(a, b, rev)
                    bad |= valid & programs.apply(lab, tree, args, full)
            if bad >> z & 1:
                allowed &= ~(1 << z)
            conflict[z] |= bad
            lab.m.pay('symmetrize', bad.bit_count())
            for other in bits(bad):
                conflict[other] |= 1 << z
    return cover(lab, incident, conflict, weights, target, allowed)
