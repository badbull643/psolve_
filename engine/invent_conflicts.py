"""Infer collision keys from all legal and illegal pairs of distinct slots."""
from itertools import combinations, permutations, product
from invention import need


def solve_conflicts(lab, p):
    n = len(p.coords)
    need(1 < n <= 28 and all(len(c[0]) <= 2 for c in p.checks), 'not binary')
    unary = [[] for _ in range(n)]
    binary = {}
    for clause in p.checks:
        scope = clause[0]
        if len(scope)==1:
            unary[scope[0]].append(clause)
        elif scope:
            binary.setdefault(scope, []).append(clause)
    options = [[v for v in range(n) if all(p.valid(c, {i: p.choices[v]}) for c in unary[i])]
               for i in range(n)]
    cells = [(i,v) for i in range(n) for v in options[i]]
    # Symmetric rows in the adjacency relation are stored only once.
    bad = set()
    for i,j in combinations(range(n),2):
        for x,y in product(options[i], options[j]):
            lab.m.pay('binary_pair')
            if x == y or not all(p.valid(c, {i:p.choices[x],j:p.choices[y]})
                                 for c in binary.get((i,j), ())):
                bad.add((i,x,j,y))
    need(bad, 'no collision to compress')
    index, value = lab.var('position'), lab.var('choice')
    def primitives():
        yield index
        yield value
        for a,b in ((value,index), (index,value)):
            for w in range(1, 5):
                delta = b if w == 1 else lab.t('mul', lab.const(w), b)
                for op in ('add','sub'):
                    yield lab.t(op, a, delta)
    keys, missing = [], bad.copy()
    def candidates():
        for term in primitives():
            yield lab.t('tuple', *keys, term)
    def evaluate(term, cell):
        return lab.apply(term, position=cell[0], choice=p.choices[cell[1]])

    def verify(tree):
        # A feature is retained only if it explains a missing conflict and
        # never discards a legal pair. The next tree extends this partial cover.
        groups, hit = {}, set()
        term = tree.args[-1]
        for j,y in cells:
            k = evaluate(term, (j,y))
            group = groups.setdefault(k, [])
            for i,x in group:
                lab.m.pay('pair_check')
                if i == j:
                    continue
                if (i,x,j,y) not in bad:
                    return dict(would_exclude=[i,x,j,y])
                hit.add((i,x,j,y))
            group.append((j,y))
        if missing.intersection(hit):
            missing.difference_update(hit)
            keys.append(term)
        if missing:
            return dict(missed=min(missing), remaining=len(missing))
    op = lab.discover('conflict signatures', dict(obstruction='distinct future bans', conflicts=len(bad)),
                      candidates(), verify, 'Exhaustive on distinct positions after unary filtering. '
                      'Two choices conflict iff one of their corresponding keys agrees.', adaptive=True)
    # Compile the actual B tuple to a bit set of forbidden future cells.
    groups, codes = {}, {}
    for i,x in cells:
        codes[i,x] = list(enumerate(evaluate(op, (i,x))))
        for key in codes[i,x]:
            lab.m.pay('group')
            groups[key] = groups.get(key,0) | (1 << (i*n+x))
    bans = {}
    for i,x in cells:
        bans[i,x] = 0
        for key in codes[i,x]:
            lab.m.pay('compile', (n*n+63)//64)
            bans[i,x] |= groups[key]
    # Use the reversal orbit only if it is an automorphism of the full relation.
    lab.m.pay('reflection', len(cells)+len(bad))
    reflect = all(n-1-x in options[i] for i,x in cells) and all(
        (i,n-1-x,j,n-1-y) in bad for i,x,j,y in bad)
    lab.detail.update(keys=len(keys), reflected=reflect)
    def count(i, free):
        lab.m.pay('slice', 2)
        if i == n:
            return 1
        choices = (free >> (i*n)) & ((1 << n)-1)
        answer = 0
        while choices:
            bit = choices & -choices
            choices -= bit
            x = bit.bit_length()-1
            lab.m.pay('branch', 4 + (n*n+63)//64)
            if i == 0 and reflect and x > n-1-x:
                continue
            weight = 2 if i == 0 and reflect and x < n-1-x else 1
            answer += weight * count(i+1, free & ~bans[i,x])
        return answer
    return count(0, sum(1 << (i*n+x) for i,x in cells))


def hyperedges(lab, p):
    """Compress a long-lived ternary conflict relation into a set generator."""
    need(p.task.op == 'term/maximum' and p.objective.op == 'term/card', 'not cardinality')
    required, forbidden, edges = set(), set(), set()
    for clause in p.checks:
        scope = clause[0]
        need(len(scope)<=3, 'higher arity')
        for bits in product((False,True), repeat=len(scope)):
            if p.valid(clause, dict(zip(scope, bits))):
                continue
            if len(scope)==1:
                (forbidden if bits[0] else required).add(scope[0])
            else:
                need(len(scope)==3 and all(bits), 'not a pure forbidden triple')
                edges.add(scope)
    need(edges and not required.intersection(forbidden), 'no consistent conflict hypergraph')
    def candidates():
        x, y = lab.var('a'), lab.var('b')
        yield x
        yield y
        for c in range(1,5):
            for op in ('add', 'sub'):
                for a,b in ((x,y),(y,x)):
                    base = lab.t(op, a, b)
                    yield base if c == 1 else lab.t('div', base, lab.const(c))
                    if c > 1:
                        yield lab.t(op, lab.t('mul', lab.const(c), a), b)
    def generate(tree):
        for i,j in combinations(range(len(p.coords)), 2):
            lab.m.pay('image_pair', 2)
            z = lab.apply(tree, a=p.coords[i], b=p.coords[j])
            if z in p.positions and p.positions[z] not in (i,j):
                yield tuple(sorted((i,j,p.positions[z])))
    def verify(tree):
        found = set()
        for edge in generate(tree):
            if edge not in edges:
                return dict(spurious=edge)
            found.add(edge)
        if found != edges:
            return dict(missing=min(edges-found), covered=len(found))
    op = lab.discover('conflict generator', dict(obstruction='long-lived ternary reads', edges=len(edges)),
                      candidates(), verify, 'All local truth tables were enumerated. The generated set '
                      'of unordered triples equals the full forbidden relation in both directions.')
    n = len(p.coords)
    lab.m.pay('table', n*n)
    blocked = [[0]*n for _ in range(n)]
    for edge in generate(op):
        for x,y,z in permutations(edge):
            lab.m.pay('completion')
            blocked[x][y] |= 1 << z
    chosen = tuple(sorted(required))
    free = (1 << n)-1
    for x in required | forbidden:
        free &= ~(1 << x)
    for x,y in combinations(chosen, 2):
        lab.m.pay('propagate', 2)
        mask = blocked[x][y]
        need(not any(mask & (1 << z) for z in chosen), 'inconsistent forced choices')
        free &= ~mask
    best = chosen
    def search(prefix, remaining):
        nonlocal best
        lab.m.pay('branch', 4)
        if len(prefix)>len(best):
            best = prefix
        while len(prefix)+remaining.bit_count()>len(best):
            bit = remaining & -remaining
            remaining -= bit
            i = bit.bit_length()-1
            nxt = remaining
            lab.m.pay('propagate', 4+len(prefix)*(2+(n+63)//64))
            for j in prefix:
                nxt &= ~blocked[i][j]
            search(prefix+(i,),nxt)
    search(chosen, free)
    lab.detail.update(witness=[p.coords[i] for i in best])
    return len(best)
