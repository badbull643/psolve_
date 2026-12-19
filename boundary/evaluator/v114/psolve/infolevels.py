"""V112 · how much information an operation uses: the engine checks the classification itself.

An operation uses no information about the objects if renaming the underlying elements before or after it gives the
same result. Levels, from least to most information:
  1  natural:     commutes with every function on the elements (only rearranges: shape and positions)
  2  equality:    commutes with every bijection, but not with every function (it compares elements)
  3  order:       commutes only with order-preserving bijections (it uses the order)
  4  specific:    uses the elements' values (arithmetic, residues, ...)

Two experiments:
- classify(op): the level of an operation, tested on small domains (all bijections, sampled functions).
- equivariant_census(n, m, k): every map A^m -> A^k (|A| = n) that commutes with all bijections, counted exactly
  (orbit-stabiliser method, cross-checked by brute force where small), against the maps generated at level 1 (index
  maps: output j = input sigma(j)) and at level 2 (index maps chosen by the equality pattern of the input). The
  container representation theorem predicts level-1 = natural maps; the census finds for which n level 2 is all of
  the equivariant maps (the extra maps for small n use the size of the domain: "the one element not in the input").
"""
import itertools, random

# ---------------------------------------------------------------- 1 · the level of an operation
def _apply_elem(g, x):
    """Apply an element map g inside a structure (tuples, frozensets, lists of these, plain elements)."""
    if isinstance(x, tuple): return tuple(_apply_elem(g, y) for y in x)
    if isinstance(x, frozenset): return frozenset(_apply_elem(g, y) for y in x)
    if isinstance(x, list): return [_apply_elem(g, y) for y in x]
    if isinstance(x, int) and not isinstance(x, bool): return g[x]
    return x

def _commutes(op, inputs, g, out_is_data=True):
    for x in inputs:
        try:
            a = op(_apply_elem(g, x)); b = _apply_elem(g, op(x)) if out_is_data else op(x)
        except Exception:
            return False
        if a != b: return False
    return True

def classify(op, make_inputs, n=5, out_is_data=True, samples=60, rng=None):
    """Return (level, name). make_inputs(n, rng) gives sample inputs over the domain range(n)."""
    rng = rng or random.Random(1)
    inputs = make_inputs(n, rng)
    perms = [dict(enumerate(p)) for p in itertools.permutations(range(n))]
    if not all(_commutes(op, inputs, g, out_is_data) for g in perms[:120]):
        order_bij = [dict(enumerate(range(n)))]                  # the only order-preserving bijection of range(n) ...
        # ... so test order use with order-preserving injections into a larger range instead
        inj = [dict(enumerate(sorted(rng.sample(range(3 * n), n)))) for _ in range(30)]
        if all(_commutes(op, inputs, g, out_is_data) for g in inj): return 3, 'order'
        return 4, 'specific'
    funcs = [{i: rng.randrange(n) for i in range(n)} for _ in range(samples)]
    if all(_commutes(op, inputs, g, out_is_data) for g in funcs): return 1, 'natural'
    return 2, 'equality'

def _tuples(n, rng, m=4): return [tuple(rng.randrange(n) for _ in range(m)) for _ in range(40)]
def _sets(n, rng): return [frozenset(rng.sample(range(n), rng.randint(0, n))) for _ in range(40)]
def _pairs_of_sets(n, rng): return [(frozenset(rng.sample(range(n), rng.randint(0, n))), frozenset(rng.sample(range(n), rng.randint(0, n)))) for _ in range(40)]

VERB_SAMPLES = {
    'swap two entries': (lambda x: (x[1], x[0]) + x[2:], _tuples, True),
    'rotate': (lambda x: x[1:] + x[:1], _tuples, True),
    'reverse a sequence': (lambda x: x[::-1], _tuples, True),
    'shift (drop the first term)': (lambda x: x[1:], _tuples, True),
    'pair (duplicate)': (lambda x: (x, x), _tuples, True),
    'project': (lambda x: x[0], _tuples, True),
    'collect (apply to each)': (lambda x: tuple((y, y) for y in x), _tuples, True),
    'group (positions by equal value)': (lambda x: frozenset(frozenset(i for i in range(len(x)) if x[i] == v) for v in set(x)), _tuples, False),
    'remove duplicates': (lambda x: frozenset(x), _tuples, True),
    'union': (lambda p: p[0] | p[1], _pairs_of_sets, True),
    'count (cardinality)': (lambda s: len(s), _sets, False),
    'equal?': (lambda x: x[0] == x[1], _tuples, False),
    'sort': (lambda x: tuple(sorted(x)), _tuples, True),
    'maximum': (lambda x: max(x), _tuples, True),
    'sum': (lambda x: sum(x), _tuples, False),
    'difference of terms': (lambda x: tuple(b - a for a, b in zip(x, x[1:])), _tuples, False),
    'residue mod 3': (lambda x: tuple(y % 3 for y in x), _tuples, False),
}

def verb_levels():
    return {nm: classify(op, mk, out_is_data=od) for nm, (op, mk, od) in VERB_SAMPLES.items()}

# ---------------------------------------------------------------- 2 · the census of maps A^m -> A^k that use no information
def _patterns(m):
    """Equality patterns of m positions (set partitions), as canonical label tuples (restricted growth strings)."""
    out = []
    def rec(prefix, mx):
        if len(prefix) == m: out.append(tuple(prefix)); return
        for v in range(mx + 2): rec(prefix + [v], max(mx, v))
    rec([], -1)
    return out

def census(n, m, k):
    """Counts of maps A^m -> A^k (|A| = n): equivariant (orbit-stabiliser), level 2 (pattern-dependent index maps),
    level 1 (index maps). Patterns with more blocks than n do not occur."""
    pats = [p for p in _patterns(m) if max(p) + 1 <= n]
    eq_count = 1; l2 = 1
    for p in pats:
        blocks = max(p) + 1
        # stabiliser of a representative fixes its `blocks` elements and permutes the other n - blocks freely;
        # its fixed points in A are the block elements, plus the single other element when n - blocks == 1
        fixed = blocks + (1 if n - blocks == 1 else 0)
        eq_count *= fixed ** k
        l2 *= blocks ** k
    l1 = m ** k
    return dict(equivariant=eq_count, level2=l2, level1=l1)

def brute_equivariant(n, m, k):
    """Brute force (small cases only): all functions A^m -> A^k commuting with every permutation of A."""
    dom = list(itertools.product(range(n), repeat=m)); cod = list(itertools.product(range(n), repeat=k))
    perms = [dict(enumerate(p)) for p in itertools.permutations(range(n))]
    if len(cod) ** len(dom) > 3 * 10 ** 6: return None
    cnt = 0
    for vals in itertools.product(cod, repeat=len(dom)):
        f = dict(zip(dom, vals))
        if all(f[tuple(g[a] for a in x)] == tuple(g[b] for b in f[x]) for g in perms for x in dom): cnt += 1
    return cnt

def report():
    lines = ['Information levels of the verbs (tested on small domains):']
    for nm, (lvl, name) in verb_levels().items(): lines.append(f'  {nm}: level {lvl} ({name})')
    lines.append('Census of maps A^m -> A^k that commute with every renaming (equivariant), against what the generators give:')
    for (n, m, k) in [(2, 1, 1), (2, 2, 1), (3, 2, 1), (2, 1, 2), (3, 1, 2), (2, 2, 2)]:
        c = census(n, m, k); b = brute_equivariant(n, m, k)
        lines.append(f'  n={n}, m={m}, k={k}: equivariant {c["equivariant"]} (brute force {b}), level 2 {c["level2"]}, level 1 {c["level1"]}')
    for m, k in [(2, 1), (2, 2), (3, 1), (3, 2)]:
        row = []
        for n in range(1, 8):
            c = census(n, m, k); row.append(f'n={n}: {"=" if c["equivariant"] == c["level2"] else "extra " + str(c["equivariant"] - c["level2"])}')
        first = next((n for n in range(1, 30) if all(census(N, m, k)['equivariant'] == census(N, m, k)['level2'] for N in range(n, n + 6))), None)
        lines.append(f'  m={m}, k={k}: ' + ', '.join(row) + f'; level 2 is everything from n = {first} on')
    return '\n'.join(lines)

if __name__ == '__main__':
    print(report())
