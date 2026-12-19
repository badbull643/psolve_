"""Typed object spaces: the only vocabulary an encoding uses to say what the objects of a problem are.

An encoding builds its objects from these constructors. The type tells the solver which general operations
apply (enumeration, sampling, neighbours for local search, element removal for structure discovery) without
anyone writing problem-specific features.
"""
import itertools, math, random

class Space:
    kind = 'space'
    finite = True
    def __iter__(self): raise NotImplementedError
    def size(self): return None          # number of objects, or None if infinite / unknown
    def sample(self, rng): raise NotImplementedError
    def neighbours(self, x, rng, k=8): return []
    def describe(self): return self.kind

# ---------------------------------------------------------------- integers
class Integers(Space):
    kind = 'integers'
    def __init__(self, lo=None, hi=None):
        self.lo, self.hi = lo, hi
        self.finite = lo is not None and hi is not None
    def __iter__(self):
        if self.lo is not None and self.hi is not None: yield from range(self.lo, self.hi + 1)
        elif self.lo is not None: yield from itertools.count(self.lo)
        elif self.hi is not None: yield from itertools.count(self.hi, -1)
        else:
            yield 0
            for k in itertools.count(1): yield k; yield -k
    def size(self): return (self.hi - self.lo + 1) if self.finite else None
    def sample(self, rng):
        lo = self.lo if self.lo is not None else -10 ** 6
        hi = self.hi if self.hi is not None else 10 ** 6
        return rng.randint(lo, hi)
    def neighbours(self, x, rng, k=8):
        out = [x + d for d in (-1, 1, -2, 2)]
        return [y for y in out if (self.lo is None or y >= self.lo) and (self.hi is None or y <= self.hi)]
    def describe(self): return f'integers({self.lo}, {self.hi})'

# ---------------------------------------------------------------- subsets of a finite ground set
class Subsets(Space):
    kind = 'subsets'
    def __init__(self, ground, size=None):
        self.ground = tuple(ground); self.k = size
    def __iter__(self):
        G = self.ground
        sizes = [self.k] if self.k is not None else range(len(G) + 1)
        for r in sizes:
            for c in itertools.combinations(G, r): yield frozenset(c)
    def size(self):
        n = len(self.ground)
        return math.comb(n, self.k) if self.k is not None else 2 ** n
    def sample(self, rng):
        if self.k is not None: return frozenset(rng.sample(self.ground, self.k))
        return frozenset(e for e in self.ground if rng.random() < 0.5)
    def neighbours(self, x, rng, k=8):
        G = self.ground; out = []
        inside = list(x); outside = [e for e in G if e not in x]
        for _ in range(k):
            if self.k is None:
                r = rng.random()
                if (r < 0.5 or not inside) and outside: out.append(x | {rng.choice(outside)})
                elif inside: out.append(x - {rng.choice(inside)})
            elif inside and outside:
                out.append((x - {rng.choice(inside)}) | {rng.choice(outside)})
        return out
    def describe(self): return f'subsets of {len(self.ground)} elements' + (f' of size {self.k}' if self.k is not None else '')

# ---------------------------------------------------------------- sequences / tuples / words
class Sequences(Space):
    kind = 'sequences'
    def __init__(self, alphabet, length):
        self.alphabet = tuple(alphabet); self.length = length
    def __iter__(self): yield from itertools.product(self.alphabet, repeat=self.length)
    def size(self): return len(self.alphabet) ** self.length
    def sample(self, rng): return tuple(rng.choice(self.alphabet) for _ in range(self.length))
    def neighbours(self, x, rng, k=8):
        out = []
        for _ in range(k):
            if not self.length: break
            i = rng.randrange(self.length); y = list(x); y[i] = rng.choice(self.alphabet); out.append(tuple(y))
        return out
    def describe(self): return f'sequences of length {self.length} over {len(self.alphabet)} symbols'

class Tuples(Space):
    """Cartesian product. Each coordinate is a finite iterable or a typed space (unbounded integers allowed).
    Infinite products are enumerated shell by shell, so every tuple is eventually reached."""
    kind = 'tuples'
    def __init__(self, *coords):
        self.spaces = [c if isinstance(c, Space) else None for c in coords]
        self.coords = [None if isinstance(c, Space) else tuple(c) for c in coords]
        self.finite = all(c is not None or s.finite for c, s in zip(self.coords, self.spaces))
        if self.finite: self.coords = [c if c is not None else tuple(s) for c, s in zip(self.coords, self.spaces)]
    def __iter__(self):
        if self.finite: yield from itertools.product(*self.coords); return
        lists = [c if c is not None else [] for c in self.coords]
        gens = [None if c is not None else iter(s) for c, s in zip(self.coords, self.spaces)]
        seen_len = [len(l) for l in lists]
        first = True
        while True:
            grew = False
            for i, g in enumerate(gens):
                if g is not None:
                    try: lists[i] = list(lists[i]) + [next(g)]; grew = True
                    except StopIteration: pass
            # yield every tuple that uses at least one newly added coordinate value
            for t in itertools.product(*[range(len(l)) for l in lists]):
                if first or any(t[i] >= seen_len[i] for i in range(len(lists)) if gens[i] is not None):
                    yield tuple(lists[i][t[i]] for i in range(len(lists)))
            first = False
            seen_len = [len(l) for l in lists]
            if not grew: return
    def size(self): return math.prod(len(c) for c in self.coords) if self.finite else None
    def sample(self, rng): return tuple(rng.choice(c) if c is not None else s.sample(rng) for c, s in zip(self.coords, self.spaces))
    def neighbours(self, x, rng, k=8):
        out = []
        for _ in range(k):
            i = rng.randrange(len(x)); y = list(x)
            y[i] = rng.choice(self.coords[i]) if self.coords[i] is not None else rng.choice(self.spaces[i].neighbours(x[i], rng) or [x[i]])
            out.append(tuple(y))
        return out
    def describe(self): return 'tuples'

class Permutations(Space):
    kind = 'permutations'
    def __init__(self, items):
        self.items = tuple(items)
    def __iter__(self): yield from itertools.permutations(self.items)
    def size(self): return math.factorial(len(self.items))
    def sample(self, rng):
        y = list(self.items); rng.shuffle(y); return tuple(y)
    def neighbours(self, x, rng, k=8):
        out = []
        n = len(x)
        for _ in range(k):
            if n < 2: break
            i, j = rng.sample(range(n), 2); y = list(x)
            if rng.random() < 0.5: y[i], y[j] = y[j], y[i]            # swap two entries
            else: y.insert(j, y.pop(i))                               # V113 G2: move one entry to another place (insertion)
            out.append(tuple(y))
        return out
    def describe(self): return f'permutations of {len(self.items)} items'

class FrozenMap:
    """An immutable function from a finite domain: f[a] gives the value at a."""
    __slots__ = ('_d', '_h')
    def __init__(self, pairs): self._d = dict(pairs); self._h = None
    def __getitem__(self, a): return self._d[a]
    def __iter__(self): return iter(self._d)
    def __len__(self): return len(self._d)
    def items(self): return self._d.items()
    def keys(self): return self._d.keys()
    def values(self): return self._d.values()
    def __eq__(self, o): return isinstance(o, FrozenMap) and self._d == o._d
    def __hash__(self):
        if self._h is None: self._h = hash(frozenset(self._d.items()))
        return self._h
    def __repr__(self): return 'FrozenMap(%r)' % self._d

class Functions(Space):
    kind = 'functions'
    def __init__(self, domain, codomain):
        self.domain = tuple(domain); self.codomain = tuple(codomain)
    def __iter__(self):
        for vals in itertools.product(self.codomain, repeat=len(self.domain)):
            yield FrozenMap(zip(self.domain, vals))
    def size(self): return len(self.codomain) ** len(self.domain)
    def sample(self, rng): return FrozenMap((a, rng.choice(self.codomain)) for a in self.domain)
    def neighbours(self, x, rng, k=8):
        out = []
        for _ in range(k):
            if not self.domain: break
            a = rng.choice(self.domain); d = dict(x.items()); d[a] = rng.choice(self.codomain); out.append(FrozenMap(d.items()))
        return out
    def describe(self): return f'functions from {len(self.domain)} elements to {len(self.codomain)} values'

# ---------------------------------------------------------------- helpers an encoding may use
def integers(lo=None, hi=None): return Integers(lo, hi)
def subsets(ground, size=None): return Subsets(ground, size)
def sequences(alphabet, length): return Sequences(alphabet, length)
def tuples(*coords): return Tuples(*coords)
def permutations(items): return Permutations(items)
def functions(domain, codomain): return Functions(domain, codomain)
def colourings(items, colours): return Functions(items, colours if not isinstance(colours, int) else range(colours))
def cells(rows, cols=None):
    """The cells of a rows x cols grid as (row, column) pairs, numbered from 1."""
    cols = rows if cols is None else cols
    return [(r, c) for r in range(1, rows + 1) for c in range(1, cols + 1)]
def points(rows, cols=None):
    """Lattice points of a rows x cols array, numbered from 1 (same as cells; separate name for readability)."""
    return cells(rows, cols)

VOCABULARY = dict(integers=integers, subsets=subsets, sequences=sequences, tuples=tuples, permutations=permutations,
                  functions=functions, colourings=colourings, cells=cells, points=points, math=math, itertools=itertools)

# ---------------------------------------------------------------- V106: finite sets of unbounded integers, real numbers
class IntSubsets(Space):
    """Finite sets of a given size drawn from an integer range that may be unbounded. Listed level by level, where
    the level of a set is its largest absolute element, so every set is eventually reached."""
    kind = 'integer sets'
    def __init__(self, ints, size):
        self.ints, self.k = ints, size
        self.finite = ints.finite
    def level_sets(self, m):
        lo = -m if self.ints.lo is None else max(self.ints.lo, -m); hi = m if self.ints.hi is None else min(self.ints.hi, m)
        for c in itertools.combinations(range(lo, hi + 1), self.k):
            if max(abs(c[0]), abs(c[-1])) == m: yield frozenset(c)
    def __iter__(self):
        for m in itertools.count(0): yield from self.level_sets(m)
    def sample(self, rng):
        lo = self.ints.lo if self.ints.lo is not None else -40; hi = self.ints.hi if self.ints.hi is not None else 40
        return frozenset(rng.sample(range(lo, hi + 1), self.k))
    def neighbours(self, x, rng, k=8):
        out = []
        for _ in range(k):
            e = rng.choice(sorted(x)); y = e + rng.choice((-2, -1, 1, 2))
            if y not in x and (self.ints.lo is None or y >= self.ints.lo) and (self.ints.hi is None or y <= self.ints.hi):
                out.append((x - {e}) | {y})
        return out
    def describe(self): return f'sets of {self.k} integers from {self.ints.describe()}'

class Reals(Space):
    """Real numbers in [lo, hi] (None = unbounded). Not listable: the solver works on rational grids of finer and
    finer mesh, and certifies with polynomial algebra where it can."""
    kind = 'reals'
    finite = False
    def __init__(self, lo=None, hi=None): self.lo, self.hi = lo, hi
    def __iter__(self): raise TypeError('real numbers cannot be listed; use a rational grid')
    def grid(self, d, lo=None, hi=None):
        from fractions import Fraction as F
        lo = self.lo if lo is None else lo; hi = self.hi if hi is None else hi
        return [F(i, d) for i in range(math.ceil(lo * d), math.floor(hi * d) + 1)]
    def sample(self, rng):
        lo = self.lo if self.lo is not None else -10; hi = self.hi if self.hi is not None else 10
        return lo + (hi - lo) * rng.random()
    def describe(self): return f'reals({self.lo}, {self.hi})'

def reals(lo=None, hi=None): return Reals(lo, hi)
