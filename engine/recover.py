"""Rebuild a switched-off test from the boundary's answers by searching the elementary language (H3).

A recovered test must say no wherever the boundary said no (a wrong yes would send the boundary a cell it will not
settle) and should say yes on as many of the boundary's yes answers as possible. Among equally good tests the
smaller program wins.

Search methods, all over the same language (engine/elementary.py) and all charged the same way: every array
operation costs the number of rows it produces (Pool.work).

  enumerate   fair search: every program in order of size, each evaluated on the answers. No pruning.
  bottom_up   build programs from smaller ones, keeping one program per distinct behaviour on the answered
              questions (observational equivalence). Two programs that agree on every question so far are the
              same for the search.
  library     bottom_up, with named parts of earlier recovered programs offered as single leaves.

The active-question loop (`active`) decides which questions to have answered: it asks about the questions on which
the best candidates disagree, so that each answer eliminates as many candidates as possible.
"""
from itertools import product

import numpy as np

import elementary as el

LEAF_NAMES = ('c', 'e', 'n', 'k')
CONSTANTS = (0, 1, 2)


class OutOfBudget(Exception):
    pass


def kind(prog):
    return 'bool' if prog[0] in el.CMP_OPS+el.BOOL_OPS+('not', 'all', 'any') else 'int'


def expand(prog, names):
    """The program with every named part written out."""
    if prog[0] == 'name':
        return expand(names[prog[1]], names)
    if prog[0] == 'const' or len(prog) == 1:
        return prog
    return (prog[0],)+tuple(expand(x, names) if isinstance(x, tuple) else x for x in prog[1:])


def key(v):
    return np.nan_to_num(v, nan=-7.25e300, posinf=7e300, neginf=-7e300).tobytes()


class Score:
    """How a candidate test does on the answered questions."""

    def __init__(self, yes):
        self.yes = np.asarray(yes, dtype=bool)

    def __call__(self, said):
        wrong = int((said & ~self.yes).sum())
        right = int((said & self.yes).sum())
        return wrong, right


class BottomUp:
    """Bottom-up search with observational equivalence over a pool of questions.

    `names` maps a name to a program; each name is a leaf of size 1 (library reuse). `budget` caps Pool.work.
    `prune=False` keeps every program, which turns this into fair enumeration by size."""

    def __init__(self, pool, score, names=None, budget=10**9, prune=True, kinds=('C', 'T', 'A', 'K', 'KT'),
                 folds=True, raw=LEAF_NAMES, reset=True, limit=None):
        self.pool, self.score, self.names, self.budget, self.prune = pool, score, dict(names or {}), budget, prune
        self.kinds, self.folds, self.raw, self.limit = set(kinds), folds, raw, limit
        self.by = {}                  # (ctx, type, size) -> list of entry ids
        self.entries = []             # (prog, ctx, type, size, vector)
        self.seen = set()
        self.best = None              # (right, -size, prog)
        self.tried = 0
        if reset:
            self.pool.work = 0

    # ---- storing

    def reduce(self, ctx, v):
        """The smallest context in which v is still the same value, and v there."""
        p = self.pool
        for small in ('C', 'T', 'K'):
            if small == ctx or (small, ctx) not in p.up:
                continue
            idx = p.up[(small, ctx)]
            first = np.full(p.rows[small], -1, dtype=np.int64)
            first[idx[::-1]] = np.arange(len(idx))[::-1]
            if (first < 0).any():
                continue
            w = v[first]
            a, b = w[idx], v
            if np.array_equal(np.isnan(a), np.isnan(b)) and np.array_equal(np.nan_to_num(a), np.nan_to_num(b)):
                return small, w
        return ctx, v

    def add(self, prog, ctx, typ, v):
        self.tried += 1
        if self.pool.work > self.budget:
            raise OutOfBudget
        if np.isnan(v).all():
            return
        if self.limit is not None and len(self.entries) >= self.limit:
            raise OutOfBudget
        if self.prune:
            ctx, v = self.reduce(ctx, v)
            k = (ctx, typ, key(v))
            if k in self.seen:
                return
            self.seen.add(k)
        s = el.size(prog)
        self.by.setdefault((ctx, typ, s), []).append(len(self.entries))
        self.entries.append((prog, ctx, typ, s, v))
        if ctx == 'C' and typ == 'bool':
            wrong, right = self.score(v > 0.5)
            if wrong == 0 and right > 0:
                cand = (right, -s, prog)
                if self.best is None or cand[:2] > self.best[:2]:
                    self.best = cand

    def of(self, typ, s):
        for ctx in ('C', 'T', 'A', 'K', 'KT'):
            yield from self.by.get((ctx, typ, s), ())

    # ---- growing

    def leaves(self):
        p = self.pool
        for name in self.raw:
            if el.LEAVES[name] in self.kinds:
                self.add((name,), el.LEAVES[name], 'int', p.leaf[name])
        for c in CONSTANTS:
            self.add(('const', c), 'C', 'int', p.const(c))
        for name, prog in self.names.items():
            ctx, v = p.evaluate(prog, self.names)
            self.add(('name', name), ctx, kind(prog), v)

    def grow(self, s):
        p, E = self.pool, self.entries
        for i in list(self.of('bool', s-1)):
            prog, ctx, _, _, v = E[i]
            self.add(('not', prog), ctx, 'bool', p.apply('not', v))
        for a_size in range(1, s-1):
            b_size = s-1-a_size
            for typ, ops in (('int', el.INT_OPS+el.CMP_OPS), ('bool', el.BOOL_OPS)):
                A, B = list(self.of(typ, a_size)), list(self.of(typ, b_size))
                for i, j in product(A, B):
                    pa, ca, _, _, va = E[i]
                    pb, cb, _, _, vb = E[j]
                    ctx = el.join(ca, cb)
                    if ctx is None or ctx not in self.kinds:
                        continue
                    la, lb = p.lift(va, ca, ctx), p.lift(vb, cb, ctx)
                    for op in ops:
                        if op in el.COMMUTATIVE and (a_size, i) > (b_size, j):
                            continue
                        out = 'bool' if op in el.CMP_OPS+el.BOOL_OPS else 'int'
                        self.add((op, pa, pb), ctx, out, p.apply(op, la, lb))
        # Folds: the body lives in the context folded over (or the filter does).
        for over, outer in el.FOLD_OUT.items():
            if not self.folds or over not in self.kinds or outer not in self.kinds:
                continue
            for typ, ops in (('int', el.INT_FOLDS), ('bool', el.BOOL_FOLDS)):
                for i in list(self.of(typ, s-1)):
                    pb, cb, _, _, vb = E[i]
                    if cb != over:
                        continue
                    for op in ops:
                        self.add((op, over, pb), outer, typ, p.fold(op, over, vb))
                for b_size in range(1, s-1):
                    f_size = s-1-b_size
                    for i, j in product(list(self.of(typ, b_size)), list(self.of('bool', f_size))):
                        pb, cb, _, _, vb = E[i]
                        pf, cf, _, _, vf = E[j]
                        if over not in (cb, cf) or over not in el.ABOVE[cb] or over not in el.ABOVE[cf]:
                            continue
                        for op in ops:
                            self.add((op, over, pb, pf), outer, typ,
                                     p.fold(op, over, p.lift(vb, cb, over), p.lift(vf, cf, over)))

    def run(self, max_size, enough=None):
        """Grow by size until max_size, the budget runs out, or a test covers `enough` yes answers.
        Returns (best, size reached)."""
        reached = 0
        try:
            self.leaves()
            reached = 1
            for s in range(2, max_size+1):
                if enough is not None and self.best and self.best[0] >= enough:
                    break
                self.grow(s)
                reached = s
        except OutOfBudget:
            pass
        return self.best, reached


def parts(prog, min_size=3):
    """Named parts of a program for the library: every subprogram of at least min_size nodes that is not the whole."""
    out = []

    def walk(x, top):
        if not isinstance(x, tuple) or x[0] in ('const', 'name') or len(x) == 1:
            return
        if not top and el.size(x) >= min_size and x not in out:
            out.append(x)
        for y in x[1:]:
            if isinstance(y, tuple):
                walk(y, False)
    walk(prog, True)
    return {f'part{i}': p for i, p in enumerate(out)}


# ---------------------------------------------------------------- guided stochastic search

INT_LEAVES = {'T': ('c',), 'A': ('e', 'n'), 'K': ('k',)}


def usable(frm, to):
    return to in el.ABOVE[frm]


class Generator:
    """Random well-typed programs. `allowed` is the context a value will be used in."""

    def __init__(self, rng, kinds, names=None, pool=None):
        self.rng, self.kinds, self.names = rng, set(kinds), dict(names or {})
        self.named = []                       # (name, ctx, type)
        if pool is not None:
            for n, prog in self.names.items():
                ctx, _ = pool.evaluate(prog, self.names)
                typ = 'bool' if prog[0] in el.CMP_OPS+el.BOOL_OPS+('not', 'all', 'any') else 'int'
                self.named.append((n, ctx, typ))

    def leaf(self, typ, allowed):
        r = self.rng
        named = [n for n, c, t in self.named if t == typ and usable(c, allowed)]
        if named and r.random() < 0.3:
            return ('name', r.choice(named))
        if typ == 'bool':
            return None
        options = [x for c, xs in INT_LEAVES.items() if usable(c, allowed) and c in self.kinds for x in xs]
        if options and r.random() < 0.7:
            return (r.choice(options),)
        return ('const', r.choice(CONSTANTS))

    def gen(self, typ, allowed, depth):
        r = self.rng
        if depth <= 0 or (typ == 'int' and r.random() < 0.3):
            x = self.leaf(typ, allowed)
            if x is not None:
                return x
            if depth <= 0:
                return (r.choice(el.CMP_OPS), self.leaf('int', allowed), self.leaf('int', allowed))
        folds = [o for o, z in el.FOLD_OUT.items() if o in self.kinds and usable(z, allowed)]
        choice = r.random()
        if folds and choice < 0.3:
            over = r.choice(folds)
            op = r.choice(el.INT_FOLDS if typ == 'int' else el.BOOL_FOLDS)
            body = self.gen(typ, over, depth-1)
            if r.random() < 0.4:
                return (op, over, body, self.gen('bool', over, depth-1))
            return (op, over, body)
        if typ == 'int':
            return (r.choice(el.INT_OPS), self.gen('int', allowed, depth-1), self.gen('int', allowed, depth-1))
        if choice < 0.45:
            return ('not', self.gen('bool', allowed, depth-1))
        if choice < 0.7:
            return (r.choice(el.BOOL_OPS), self.gen('bool', allowed, depth-1), self.gen('bool', allowed, depth-1))
        return (r.choice(el.CMP_OPS), self.gen('int', allowed, depth-1), self.gen('int', allowed, depth-1))


def typed_nodes(prog, allowed='C', path=()):
    """Every subprogram with the context it is used in and its type, as (path, allowed, type)."""
    out = []
    op = prog[0]
    typ = 'bool' if op in el.CMP_OPS+el.BOOL_OPS+('not', 'all', 'any') else 'int'
    if op == 'name':
        typ = None                           # decided by the caller's table
    out.append((path, allowed, typ))
    if op in el.INT_FOLDS+el.BOOL_FOLDS:
        out += typed_nodes(prog[2], prog[1], path+(2,))
        if len(prog) == 4:
            out += typed_nodes(prog[3], prog[1], path+(3,))
    elif op == 'not':
        out += typed_nodes(prog[1], allowed, path+(1,))
    elif op not in ('const', 'name') and len(prog) > 1:
        for i in (1, 2):
            out += typed_nodes(prog[i], allowed, path+(i,))
    return out


def at(prog, path):
    for i in path:
        prog = prog[i]
    return prog


def put(prog, path, new):
    if not path:
        return new
    i = path[0]
    return prog[:i]+(put(prog[i], path[1:], new),)+prog[i+1:]


class Evolve:
    """Fitness-guided stochastic search over well-typed programs (tournament selection, subtree mutation and
    crossover). Fitness: yes answers covered, minus a heavy charge per wrong yes, minus a small charge per node.
    Evaluations are cached by program; the cache counts against nothing, but every evaluation is charged."""

    def __init__(self, pool, score, rng, kinds, names=None, budget=10**9, population=300, max_size=40,
                 wrong_cost=8.0, size_cost=0.02, seeds=()):
        self.pool, self.score, self.rng, self.budget = pool, score, rng, budget
        self.names = dict(names or {})
        self.g = Generator(rng, kinds, self.names, pool)
        self.population, self.max_size = population, max_size
        self.wrong_cost, self.size_cost = wrong_cost, size_cost
        self.cache = {}
        self.best = None
        self.seeds = list(seeds)
        self.evaluations = 0
        self.pool.work = 0

    def fitness(self, prog):
        if prog in self.cache:
            return self.cache[prog]
        if self.pool.work > self.budget:
            raise OutOfBudget
        s = el.size(prog)
        if s > self.max_size:
            f = -1e9
        else:
            try:
                ctx, v = self.pool.evaluate(prog, self.names)
            except (KeyError, ValueError, IndexError):
                ctx, v = None, None
            self.evaluations += 1
            if ctx != 'C' or v is None:
                f = -1e9
            else:
                wrong, right = self.score(v > 0.5)
                f = right-self.wrong_cost*wrong-self.size_cost*s
                if wrong == 0 and right > 0 and (self.best is None or (right, -s) > self.best[:2]):
                    self.best = (right, -s, prog)
        if len(self.cache) > 200_000:
            self.cache.clear()
        self.cache[prog] = f
        return f

    def node_type(self, prog, path, typ):
        if typ is not None:
            return typ
        x = at(prog, path)
        return next(t for n, c, t in self.g.named if n == x[1])

    def mutate(self, prog):
        nodes = typed_nodes(prog)
        path, allowed, typ = self.rng.choice(nodes)
        typ = self.node_type(prog, path, typ)
        return put(prog, path, self.g.gen(typ, allowed, self.rng.choice((1, 2, 3, 4))))

    def cross(self, a, b):
        na = typed_nodes(a)
        path, allowed, typ = self.rng.choice(na)
        typ = self.node_type(a, path, typ)
        nb = [(p, al, self.node_type(b, p, t)) for p, al, t in typed_nodes(b)]
        fits = [p for p, al, t in nb if t == typ and el.ABOVE.get(al) and allowed in el.ABOVE[al]]
        if not fits:
            return self.mutate(a)
        return put(a, path, at(b, self.rng.choice(fits)))

    def run(self, generations=10**9, enough=None):
        r = self.rng
        pop = list(self.seeds)
        try:
            while len(pop) < self.population:
                pop.append(self.g.gen('bool', 'C', r.choice((2, 3, 4, 5))))
            scored = [(self.fitness(x), x) for x in pop]
            for gen in range(generations):
                if enough is not None and self.best and self.best[0] >= enough:
                    break
                new = sorted(scored, key=lambda t: -t[0])[:self.population//10]   # keep the best tenth
                while len(new) < self.population:
                    a = max(r.sample(scored, 5), key=lambda t: t[0])[1]
                    if r.random() < 0.5:
                        b = max(r.sample(scored, 5), key=lambda t: t[0])[1]
                        child = self.cross(a, b)
                    else:
                        child = self.mutate(a)
                    new.append((self.fitness(child), child))
                scored = new
        except OutOfBudget:
            pass
        return self.best


# ---------------------------------------------------------------- counterexamples the engine makes itself

def sample_points(sizes, rng, count=24):
    """Points of the cell: every corner that exists (up to 16), then random points. Axes with no end use values up to
    10**4."""
    axes = []
    for n in sizes:
        axes.append((0, n-1) if n is not None else (0, 1, 10, 100, 1000))
    out = []
    for x in product(*axes):
        out.append(x)
        if len(out) >= 16:
            break
    for _ in range(count-len(out)):
        out.append(tuple(rng.randrange(n) if n is not None else rng.choice((rng.randrange(20), rng.randrange(10**4)))
                         for n in sizes))
    return out


def value(p, x):
    total = 0
    for e, c in p.items():
        t = c
        for k, v in zip(e, x):
            t *= v**k
        total += t
    return total


def witness(slot, p, sizes, rng):
    """A point of the cell showing the boundary must answer no, or None. For the sign slot a negative value; for the
    equation slot a zero."""
    for x in sample_points(sizes, rng):
        v = value(p, x)
        if (slot == 'termwise' and v < 0) or (slot == 'gcd' and v == 0):
            return x
    return None


def variants(slot, p, sizes, rng):
    """Nearby questions, built from one the engine already has."""
    zero = (0,)*len(sizes)
    terms = list(p.items())
    out = []
    if not terms:
        return out
    if slot == 'termwise':
        for _ in range(4):
            e, c = rng.choice(terms)
            f = rng.choice((2, 3, 5, 10, -1))
            q = dict(p)
            q[e] = c*f if c < 0 or f < 0 else c
            if e == zero and c > 0:
                q[e] = c//rng.choice((2, 3, 10))
            out.append({k: v for k, v in q.items() if v})
    else:
        for _ in range(4):
            x = sample_points(sizes, rng, 4)[rng.randrange(4)]
            q = dict(p)
            q[zero] = 0
            q = {k: v for k, v in q.items() if v}
            r = value(q, x)
            q[zero] = -r
            out.append({k: v for k, v in q.items() if v})
            q2 = dict(p)
            e, c = rng.choice(terms)
            q2[e] = c+rng.choice((-1, 1))
            out.append({k: v for k, v in q2.items() if v})
    return [q for q in out if q]


def made_counterexamples(slot, answers, rng, limit):
    """Certified 'no' questions built from the engine's own answers: variants with a witness point. No boundary
    questions are used."""
    out, seen = [], {(tuple(sorted(p.items())), tuple(s)) for p, s, _ in answers}
    sources = [a for a in answers if a[2]] or list(answers)
    tries = 0
    while len(out) < limit and tries < 20*limit:
        tries += 1
        p, s, _ = rng.choice(sources)
        for q in variants(slot, p, s, rng):
            k = (tuple(sorted(q.items())), tuple(s))
            if k in seen:
                continue
            seen.add(k)
            if witness(slot, q, s, rng) is not None:
                out.append((q, list(s), False))
    return out


class ProgramTest:
    """A recovered program used in a switched-off slot.

    Each use is charged 1 + one unit per STEP parts the program evaluates (el.steps, which computes each part once
    per value of the variables it depends on). For the termwise program that is
    about 1 + the number of terms, the charge the ninth comparison used. A use that would evaluate more than CAP parts
    per term stops, answers no (the safe answer) and is charged for what it evaluated."""
    STEP = 8
    CAP = 2048

    def __init__(self, prog, names=None, audit=None, short=False):
        self.prog, self.names, self.audit, self.found = prog, dict(names or {}), audit, []
        self.size = el.size(prog)
        self.uses = self.stopped = 0
        self.short = short

    def __call__(self, p, sizes, m):
        limit = self.CAP*max(1, len(p))
        yes, n = el.steps(self.prog, p, sizes, self.names, limit, self.short)
        self.uses += 1
        self.stopped += n > limit
        m.pay('settle_test', 1+n//self.STEP)
        if yes and self.audit is not None:
            m.pay('settle_query', 1+len(p)+len(sizes)**3)
            truth = self.audit(dict(p), list(sizes))
            self.found.append((dict(p), list(sizes), truth))
            return truth
        return yes


# ---------------------------------------------------------------- levels, with refinement from counterexamples

class Layered:
    """Search level by level. At each level, programs are built bottom-up with one program per behaviour and no folds;
    then every fold of a level's programs (optionally filtered by a small test of the same level) becomes one named
    leaf of the next level. A fold therefore counts as a single node above it, so a program that is large written out
    can be found from small searches.

    Levels: A (an axis of a term) -> T and KT (a term, and a term for one k) -> K (one k) -> C (the question).
    caps gives the largest program per level; filters the largest filter; limit the most programs kept per level.
    """

    LEVELS = (('A', ('A',), ('e', 'n')), ('T', ('T', 'KT', 'K', 'C'), ('c', 'k')), ('K', ('K', 'C'), ('k',)),
              ('C', ('C',), ()))

    def __init__(self, pool, score, caps=None, filters=2, limit=4000, names=None, budget=10**9):
        self.pool, self.score = pool, score
        self.caps = dict(A=4, T=5, K=4, C=3, **(caps or {}))
        self.filters, self.limit, self.budget = filters, limit, budget
        self.library = dict(names or {})           # earlier recovered parts, offered at every level
        self.best = None

    def atoms_from(self, search, over):
        """Named folds of the programs a level found, over context `over`."""
        out = {}
        E = search.entries
        bools = [i for i, x in enumerate(E) if x[2] == 'bool' and x[3] <= self.filters]
        seen = set()
        for i, (prog, ctx, typ, size, v) in enumerate(E):
            if ctx != over and over not in el.ABOVE[ctx]:
                continue
            ops = el.INT_FOLDS if typ == 'int' else el.BOOL_FOLDS
            filters = [None]+[j for j in bools if j != i]
            for j in filters:
                if j is not None:
                    fprog, fctx = E[j][0], E[j][1]
                    if over not in el.ABOVE[fctx] or over not in (ctx, fctx):
                        continue
                elif ctx != over:
                    continue
                for op in ops:
                    full = (op, over, prog) if j is None else (op, over, prog, E[j][0])
                    if self.pool.work > self.budget:
                        raise OutOfBudget
                    c, w = self.pool.evaluate(full, self.names)
                    k = (c, key(w))
                    if np.isnan(w).all() or k in seen:
                        continue
                    seen.add(k)
                    out[f'{over}{len(self.names)+len(out)}'] = full
        return out

    def run(self):
        self.names = dict(self.library)
        self.pool.work = 0
        searches = {}
        try:
            for level, kinds, raw in self.LEVELS:
                names = {n: p for n, p in self.names.items()}
                b = BottomUp(self.pool, self.score, names=names, budget=self.budget, kinds=kinds, folds=False,
                             raw=raw, reset=False, limit=self.limit)
                b.run(self.caps[level])
                searches[level] = b
                if b.best and (self.best is None or b.best[:2] > self.best[:2]):
                    self.best = b.best
                if level == 'A':
                    self.names.update(self.atoms_from(b, 'A'))
                elif level == 'T':
                    self.names.update(self.atoms_from(b, 'T'))
                    self.names.update(self.atoms_from(b, 'KT'))
                elif level == 'K':
                    self.names.update(self.atoms_from(b, 'K'))
                    # The folded K tests may already be the answer.
                    for n, prog in list(self.names.items()):
                        if prog[0] in ('any', 'all') and prog[1] == 'K':
                            c, v = self.pool.evaluate(prog, self.names)
                            wrong, right = self.score(v > 0.5)
                            s = el.size(expand(prog, self.names))
                            if wrong == 0 and right > 0 and (self.best is None or (right, -s) > self.best[:2]):
                                self.best = (right, -s, ('name', n))
        except OutOfBudget:
            pass
        if self.best is None:
            return None
        right, neg, prog = self.best
        full = expand(prog, self.names)
        return right, -el.size(full), full


def refine(questions, labels, search, rng, start=40, add=10, rounds=8):
    """Counterexample-guided refinement. Search on a small set of answered questions; check the winner on every
    answer; add the questions it gets wrong (wrong yes first, then missed yes) and search again. The result is the
    program, sound on every answer, that covers the most yes answers; a program covering none is never returned.
    `search(pool, score)` returns (right, -size, program) or None. Returns (program, rounds used, work)."""
    yes = [i for i, y in enumerate(labels) if y]
    no = [i for i, y in enumerate(labels) if not y]
    chosen = set(rng.sample(yes, min(len(yes), start//2))+rng.sample(no, min(len(no), start-start//2)))
    full = el.Pool(questions)
    truth = np.asarray(labels, dtype=bool)
    work, best, best_key = 0, None, None
    for r in range(rounds):
        idx = sorted(chosen)
        pool = el.Pool([questions[i] for i in idx])
        found = search(pool, Score(truth[idx]))
        work += pool.work
        if found is None:
            break
        prog = found[2]
        said = full.answers(prog)
        work += full.work
        full.work = 0
        wrong = [i for i in np.flatnonzero(said & ~truth) if i not in chosen]
        missed = [i for i in np.flatnonzero(~said & truth) if i not in chosen]
        right = int((said & truth).sum())
        if not (said & ~truth).any() and right > 0:
            # Sound on every answer: keep it if it covers more than the best so far (smaller on a tie).
            if best is None or (right, -el.size(prog)) > best_key:
                best, best_key = prog, (right, -el.size(prog))
            if not missed:
                return best, r+1, work
        new = rng.sample(wrong, min(len(wrong), add)) or rng.sample(missed, min(len(missed), add))
        if not new:
            break
        chosen.update(new)
    return best, rounds, work


# ---------------------------------------------------------------- ranked building blocks for the guided search

def information(said, truth):
    """Mutual information, in bits, between a yes/no vector and the boundary's answers."""
    said, truth = np.asarray(said, dtype=bool), np.asarray(truth, dtype=bool)
    n = len(truth)
    out = 0.0
    for a in (False, True):
        for b in (False, True):
            joint = np.count_nonzero((said == a) & (truth == b))/n
            pa, pb = np.count_nonzero(said == a)/n, np.count_nonzero(truth == b)/n
            if joint > 0:
                out += joint*np.log2(joint/(pa*pb))
    return out


def completions(prog, ctx, typ):
    """The simplest ways to turn a part into a yes/no answer about the question."""
    zero = ('const', 0)
    bools = [prog] if typ == 'bool' else [('lt', zero, prog), ('eq', prog, zero)]
    out = []
    for b in bools:
        if ctx == 'C':
            out.append(b)
        elif ctx == 'T':
            out += [('all', 'T', b), ('any', 'T', b)]
        elif ctx == 'K':
            out += [('any', 'K', b), ('all', 'K', b)]
        elif ctx == 'KT':
            out += [('any', 'K', ('all', 'KT', b)), ('any', 'K', ('any', 'KT', b)), ('all', 'K', ('any', 'KT', b))]
        elif ctx == 'A':
            out += [('all', 'T', ('all', 'A', b)), ('any', 'T', ('any', 'A', b)), ('all', 'T', ('any', 'A', b))]
    if typ == 'int' and ctx in ('T', 'KT', 'A'):
        over = {'T': 'T', 'KT': 'KT', 'A': 'A'}[ctx]
        for f in ('sum', 'fmin', 'fmax'):
            out += completions((f, over, prog), el.FOLD_OUT[over], 'int')
    return out


def blocks(pool, truth, per_kind=12, caps=None, budget=2*10**9, limit=6000):
    """Small parts of every context and type, found bottom-up with one program per behaviour, ranked by the most
    information any simplest completion carries about the answers. Returns named parts."""
    caps = dict(A=4, T=5, **(caps or {}))
    ranked = {}
    names = {}
    for level, kinds, raw in (('A', ('A',), ('e', 'n')), ('T', ('T', 'KT', 'K', 'C'), ('c', 'k'))):
        b = BottomUp(pool, Score(truth), names=dict(names), budget=budget, kinds=kinds, raw=raw, limit=limit,
                     folds=(level == 'T'))
        b.run(caps[level])
        for prog, ctx, typ, size, v in b.entries:
            if size < 2 or prog[0] == 'name':
                continue
            full = expand(prog, names)
            ctx = pool.evaluate(full)[0]
            best = 0.0
            for comp in completions(full, ctx, typ):
                try:
                    c, w = pool.evaluate(comp)
                except (KeyError, ValueError):
                    continue
                if c == 'C':
                    best = max(best, information(w > 0.5, truth))
            ranked.setdefault((ctx, typ), []).append((best, -el.size(full), full))
        if level == 'A':
            # The best axis parts, folded, are the leaves of the term level.
            top = sorted(ranked.get(('A', 'int'), []), reverse=True)[:per_kind] + \
                sorted(ranked.get(('A', 'bool'), []), reverse=True)[:per_kind]
            for _, _, prog in top:
                for op in (el.INT_FOLDS if kind(prog) == 'int' else el.BOOL_FOLDS):
                    names[f'a{len(names)}'] = (op, 'A', prog)
    out = {}
    for (ctx, typ), xs in ranked.items():
        for _, _, prog in sorted(xs, reverse=True)[:per_kind]:
            out[f'b{len(out)}'] = prog
    return out


# ---------------------------------------------------------------- small tests, combined by learning conjunctions

def features(pool, budget=4*10**9, t_cap=5, filter_cap=3, limit=20000):
    """Yes/no tests about the question (context C) and about one k of it (context K), each built as a fold of a small
    term-level test. Axis values enter only through their plain folds (sum, product, min, max of e or n over the
    axes). Returns {'C': [(prog, values)], 'K': [(prog, values)]}."""
    atoms = {}
    for leaf in ('e', 'n'):
        for op in el.INT_FOLDS:
            atoms[f'{op}{leaf}'] = (op, 'A', (leaf,))
    b = BottomUp(pool, Score(np.zeros(pool.Q, dtype=bool)), names=atoms, budget=budget, kinds=('T', 'KT', 'K', 'C'),
                 folds=False, raw=('c', 'k'), limit=limit)
    b.run(t_cap)
    E = b.entries
    out = dict(C=[], K=[])
    seen = set()

    def keep(prog, kind_):
        full = expand(prog, atoms)
        c, v = pool.evaluate(full)
        if c != kind_ or np.isnan(v).all():
            return
        k = (c, key(v))
        if k in seen:
            return
        seen.add(k)
        out[c].append((full, v > 0.5))

    tests = []                                   # term-level yes/no tests, as (prog, ctx)
    for prog, ctx, typ, size, v in E:
        if ctx in ('T', 'KT'):
            if typ == 'bool':
                tests.append((prog, ctx, size))
            else:
                for cmp in (('lt', ('const', 0), prog), ('eq', prog, ('const', 0))):
                    tests.append((cmp, ctx, size+2))
        elif ctx in ('C', 'K') and typ == 'bool':
            keep(prog, ctx)
    small = [(p, c) for p, c, s in tests if s <= filter_cap]
    for prog, ctx, size in tests:
        for over in (('T',) if ctx == 'T' else ()) + ('KT',):
            if over == 'T' and ctx != 'T':
                continue
            for op in el.BOOL_FOLDS:
                keep((op, over, prog), el.FOLD_OUT[over])
                if size <= t_cap:
                    for fprog, fctx in small:
                        if fprog == prog or over not in el.ABOVE[fctx]:
                            continue
                        if pool.work > budget:
                            return out
                        keep((op, over, prog, fprog), el.FOLD_OUT[over])
    return out


def conjunction(matrix, names, yes, rows, want, cap=3, width=24):
    """Beam search over conjunctions of tests: start from 'always yes' and add tests, keeping the `width` best partial
    conjunctions by (wrong yes left, yes lost). `matrix[i]` is test i on every row; rows maps a row to its question.
    Returns (chosen tests, questions answered yes) for the sound conjunction covering most of `want`, or None."""
    Q = len(yes)
    weights = None

    def answered(cur):
        return np.bincount(rows, weights=cur.astype(float), minlength=Q) > 0

    def answered_many(block):
        # block: tests x rows -> tests x questions
        out = np.zeros((block.shape[0], Q), dtype=bool)
        order = np.argsort(rows, kind='stable')
        bounds = np.searchsorted(rows[order], np.arange(Q+1))
        b = block[:, order]
        for q in range(Q):
            lo, hi = bounds[q], bounds[q+1]
            if hi > lo:
                out[:, q] = b[:, lo:hi].any(axis=1)
        return out

    beam = [((), np.ones(matrix.shape[1], dtype=bool))]
    best = None
    for depth in range(cap):
        scored = []
        for chosen, cur in beam:
            block = matrix & cur
            said = answered_many(block)
            wrong = (said & ~yes).sum(axis=1)
            right = (said & want).sum(axis=1)
            # Keep the yes answers first (as in the elimination algorithm), then remove wrong ones.
            for i in np.lexsort((wrong, -right))[:width*4]:
                if i in chosen:
                    continue
                scored.append((-int(right[i]), int(wrong[i]), chosen+(int(i),)))
        if not scored:
            break
        scored.sort()
        scored = [(w, negr, c) for negr, w, c in scored]
        for w, negr, chosen in scored:
            if w == 0 and -negr > 0 and (best is None or (-negr, -len(chosen)) > (best[0], -len(best[1]))):
                best = (-negr, chosen)
        if best is not None and depth >= 1:
            break
        nxt, seen = [], set()
        for w, negr, chosen in scored:
            k = tuple(sorted(chosen))
            if k in seen or w == 0:
                continue
            seen.add(k)
            cur = np.ones(matrix.shape[1], dtype=bool)
            for i in chosen:
                cur &= matrix[i]
            nxt.append((chosen, cur))
            if len(nxt) >= width:
                break
        beam = nxt
    if best is None:
        return None
    cur = np.ones(matrix.shape[1], dtype=bool)
    for i in best[1]:
        cur &= matrix[i]
    return list(best[1]), answered(cur)


def combine(pool, truth, feats, clauses=3, cap=3):
    """A sound test as a disjunction of clauses: each clause is a conjunction of question tests, or 'for some k' of a
    conjunction of k tests. Greedy cover of the yes answers. Returns (right, -size, program) or None."""
    truth = np.asarray(truth, dtype=bool)
    nk = el.K-2
    C = [x for x in feats['C']]
    Kf = [x for x in feats['K']]
    parts, covered = [], np.zeros(len(truth), dtype=bool)
    for _ in range(clauses):
        want = truth & ~covered
        if not want.any():
            break
        options = []
        if C:
            m = np.array([v for _, v in C])
            r = conjunction(m, None, truth, np.arange(len(truth)), want, cap)
            if r:
                chosen, said = r
                prog = ('const', 1) if not chosen else _and([C[i][0] for i in chosen])
                options.append((int((said & want).sum()), -el.size(prog), prog, said))
        if Kf:
            m = np.array([v for _, v in Kf])
            rows = np.repeat(np.arange(len(truth)), nk)
            r = conjunction(m, None, truth, rows, want, cap)
            if r:
                chosen, said = r
                if chosen:
                    prog = ('any', 'K', _and([Kf[i][0] for i in chosen]))
                    options.append((int((said & want).sum()), -el.size(prog), prog, said))
        options = [o for o in options if o[0] > 0]
        if not options:
            break
        gain, neg, prog, said = max(options, key=lambda o: o[:2])
        parts.append(prog)
        covered |= said
    if not parts:
        return None
    prog = parts[0]
    for x in parts[1:]:
        prog = ('or', prog, x)
    said = pool.answers(prog)
    wrong, right = Score(truth)(said)
    if wrong:
        return None
    return right, -el.size(prog), prog


def _and(progs):
    out = progs[0]
    for x in progs[1:]:
        out = ('and', out, x)
    return out


def compose_search(pool, score, **kw):
    feats = features(pool, **kw)
    return combine(pool, score.yes, feats)
