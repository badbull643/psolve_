"""Learn a test for 'this polynomial is nonnegative on this cell' from the boundary's answers.

The engine normally carries a copy of the boundary's termwise bound (claims.Cell.plain). With that copy switched off,
this module lets the engine rebuild a replacement:

1. Ask. During practice, every time the search reaches the termwise slot it asks the boundary (charged to the meter)
   and records the polynomial, the cell sizes and the answer.
2. Learn. A test is built from a small generic vocabulary: keep some of the terms, evaluate at some points of the cell,
   compare with zero. Only atoms with no false positive on the recorded answers are eligible, because a wrong 'yes'
   makes the engine send a cell the boundary will not settle. The learner takes the atom that covers the most
   recorded 'yes' answers, then the next that covers the most of the rest, and so on.
3. Audit. A second practice pass uses the learned test and asks the boundary about each 'yes' it gives. Any
   disagreement is recorded and the test is learned again.

The vocabulary is supplied. It does not name the termwise bound: that bound is one combination among 25.
4. Grow. If 'yes' answers remain that no atom covers, try composite atoms (grow below). A composite splits the
   cell into cases with the engine's own order substitution (claims.merged), requires an atom in every case, and may
   be guarded by degree. Composites obey the same rule: no wrong 'yes' on any recorded answer.

At test time no questions are asked. The boundary still proves every certificate, so a wrong test can cost a claim
(its certificate is rejected) but cannot make a wrong claim pass.
"""
from itertools import permutations, product

FILTERS = ('all', 'negative', 'positive', 'even', 'odd')
POINTS = ('origin', 'one', 'middle', 'far', 'corners')
ATOMS = [(f, q) for f in FILTERS for q in POINTS]


def keep(p, how):
    zero = (0,)*len(next(iter(p))) if p else ()
    if how == 'all':
        return p
    if how == 'negative':
        return {e: c for e, c in p.items() if c < 0 or e == zero}
    if how == 'positive':
        return {e: c for e, c in p.items() if c > 0 or e == zero}
    if how == 'even':
        return {e: c for e, c in p.items() if all(k % 2 == 0 for k in e)}
    return {e: c for e, c in p.items() if any(k % 2 for k in e) or e == zero}


def points(sizes, where):
    """Points of the cell to evaluate at. An end that does not exist is None."""
    if where == 'origin':
        return [tuple(0 for _ in sizes)]
    if where == 'one':
        return [tuple(1 if n is None or n > 1 else 0 for n in sizes)]
    if where == 'middle':
        return [tuple(None if n is None else (n-1)//2 for n in sizes)]
    if where == 'far':
        return [tuple(None if n is None else n-1 for n in sizes)]
    return list(product(*[(0, None if n is None else n-1) for n in sizes]))


def value(p, x):
    """p at the point x, or None if a term needs a coordinate the cell does not have."""
    total = 0
    for e, c in p.items():
        term = c
        for k, t in zip(e, x):
            if k:
                if t is None:
                    return None
                term *= t**k
        total += term
    return total


def atom(a, p, sizes):
    kept = keep(p, a[0])
    values = [value(kept, x) for x in points(sizes, a[1])]
    return all(v is not None and v >= 0 for v in values)


def cost(a, p, sizes):
    """Work to evaluate one atom: one unit when a guard turns it away, else terms times points times cases."""
    if len(a) == 4 and not guarded(a[0], p):
        return 1
    return 1+len(p)*len(points(sizes, a[-1]))*(cases_count(a, p, sizes) if len(a) == 4 else 1)


# ---------------------------------------------------------------- composites

GUARDS = ('any', 'degree 2', 'degree 3')
SPLITS = ('none', 'pair', 'sort')


def live(p, sizes):
    return [i for i in range(len(sizes)) if sizes[i] != 1 and any(e[i] for e in p)]


def guarded(guard, p):
    return guard == 'any' or max((sum(e) for e in p), default=0) <= int(guard[-1])


def cases(split, p, sizes):
    """Lists of (polynomial, sizes) whose cases together cover the cell. Order substitutions enlarge each case,
    which keeps the test sound. 'pair' gives one list per pair of live axes; any one list may be used."""
    import claims
    axes = live(p, sizes)
    if split == 'none':
        return [[(p, list(sizes))]]
    if split == 'pair':
        out = []
        for a, i in enumerate(axes):
            for j in axes[a+1:]:
                out.append([(claims.merged(p, i, j, 0), sizes[:i]+[None]+sizes[i+1:]),
                            (claims.merged(p, j, i, 0), sizes[:j]+[None]+sizes[j+1:])])
        return out
    if len(axes) < 2 or len(axes) > 4:
        return []
    group = []
    for order in permutations(axes):
        q, s = p, list(sizes)
        for k in range(len(order)-1):
            q = claims.merged(q, order[k], order[k+1], 0)
            s[order[k]] = None
        group.append((q, s))
    return [group]


def cases_count(a, p, sizes):
    return max(1, sum(len(g) for g in cases(a[1], p, sizes)))


def composite(a, p, sizes):
    guard, split, f, where = a
    if not guarded(guard, p):
        return False
    return any(all(atom((f, where), q, s) for q, s in group) for group in cases(split, p, sizes))


def holds(a, p, sizes):
    return composite(a, p, sizes) if len(a) == 4 else atom(a, p, sizes)


def grow(examples, chosen, limit=4):
    """Composite atoms covering 'yes' answers that the chosen atoms miss, with no wrong 'yes' on any answer."""
    left = [(p, s) for p, s, yes in examples if yes and not any(holds(a, p, s) for a in chosen)]
    noes = [(p, s) for p, s, yes in examples if not yes]
    candidates = [(g, sp, f, q) for g in GUARDS for sp in SPLITS for f in FILTERS for q in POINTS
                  if (g, sp) != ('any', 'none')]
    added = []
    while left and len(added) < limit:
        scored = sorted(((sum(composite(a, p, s) for p, s in left), -candidates.index(a), a) for a in candidates),
                        reverse=True)
        pick = None
        for n, _, a in scored:
            if n == 0:
                break
            if not any(composite(a, p, s) for p, s in noes):
                pick = a
                break
        if pick is None:
            break
        added.append(pick)
        candidates.remove(pick)
        left = [(p, s) for p, s in left if not composite(pick, p, s)]
    return added


def learn(examples, limit=4):
    """examples: list of (p, sizes, answer). Return atoms with no false positive, chosen greedily by coverage."""
    eligible = [a for a in ATOMS if not any(atom(a, p, s) and not yes for p, s, yes in examples)]
    left = [(p, s) for p, s, yes in examples if yes]
    chosen = []
    while left and len(chosen) < limit:
        best = max(eligible, key=lambda a: (sum(atom(a, p, s) for p, s in left), -ATOMS.index(a)), default=None)
        if best is None or not any(atom(best, p, s) for p, s in left):
            break
        chosen.append(best)
        left = [(p, s) for p, s in left if not atom(best, p, s)]
    return chosen


class Learned:
    """A learned test, used in place of the switched-off termwise copy."""
    def __init__(self, atoms, audit=None):
        self.atoms, self.audit, self.found = [tuple(a) for a in atoms], audit, []

    def __call__(self, p, sizes, m):
        yes = False
        for a in self.atoms:
            m.pay('settle_test', cost(a, p, sizes))
            if holds(a, p, sizes):
                yes = True
                break
        if yes and self.audit is not None:
            m.pay('settle_query', 1+len(p)+len(sizes)**3)
            truth = self.audit(p, list(sizes))
            self.found.append((dict(p), list(sizes), truth))
            return truth
        return yes


class Asking:
    """Ask the boundary every time, and keep what it says."""
    def __init__(self, ask):
        self.ask, self.found = ask, []

    def __call__(self, p, sizes, m):
        m.pay('settle_query', 1+len(p)+len(sizes)**3)
        yes = self.ask(dict(p), list(sizes))
        self.found.append((dict(p), list(sizes), yes))
        return yes


def unique(examples):
    seen, out = set(), []
    for p, s, yes in examples:
        key = (tuple(sorted(p.items())), tuple(s))
        if key not in seen:
            seen.add(key)
            out.append((p, s, yes))
    return out
