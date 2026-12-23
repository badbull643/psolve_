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
        if self.ask is None:
            return False
        m.pay('settle_query', 1+len(p)+len(sizes)**3)
        yes = self.ask(dict(p), list(sizes))
        if yes is None:                 # the boundary has no questions left for this problem
            self.ask = None
            return False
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


# ---------------------------------------------------------------- in the hub
# state['claims']['settle'] = dict(learn=True, answers={slot: [[terms, sizes, yes], ...]}, tests={slot: [atom, ...]},
#                                   audit={slot: agreed})
# A slot is the name of a switched-off piece (termwise or squares). While a slot has no test the claims route asks the
# boundary and returns the answers in its evidence; the review stores them and learns a test once there are enough.
# A new test is then audited: each 'yes' it gives is checked with the boundary until AUDIT_TARGET checks in a row
# agree. A disagreement is stored as an answer and the test is learned again; a rejected certificate restarts the audit.

SLOTS = ('termwise', 'squares')
ENOUGH, MIN_YES = 300, 10          # answers before a test is learned, and 'yes' answers among them
KEEP_YES, KEEP_NO = 1500, 2500     # answers kept per slot
EVIDENCE = 3000                    # answers one job may return
AUDIT_TARGET = 200                 # agreeing checks before a learned test is trusted without questions


def initial():
    return dict(learn=True, answers={}, tests={}, audit={})


def encode(p, sizes, yes):
    return [[[list(e), c] for e, c in sorted(p.items())], list(sizes), bool(yes)]


def decode(row):
    terms, sizes, yes = row
    return {tuple(e): c for e, c in terms}, list(sizes), yes


def valid_atom(a):
    a = tuple(a)
    if len(a) == 2:
        return a in ATOMS
    return len(a) == 4 and a[0] in GUARDS and a[1] in SPLITS and (a[2], a[3]) in ATOMS


def check(d):
    """Validate a stored settle state."""
    if type(d) is not dict or set(d) != {'learn', 'answers', 'tests', 'audit'} or type(d['learn']) is not bool:
        raise ValueError('invalid settle state')
    if type(d['audit']) is not dict or any(k not in SLOTS or type(v) is not int or v < 0 for k, v in d['audit'].items()):
        raise ValueError('invalid settle audit')
    for slot, rows in d['answers'].items():
        if slot not in SLOTS or type(rows) is not list or len(rows) > KEEP_YES+KEEP_NO:
            raise ValueError('invalid settle answers')
        for row in rows:
            if (type(row) is not list or len(row) != 3 or type(row[2]) is not bool or type(row[1]) is not list
                    or not 1 <= len(row[1]) <= 4 or any(n is not None and (type(n) is not int or n < 1) for n in row[1])
                    or type(row[0]) is not list or len(row[0]) > 400
                    or any(type(t) is not list or len(t) != 2 or type(t[1]) is not int or type(t[0]) is not list
                           or len(t[0]) != len(row[1]) or any(type(k) is not int or k < 0 for k in t[0])
                           for t in row[0])):
                raise ValueError('invalid settle answer')
    for slot, atoms in d['tests'].items():
        if slot not in SLOTS or type(atoms) is not list or len(atoms) > 8 or not all(
                type(a) is list and valid_atom(a) for a in atoms):
            raise ValueError('invalid settle test')


def merge(d, slot, rows):
    """Add answers a job returned, without repeats, keeping the newest of each kind."""
    kept = d['answers'].setdefault(slot, [])
    seen = {json_key(r) for r in kept}
    for r in rows:
        if json_key(r) not in seen:
            seen.add(json_key(r))
            kept.append(r)
    yes = [r for r in kept if r[2]][-KEEP_YES:]
    no = [r for r in kept if not r[2]][-KEEP_NO:]
    d['answers'][slot] = yes+no


def json_key(row):
    import json
    return json.dumps(row[:2])


def relearn_cost(d, slot):
    return 1+len(d['answers'].get(slot, []))*(len(ATOMS)+len(GUARDS)*len(SPLITS)*len(ATOMS))


def relearn(d, slot):
    """Learn a test for a slot once enough answers are stored. Returns the atoms, or None if not yet."""
    rows = d['answers'].get(slot, [])
    if len(rows) < ENOUGH or sum(r[2] for r in rows) < MIN_YES:
        return None
    examples = [decode(r) for r in rows]
    base = learn(examples)
    atoms = [list(a) for a in base+grow(examples, base)]
    if d['tests'].get(slot) != atoms:
        d['audit'][slot] = 0                    # a changed test is audited from the start
    d['tests'][slot] = atoms
    return atoms


def audited(d, slot, checked, wrong):
    """Record an audit. Returns True when the test must be learned again."""
    if wrong:
        d['audit'][slot] = 0
        return True
    d['audit'][slot] = d['audit'].get(slot, 0)+checked
    return False


def trusted(d, slot):
    return d['audit'].get(slot, 0) >= AUDIT_TARGET


# ---------------------------------------------------------------- patterns learned from the boundary's reasons
# When the boundary settles a cell by weighted AM-GM it can say how: each negative term t^m was paid for by weighted
# positive terms t^(e_i). Written as offsets d_i = e_i - m with their weights, an allocation is a pattern that can be
# tried on other polynomials. Any pattern with weights summing to one and sum w_i d_i = 0 is a valid AM-GM step, so a
# 'yes' from patterns is always a true statement; the boundary's own search may still not find the same allocation.

PATTERN_LIMIT = 64


def pattern(m, parts):
    """A normalised pattern from one allocation, or None if it is not a valid AM-GM step."""
    from fractions import Fraction
    rows = tuple(sorted((tuple(a-b for a, b in zip(e, m)), Fraction(*w)) for e, w in parts))
    if sum(w for _, w in rows) != 1 or any(sum(w*d[k] for d, w in rows) for k in range(len(m))):
        return None
    return rows


def closure(rows):
    """The pattern under every permutation of the coordinates."""
    n = len(rows[0][0])
    return {tuple(sorted((tuple(d[i] for i in perm), w) for d, w in rows)) for perm in permutations(range(n))}


def learn_patterns(witnesses, limit=PATTERN_LIMIT):
    """witnesses: lists of allocations from the boundary. Keep the most frequent patterns, closed under permutation."""
    from collections import Counter
    seen = Counter()
    for allocations in witnesses:
        for m, parts in allocations:
            rows = pattern(m, parts)
            if rows is not None:
                for r in closure(rows):
                    seen[r] += 1
    return [r for r, _ in sorted(seen.items(), key=lambda x: (-x[1], x[0]))[:limit]]


def scaled(patterns, factors=(2, 3)):
    """Each pattern with its offsets multiplied by k: still a valid AM-GM step (the weights are unchanged and the
    weighted offsets still sum to zero). Lets a pattern learned on cubes serve sixth powers."""
    out = list(patterns)
    for rows in patterns:
        for k in factors:
            r = tuple(sorted((tuple(k*x for x in d), w) for d, w in rows))
            if r not in out:
                out.append(r)
    return out


def shape_limits(polynomials):
    """The largest numbers of negative and positive terms among polynomials the boundary settled by AM-GM."""
    neg = max((sum(c < 0 for e, c in p.items() if any(e)) for p in polynomials), default=0)
    pos = max((sum(c > 0 for e, c in p.items() if any(e)) for p in polynomials), default=0)
    return [neg, pos]


FEATURES = ('negative terms', 'positive terms', 'degree', 'largest exponent', 'variables')


def features(p):
    terms = [(e, c) for e, c in p.items() if any(e)]
    return (sum(c < 0 for _, c in terms), sum(c > 0 for _, c in terms), max((sum(e) for e, _ in terms), default=0),
            max((max(e) for e, _ in terms), default=0), sum(any(e[i] for e, _ in terms) for i in range(len(next(iter(p))))))


def learn_guard(polynomials):
    """The range of each feature over polynomials the boundary settled by AM-GM. Nothing in that sample falls outside."""
    rows = [features(p) for p in polynomials]
    return [[min(r[i] for r in rows), max(r[i] for r in rows)] for i in range(len(FEATURES))] if rows else None


def inside(guard, p):
    return all(lo <= x <= hi for x, (lo, hi) in zip(features(p), guard))


class Patterns:
    """A settle test from learned AM-GM patterns, with the termwise bound on what is left. limits, learned from the
    witnesses, skip polynomials with more negative or positive terms than any the boundary settled this way. guard,
    if given, is a range for each of FEATURES and replaces limits. With remember on, the allocation for a polynomial is
    computed once and looked up afterwards; only the termwise check on what is left depends on the cell."""
    def __init__(self, patterns, audit=None, limits=None, guard=None, remember=False):
        self.patterns, self.audit, self.found, self.wrong = list(patterns), audit, [], []
        self.limits, self.guard, self.memo = limits, guard, ({} if remember else None)
        # Index by offset, so a negative term only tries patterns that reach a positive term it has.
        self.by_offset = {}
        for rows in self.patterns:
            for d, _ in rows:
                self.by_offset.setdefault(d, []).append(rows)

    def forget(self):
        if self.memo is not None:
            self.memo.clear()

    def allocate(self, p, sizes, m):
        m.pay('settle_pattern', 1)
        if self.guard is not None and not inside(self.guard, p):
            return False, []
        if self.memo is None:
            return self.split(p, sizes, m)
        key = tuple(sorted(p.items()))
        m.pay('settle_memo', 1+len(p))
        if key not in self.memo:
            self.memo[key] = self.paid(p, m)
        left, used = self.memo[key]
        if not used:
            return False, used
        m.pay('settle_pattern', 1+len(left))
        return atom(('negative', 'far'), left, sizes), used

    def split(self, p, sizes, m):
        if self.guard is None and self.limits is not None:
            neg, pos = shape_limits([p])
            if neg > self.limits[0] or pos > self.limits[1]:
                return False, []
        left, used = self.paid(p, m)
        if not used:
            return False, used
        return atom(('negative', 'far'), left, sizes), used

    def paid(self, p, m, record=None):
        """Allocate what the patterns can pay for. Returns what is left and the patterns used. record, if given,
        receives each allocation as (negative term, [(positive term, weight), ...]), for writing amgm steps."""
        from fractions import Fraction
        zero = (0,)*len(next(iter(p)))
        positive = {e: Fraction(c) for e, c in p.items() if c > 0 and e != zero}
        rest = {e: Fraction(c) for e, c in p.items() if c < 0 or e == zero}
        used = []
        for t in sorted((e for e in rest if e != zero and rest[e] < 0), key=lambda e: rest[e]):
            need, done, tried = -rest[t], False, set()
            for e in list(positive):
                m.pay('settle_pattern', 1)
                for rows in self.by_offset.get(tuple(a-b for a, b in zip(e, t)), ()):
                    if rows in tried:
                        continue
                    tried.add(rows)
                    m.pay('settle_pattern', len(rows))
                    targets = [(tuple(a+b for a, b in zip(t, d)), w) for d, w in rows]
                    if all(x in positive and positive[x] >= need*w for x, w in targets):
                        for x, w in targets:
                            positive[x] -= need*w
                        del rest[t]
                        used.append(rows)
                        if record is not None:
                            record.append((t, [(x, Fraction(w)) for x, w in targets]))
                        done = True
                        break
                if done:
                    break
        return {**{e: c for e, c in positive.items() if c}, **rest}, used

    def allocations(self, p, sizes):
        """For the step writer: the allocations the patterns make for p, or None."""
        from psolve.universal_discovery import Meter
        record = []
        _, used = self.paid(p, Meter(10**12), record)
        return record or None

    def __call__(self, p, sizes, m):
        yes, used = self.allocate(p, sizes, m)
        if yes and self.audit is not None:
            m.pay('settle_query', 1+len(p)+len(sizes)**3)
            truth = self.audit(dict(p), list(sizes))
            self.found.append((dict(p), list(sizes), truth))
            if not truth:
                self.wrong.extend(used)
            return truth
        return yes
