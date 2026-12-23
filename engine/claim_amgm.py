"""AM-GM patterns in the hub: learned from the boundary's reasons, used through step proofs.

AM-GM is not among the engine's own arguments (claims.MISSING). The hub fills that slot with a Learner:

1. Use the learned patterns (claim_settle.Patterns). When they pay for every negative term and the termwise bound
   covers the rest, the cell is settled, and the allocation is known.
2. Where the patterns fail, and learning is on, ask the boundary why it would settle the cell (`explain`). Its answer
   is paid for from the engine's budget. An AM-GM answer comes with the boundary's allocation, which is kept.
3. Every allocation, learned or asked, is offered to the step writer (`allocations`), so the proof the engine
   submits carries the allocation as amgm steps. The boundary checks those steps rather than searching for its own
   allocation, which is what made patterns lose claims in the thirteenth comparison.

Upkeep (questions_worker) stores the allocations jobs return and learns the patterns again from all of them.
"""
from fractions import Fraction

import claim_settle as S

KEEP = 400                       # allocations kept, newest first
SETTLED = 400                    # polynomials kept for the guard
EVIDENCE = 200                   # allocations one job may return
ENOUGH = 1                       # allocations before patterns are learned (every pattern is a valid step)
QUESTIONS = 60                   # questions one job may ask
DRY = 25                         # stop asking after this many 'no' answers in a row
SPEND = 8000                     # work one job may spend probing and asking (4% of the claims route's cap)


def initial(learn=True):
    return dict(learn=learn, witnesses=[], settled=[], patterns=[], guard=None)


def encode_poly(p):
    return [[list(e), c] for e, c in sorted(p.items())]


def decode_poly(rows):
    return {tuple(e): c for e, c in rows}


def encode_patterns(pats):
    return [[[list(d), [w.numerator, w.denominator]] for d, w in r] for r in pats]


def decode_patterns(rows):
    return [tuple((tuple(d), Fraction(*w)) for d, w in r) for r in rows]


def check(d):
    """Validate a stored AM-GM state."""
    if type(d) is not dict or set(d) != {'learn', 'witnesses', 'settled', 'patterns', 'guard'} \
            or type(d['learn']) is not bool:
        raise ValueError('invalid amgm state')
    if type(d['witnesses']) is not list or len(d['witnesses']) > KEEP:
        raise ValueError('invalid amgm witnesses')
    for w in d['witnesses']:
        if type(w) is not list or not w or len(w) > 16:
            raise ValueError('invalid amgm witness')
        for m, parts in w:
            if type(m) is not list or not all(type(k) is int and k >= 0 for k in m) or type(parts) is not list \
                    or not 1 <= len(parts) <= 4:
                raise ValueError('invalid amgm allocation')
            for e, (num, den) in parts:
                if type(e) is not list or len(e) != len(m) or type(num) is not int or type(den) is not int or den < 1:
                    raise ValueError('invalid amgm allocation')
    if type(d['settled']) is not list or len(d['settled']) > SETTLED:
        raise ValueError('invalid amgm settled')
    if type(d['patterns']) is not list or len(d['patterns']) > S.PATTERN_LIMIT:
        raise ValueError('invalid amgm patterns')
    for rows in decode_patterns(d['patterns']):
        if sum(w for _, w in rows) != 1 or any(sum(w*dd[k] for dd, w in rows) for k in range(len(rows[0][0]))):
            raise ValueError('a stored pattern is not an AM-GM step')
    g = d['guard']
    if g is not None and (type(g) is not list or len(g) != len(S.FEATURES)):
        raise ValueError('invalid amgm guard')


def merge(d, witnesses, settled):
    d['witnesses'] = (d['witnesses']+[w for w in witnesses if w not in d['witnesses']])[-KEEP:]
    d['settled'] = (d['settled']+[p for p in settled if p not in d['settled']])[-SETTLED:]


def relearn_cost(d):
    return 1+sum(len(w) for w in d['witnesses'])*8+len(d['settled'])*len(S.FEATURES)


def relearn(d):
    """Learn patterns and the guard from every stored allocation. Returns the patterns, or None if too few."""
    if len(d['witnesses']) < ENOUGH:
        return None
    found = S.learn_patterns(d['witnesses'])
    d['patterns'] = encode_patterns(found)
    d['guard'] = S.learn_guard([decode_poly(p) for p in d['settled']])
    return found


class Learner:
    """The AM-GM slot: learned patterns first, then (when ask is given) the boundary's reason."""

    def __init__(self, patterns=(), guard=None, ask=None):
        self.patterns = S.Patterns(list(patterns), guard=guard, remember=True) if patterns else None
        self.ask = ask
        self.memo = {}                       # polynomial -> allocations the boundary gave
        self.witnesses, self.settled = [], []
        self.asked = self.by_patterns = self.dry = self.spent = 0

    @staticmethod
    def key(p):
        return tuple(sorted(p.items()))

    def __call__(self, p, sizes, m):
        if self.patterns is not None:
            yes, used = self.patterns.allocate(p, sizes, m)
            if yes:
                self.by_patterns += 1
                return True
        if self.ask is None or self.asked >= QUESTIONS or self.dry >= DRY or self.spent >= SPEND:
            return False
        if self.negative_somewhere(p, sizes, m):
            return False                     # the boundary would have to say no
        cost = 1+len(p)+len(sizes)**3
        self.spent += cost
        m.pay('settle_query', cost)
        why = self.ask(dict(p), list(sizes))
        if why == 'refused':
            self.ask = None
            return False
        self.asked += 1
        self.dry = 0 if why is not None else self.dry+1
        if type(why) is tuple and why[0] == 'amgm':
            allocations = why[1]
            self.memo[self.key(p)] = allocations
            if len(self.witnesses) < EVIDENCE:
                self.witnesses.append(allocations)
                self.settled.append(encode_poly(p))
        return why is not None

    def negative_somewhere(self, p, sizes, m):
        """Evaluate p at the corners of the cell (with 1 and 3 on an axis without an end). A negative value means no
        argument can settle the cell, so asking would be wasted."""
        from itertools import product
        axes = [(0, n-1) if n is not None and n > 1 else (0,) if n == 1 else (1, 3) for n in sizes]
        points = list(product(*axes))[:16]
        cost = 1+len(p)*len(points)
        self.spent += cost
        m.pay('settle_probe', cost)
        for x in points:
            total = 0
            for e, c in p.items():
                t = c
                for k, v in zip(e, x):
                    t *= v**k
                total += t
            if total < 0:
                return True
        return False

    def allocations(self, p, sizes):
        """For the step writer: [(m, [(e, w), ...])] for p, from the boundary's answer or from the patterns."""
        got = self.memo.get(self.key(p))
        if got is not None:
            return [(tuple(mm), [(tuple(e), Fraction(*w)) for e, w in parts]) for mm, parts in got]
        if self.patterns is not None:
            return self.patterns.allocations(p, sizes)
        return None

    def direct_allocations(self, p, sizes):
        """For a direct proof in the original variables: the learned patterns, also at twice and three times their
        offsets."""
        if self.patterns is None:
            return None
        if not hasattr(self, '_scaled'):
            self._scaled = S.Patterns(S.scaled(self.patterns.patterns))
        return self._scaled.allocations(p, sizes)

    def evidence(self):
        return dict(witnesses=self.witnesses, settled=self.settled, asked=self.asked, by_patterns=self.by_patterns)


def learner(state, boundary):
    """The slot's substitute for one hub job, or None when the hub has no AM-GM state."""
    d = state.get('claims', {}).get('amgm')
    if not d:
        return None
    ask = boundary.explain if d['learn'] and boundary is not None and hasattr(boundary, 'explain') else None
    if not d['patterns'] and ask is None:
        return None
    return Learner(decode_patterns(d['patterns']), d['guard'], ask)
