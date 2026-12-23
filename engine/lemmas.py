"""Lemmas: facts the engine proved once, kept as closed statements with their proofs, and used again on claims of
other shapes.

A checked proof often contains a step with no hypotheses proving an inequality p >= 0 that no cheap method gives
(its proof needed a cover or a case split): for every value of its variables it holds, so it is a lemma, for all x:
p(x) >= 0. `harvest` keeps such steps, with the steps they depend on, as closed for-all statements. It also makes
them smaller: a variable whose value 0 still leaves a nontrivial fact is set to 0 by an instance step, so
a**2 + b**2 - a >= 0 also gives a**2 - a >= 0, the part that carries the difficulty.

The prover uses lemmas where its cheap closers fail (`Prover.close_ge`): an instance of a lemma at terms of the goal
(a variable, its negative, its square, or 0), times a positive multiplier, is subtracted from the goal, and what
is left must be evidently nonnegative or a sum of squares; up to two instances may be used. The lemma's proof is
copied into the proof once, then instantiated. Nothing here is trusted: the boundary checks every proof that uses a
lemma, as it checks any other.
"""
from fractions import Fraction
from itertools import product
import json

import steplang as S
import stepwrite as W

MAX = 40                 # lemmas kept
MAX_STEPS = 400          # steps of a lemma's proof
MAX_VARS = 3
MIN_STEPS = 3            # a step proved in fewer steps is not worth keeping


def cheap(q):
    """Whether the prover's cheap closers prove q >= 0 with no hypotheses."""
    if S.evidently(q, {}) is None:
        return True
    try:
        return W.gram_squares(q, sorted(S.variables(q))) is not None
    except Exception:
        return False


def statement(step):
    try:
        return [S.formula(g) for g in step.get('given', [])], S.formula(step['show'])
    except Exception:
        return None


def collect(steps, sid):
    """The steps the step sid depends on, in order, ending at it."""
    i = next(k for k, st in enumerate(steps) if st['id'] == sid)
    need = {sid}
    for st in reversed(steps[:i+1]):
        if st['id'] in need:
            need.update(st.get('from', []))
    return [st for st in steps[:i+1] if st['id'] in need]


class Lemma:
    def __init__(self, names, q, steps, uses=0, source=''):
        self.names, self.q, self.steps, self.uses, self.source = list(names), q, steps, uses, source

    @property
    def formula(self):
        f = S.atom('ge', self.q)
        for x in reversed(self.names):
            f = ('forall', x, None, None, f)
        return f

    def key(self):
        """The statement up to the names of its variables."""
        import prover
        return prover.shape(self.formula)[0]+repr(prover.shape(self.formula)[1])

    def export(self):
        return dict(names=self.names, q=S.show_poly(self.q), steps=self.steps, uses=self.uses, source=self.source)

    @classmethod
    def load(cls, d):
        return cls(d['names'], S.parse(d['q'], fractions=True), d['steps'], int(d.get('uses', 0)), d.get('source', ''))


def renumber(steps, tag):
    """The steps with ids tag1, tag2, ... (references follow)."""
    import prover
    ren = {st['id']: f'{tag}{i+1}' for i, st in enumerate(steps)}
    out = []
    for st in steps:
        row = dict(st, id=ren[st['id']])
        if 'from' in st:
            row['from'] = [ren[r] for r in st['from']]
        if 'use' in st:
            row['use'] = prover.rename_refs(st['use'], ren)
        out.append(row)
    return out


def close(steps, names, q):
    """A closed proof of for all names: q >= 0 from steps whose last proves q >= 0 with no hypotheses."""
    b = W.Builder()
    b.out = renumber(steps, 'p')
    last = b.out[-1]['id']
    f = S.atom('ge', q)
    for x in reversed(names):
        f = ('forall', x, None, None, f)
    # generalize from the inside out: the last name first
    g = S.atom('ge', q)
    for x in reversed(names):
        g = ('forall', x, None, None, g)
        last = b.emit([], g, 'generalize', [last])
    return renumber(b.out, 'p')


def specialise(lemma, values):
    """A lemma with some variables replaced (values: name -> polynomial), proved from the lemma by instance steps."""
    b = W.Builder()
    b.out = renumber(lemma.steps, 'p')
    cur = b.out[-1]['id']
    f = lemma.formula
    for x in lemma.names:
        t = values.get(x, S.var(x))
        f = S.subst(f[4], x, t, b.meter)
        cur = b.emit([], f, 'instance', [cur], {'term': S.show_poly(t)})
    keep = [x for x in lemma.names if x not in values]
    q = S.thaw(f[1])
    g = f
    for x in reversed(keep):
        g = ('forall', x, None, None, g)
        cur = b.emit([], g, 'generalize', [cur])
    return Lemma(keep, q, renumber(b.out, 'p'), source=lemma.source)


class Library:
    def __init__(self, entries=None):
        self.entries = list(entries or [])
        self.added = 0

    def has(self, lemma):
        k = lemma.key()
        return any(e.key() == k for e in self.entries)

    def add(self, lemma):
        if len(lemma.steps) > MAX_STEPS or not lemma.names or len(lemma.names) > MAX_VARS or self.has(lemma):
            return False
        self.entries.append(lemma)
        self.added += 1
        self.entries.sort(key=lambda e: (-e.uses, len(e.names), len(e.q)))
        del self.entries[MAX:]
        return True

    def harvest(self, proof, source=''):
        """Keep the proof's nontrivial closed inequalities as lemmas, with their smaller forms. Returns how many."""
        steps = proof['steps']
        n = 0
        for st in steps:
            seq = statement(st)
            if seq is None or seq[0] or seq[1][0] != 'ge':
                continue
            q = S.thaw(seq[1][1])
            names = sorted(S.variables(q))
            if not names or len(names) > MAX_VARS or cheap(q):
                continue
            sub = collect(steps, st['id'])
            if len(sub) < MIN_STEPS:
                continue
            lemma = Lemma(names, q, close(sub, names, q), source=source)
            n += self.add(lemma)
            # smaller forms: set a variable to 0 while the fact stays nontrivial
            cur = lemma
            while len(cur.names) > 1:
                for x in cur.names:
                    q0 = S.substitute(cur.q, x, {}, S.Meter(10**6))
                    if S.variables(q0) and not cheap(q0):
                        cur = specialise(cur, {x: {}})
                        n += self.add(cur)
                        break
                else:
                    break
        return n

    def export(self):
        return [e.export() for e in self.entries]

    @classmethod
    def load(cls, data):
        return cls([Lemma.load(d) for d in (data or [])])


def check_store(data):
    """Validate stored lemmas."""
    if type(data) is not list or len(data) > MAX:
        raise ValueError('invalid lemmas')
    for d in data:
        if type(d) is not dict or set(d) - {'names', 'q', 'steps', 'uses', 'source'}:
            raise ValueError('invalid lemmas')
        if type(d['names']) is not list or not 1 <= len(d['names']) <= MAX_VARS:
            raise ValueError('invalid lemmas')
        if not all(type(x) is str and x.isidentifier() for x in d['names']):
            raise ValueError('invalid lemmas')
        if type(d['steps']) is not list or len(d['steps']) > MAX_STEPS or len(json.dumps(d['steps'])) > 400_000:
            raise ValueError('invalid lemmas')
        S.parse(d['q'], fractions=True)
        if type(d.get('uses', 0)) is not int or type(d.get('source', '')) is not str or len(d.get('source', '')) > 2000:
            raise ValueError('invalid lemmas')


# ---------------------------------------------------------------- use

def terms(names):
    """Candidate terms for a lemma's variable: 0, and each goal variable, its negative and its square."""
    out = [{}]
    for x in names:
        out += [S.var(x), {((x, 1),): Fraction(-1)}, {((x, 2),): Fraction(1)}]
    return out


def instances(lemma, names, meter, limit=400):
    """(values, q') for instances of the lemma at the goal's terms, at most limit."""
    cands = terms(names)
    n = 0
    for combo in product(cands, repeat=len(lemma.names)):
        if all(not t for t in combo):
            continue
        q = dict(lemma.q)
        for x, t in zip(lemma.names, combo):
            q = S.substitute(q, x, t, meter)
        if q:
            yield dict(zip(lemma.names, combo)), q
        n += 1
        if n >= limit:
            return


def multipliers(p, q):
    """Positive multipliers to try for p - lam*q: 1, and the ratios on monomials where p and q have negative
    coefficients."""
    out = [Fraction(1)]
    for m, c in q.items():
        if c < 0 and p.get(m, 0) < 0:
            lam = p[m]/c
            if lam > 0 and lam not in out:
                out.append(lam)
    return out[:4]
