"""New definitions from failed proofs.

When a proof is stuck, the prover asks where the stuck goal stops being true. It replaces a stuck subterm u (such
as mod(m, 2)) by a fresh variable g and evaluates. If the goal with g is false at some values of g, but true at
every value u really takes, the failure has located a missing concept: a yes/no property of g that every value of u
has, and that the goal needs. That is an obstruction, and it comes with data:

    positive examples   the values u takes (with the values of u's other variables)
    negative examples   values of g at which the generalised goal fails

An obstruction is looked for in a failed induction step, or where u captures one of its variables (after
replacing u, that variable appears nowhere else in the goal or its hypotheses).

The engine then searches for a small definition that separates them: first among the predicates it has already
invented, then new definitions by cases on Z and S, with one argument (P(Z) = b, P(S(x)) = body) or two
(P(x, y) by cases on both, with recursion on both). A two-argument predicate is tried with its second argument a
variable of u, a small numeral, or one more than a variable. No predicate is supplied and none is named: it is
whatever separates the examples, so "less than 2" may come out as P(Z) = true, P(S(x)) = eqn(x, 0).

A candidate is kept only when both of its lemmas are proved:

    L1  P(u) = true                              every value of u has the property
    L2  ite(P(g), G[g], rhs) = rhs               the generalised goal holds wherever P holds (and the hypotheses
                                                 of the stuck branch, as further conditions)

The stuck goal then closes with an instance of L2 at g := u, simplified by L1. Rejected candidates are removed with
their definition and lemmas, and counted. Kept ones stay in the theory, so later tasks try them first.
"""
import random

from . import defs as D
from . import induct as I


class Inventor(I.Prover):
    def __init__(self, th, lemmas=None, invent=True, max_candidates=4, max_obstructions=6, **kw):
        kw.setdefault('natural_cases', True)
        super().__init__(th, lemmas, **kw)
        self.invent = invent
        self.max_candidates = max_candidates
        self.max_obstructions = max_obstructions
        self.inventing = False
        self.seen = set()
        self.record = dict(obstructions=0, proposed=[], kept=[], rejected=[])
        self.uses = []                            # (predicate, subterm) for each kept property, across tasks
        self.abstractions = []                    # abstract.py: one definition standing for several

    def child(self, th, **kw):
        for k in ('max_work', 'step_limit', 'speculate', 'natural_cases'):
            kw.setdefault(k, getattr(self, k))
        p = Inventor(th, self.lemmas, invent=self.invent, max_candidates=self.max_candidates,
                     max_obstructions=self.max_obstructions, **kw)
        p.certs = list(self.certs)
        p.inactive = set(self.inactive)
        p.strategy = self.strategy
        p.strong = self.strong
        p.plain = self.plain
        p.uses = list(self.uses)
        p.abstractions = list(self.abstractions)
        return p

    # ------------------------------------------------------------ obstruction
    def stuck_hook(self, l, r, hyps, ind, cases, eqk):
        if not self.invent or self.inventing:
            return None
        if (self.kind(l) == 'bool' or self.kind(r) == 'bool') and r not in (D.T, D.F):
            return None                           # a boolean goal is handled only against true or false
        key = (l, r, hyps)
        if key in self.seen:
            return None
        self.seen.add(key)
        if self.record['obstructions'] >= self.max_obstructions:
            return None
        us = []
        for t in (l, r):
            atoms(t, self.th, us)
        us.sort(key=I.size)
        more = []
        for t in tuple(x for h in hyps for x in h):
            atoms(t, self.th, more)
        us += sorted((u for u in more if u not in us), key=I.size)
        for u in us[:3]:
            if not (self.in_step or captures(u, l, r, hyps)):
                continue                          # u is not where the missing property lives
            obs = self.obstruction(l, r, hyps, u)
            if obs is None:
                continue
            self.record['obstructions'] += 1
            if not obs['neg']:
                # the goal with u generalised already holds under its hypotheses: what is missing is a lemma
                # with those hypotheses as conditions, not a property
                c = self.try_predicate((None, None, lambda t: D.T, None), l, r, hyps, obs)
                if c is not None:
                    return c
                continue
            for spec in self.candidates(obs):
                c = self.try_predicate(spec, l, r, hyps, obs)
                if c is not None:
                    return c
        return None

    def obstruction(self, l, r, hyps, u, samples=80, seed=11):
        vs = list(dict.fromkeys(D.variables(l)+D.variables(r)+[v for h in hyps for x in h for v in D.variables(x)]))
        g = self.fresh('g')
        gv = D.v(g)
        lg, rg = I.replace(l, u, gv), I.replace(r, u, gv)
        hg = tuple((I.replace(s, u, gv), I.replace(t, u, gv)) for s, t in hyps)
        uv = D.variables(u)
        ev = self.th.evaluator()
        rng = random.Random(seed)
        pos, neg = [], []
        for _ in range(samples):
            env = {v: rng.randint(0, 7) for v in vs}
            try:
                if any(ev(s, env) != ev(t, env) for s, t in hyps):
                    continue
                params = tuple(env[v] for v in uv)
                pos.append((ev(u, env), params))
                for val in range(0, 7):
                    e2 = dict(env)
                    e2[g] = val
                    if all(ev(s, e2) == ev(t, e2) for s, t in hg) and ev(lg, e2) != ev(rg, e2):
                        neg.append((val, params))
            except D.Big:
                continue
        if not pos or set(pos) & set(neg):
            return None
        return dict(u=u, g=g, lg=lg, rg=rg, hg=hg, pos=sorted(set(pos)), neg=sorted(set(neg)), uvars=uv)

    # ------------------------------------------------------------ candidates
    def candidates(self, obs):
        """Predicate specs (name, equations or None if already defined, arity, argument builder) consistent with
        the examples, library first, then new definitions, smallest first."""
        uv = obs['uvars']
        x, y = D.v('x'), D.v('y')
        bools = (D.T, D.F)
        lib = [n for n in self.th.order if invented(n) and self.th.kinds.get(n) == 'bool']
        first = [ab['name'] for ab in self.abstractions]
        lib = [n for n in first if n in lib]+[n for n in lib if n not in first]
        lib1 = [n for n in lib if len(self.th.eqs[n][0][0]) == 2]
        lib2 = [n for n in lib if len(self.th.eqs[n][0][0]) == 3]
        seconds = [D.v(v) for v in uv]+[D.num(k) for k in (1, 2, 3)]+[D.S(D.v(v)) for v in uv]
        seconds += [t for t in numerals(obs['u']) if t not in seconds]   # the subterm's own constants
        specs = []
        for n in lib1:
            specs.append((n, None, lambda t, n=n: (n, t), None))
        for n in lib2:
            for s in seconds:
                specs.append((n, None, lambda t, n=n, s=s: (n, t, s), s))
                specs.append((n, None, lambda t, n=n, s=s: (n, s, t), s))
        new = '@'
        bodies1 = [D.T, D.F, (new, x), ('eqn', x, D.Z), ('eqn', x, D.num(1))]+[(n, x) for n in lib1]
        for b0 in bools:
            for body in bodies1:
                eqs = [((new, D.Z), b0), ((new, D.S(x)), body)]
                specs.append((None, eqs, lambda t: (new, t), None))
        for c00 in bools:
            for c01 in bools:
                for c10 in bools:
                    for body in (D.T, D.F, (new, x, y)):
                        eqs = [((new, D.Z, D.Z), c00), ((new, D.Z, D.S(y)), c01), ((new, D.S(x), D.Z), c10),
                               ((new, D.S(x), D.S(y)), body)]
                        for s in seconds:
                            specs.append((None, eqs, lambda t, s=s: (new, t, s), s))
                            specs.append((None, eqs, lambda t, s=s: (new, s, t), s))
        out = []
        tables = set()
        for name, eqs, build, second in specs:
            th = self.th.copy()
            nm = name
            if eqs is not None:
                nm = '_cand'
                th.define(nm, [(rename(lhs, new, nm), rename(rhs, new, nm)) for lhs, rhs in eqs], 'bool')
            ev = th.evaluator()
            gv = D.v('_g')

            def value(val, params):
                env = dict(zip(obs['uvars'], params))
                env['_g'] = val
                return ev(rename(build(gv), new, nm), env)
            try:
                if not all(value(v, p) is True for v, p in obs['pos']):
                    continue
                if not all(value(v, p) is False for v, p in obs['neg']):
                    continue
                table = tuple(value(v, p) for v in range(8) for p in sorted({p for _, p in obs['pos']})[:6])
            except (D.Big, KeyError, ValueError):
                continue
            if table in tables:
                continue                            # the same property in another form
            tables.add(table)
            out.append((name, eqs, build, second))
            if len(out) >= self.max_candidates:
                break
        return out

    # ------------------------------------------------------------ trying one
    def try_predicate(self, spec, l, r, hyps, obs):
        name, eqs, build, _ = spec
        saved = (len(self.lemmas), len(self.certs))
        new = eqs is not None
        plain = name is None and eqs is None      # a conditional lemma, no property
        if new:
            name = f'p{sum(1 for n in self.th.order if invented(n))+1}'
            self.th.define(name, [(rename(a, '@', name), rename(b, '@', name)) for a, b in eqs], 'bool')
            self.refresh()
        u, g = obs['u'], obs['g']
        gv = D.v(g)
        pu = rename(build(u), '@', name or '@')
        pg = rename(build(gv), '@', name or '@')
        shown = describe(self.th, name) if new else (name or 'none: a conditional lemma')
        entry = dict(predicate=shown, use=D.show(pu), stuck=f'{D.show(l)} = {D.show(r)}',
                     positives=len(obs['pos']), negatives=len(obs['neg']))
        self.record['proposed'].append(entry)
        self.inventing = True
        try:
            l2 = None
            for with_eqs in (False, True):
                conds = []
                for s, t in obs['hg']:
                    if t in (D.T, D.F) and s[0] not in ('v',) and self.kind(s) == 'bool':
                        conds.append((s, t == D.T))
                    elif with_eqs:
                        conds.append((('eqn', s, t), True))
                # ite's branches are naturals: a boolean goal is compared through the indicator
                lg, rg = obs['lg'], obs['rg']
                if self.kind(l) == 'bool':
                    lg, rg = ('ind', lg), ('ind', rg)
                inner = lg
                for c, pol in reversed(conds):
                    inner = ('ite', c, inner, rg) if pol else ('ite', c, rg, inner)
                cand = (inner, rg) if plain else (('ite', pg, inner, rg), rg)
                if plain and not conds:
                    continue
                if self.plausible(*cand, trials=40):
                    l2 = cand
                    break
            if l2 is None:
                return self.reject(entry, 'the generalised goal fails where the property holds', saved, name, new)
            i1, l1c = None, None
            if not plain:
                if self.plausible(pu, D.T, trials=40):
                    c1 = self.prove(pu, D.T)
                    if c1 is None:
                        return self.reject(entry, f'could not prove {D.show(pu)} = true', saved, name, new)
                    self.add_lemma(pu, D.T, c1)
                else:
                    # the property holds only under the branch's hypotheses: L1 with them as conditions
                    inner = ('ind', pu)
                    for s_, t_ in reversed(hyps):
                        if t_ in (D.T, D.F) and self.kind(s_) == 'bool':
                            inner = ('ite', s_, inner, D.num(1)) if t_ == D.T else ('ite', s_, D.num(1), inner)
                        else:
                            inner = ('ite', ('eqn', s_, t_), inner, D.num(1))
                    l1c = (inner, D.num(1))
                    if inner == ('ind', pu) or not self.plausible(*l1c, trials=40):
                        return self.reject(entry, 'the property does not hold of the values', saved, name, new)
                    c1 = self.prove(*l1c)
                    if c1 is None:
                        return self.reject(entry, f'could not prove {D.show(pu)} = true under the hypotheses',
                                           saved, name, new)
                    i1 = self.add_lemma(*l1c, c1)
            c2 = self.prove(*l2)
            if c2 is None:
                return self.reject(entry, 'could not prove the goal under the property', saved, name, new)
            i2 = self.add_lemma(*l2, c2)
            b = {g: u}
            inst2 = (D.subst(l2[0], b), D.subst(l2[1], b))

            def close(hs):
                nh, wrap = self.settle(hs)
                self.local = 0
                try:
                    c = self.attempt(l, r, nh, None, 0, 2, False)
                except I.Budget:
                    c = None
                return c and wrap(c)
            boolean = self.kind(l) == 'bool'
            if boolean and i1 is not None:
                return self.reject(entry, 'a boolean goal with a conditional property', saved, name, new)
            if boolean:
                # the instance gives ind(l) = ind(r); split on l, so each branch closes by rewriting or absurdity
                ht = hyps+((l, D.T),)+(((l[1], l[2]),) if l[0] == 'eqn' else ())
                hf = hyps+((l, D.F),)
                ct, cf = close(ht+(inst2,)), close(hf+(inst2,))
                cert = ct and cf and ('cases', l, ('inst', i2, b, ct), ('inst', i2, b, cf))
            elif i1 is None:
                c = close(hyps+(inst2,))
                cert = c and ('inst', i2, b, c)
            else:
                # split on the property: where it fails, L1's instance contradicts the hypotheses
                ct = close(hyps+((pu, D.T), inst2))
                cf = close(hyps+((pu, D.F), l1c))
                cert = ct and cf and ('cases', pu, ('inst', i2, b, ct), ('inst', i1, {}, cf))
            if cert is None:
                return self.reject(entry, 'the instance did not close the goal', saved, name, new)
            entry['kept'] = True
            self.record['kept'].append(entry)
            if not plain:
                self.uses.append((name, u))
            return cert
        finally:
            self.inventing = False

    def kind(self, t):
        if t[0] in ('true', 'false'):
            return 'bool'
        return self.th.kinds.get(t[0], 'nat') if t[0] in self.th.kinds else 'nat'

    def reject(self, entry, why, saved, name, new):
        entry['rejected'] = why
        self.record['rejected'].append(entry)
        del self.lemmas[saved[0]:]
        del self.certs[saved[1]:]
        self.inactive = {i for i in self.inactive if i < saved[0]}
        if new:
            self.th.undefine(name)
        self.refresh()
        return None

    def refresh(self):
        self.order = I.Order(self.th)
        self.rules_cache.clear()


def atoms(t, th, out):
    """Stuck natural-valued subterms that are not sums or products, such as mod(m, 2): the things a missing
    property could be about."""
    if t[0] == 'v':
        return out
    for a in t[1:]:
        atoms(a, th, out)
    if t[0] in th.eqs and t[0] not in set(getattr(th, 'arith', I.ARITH)) | {'ite', 'eqn', 'ind'} \
            and th.kinds.get(t[0]) == 'nat' \
            and D.variables(t) and t not in out:
        out.append(t)
    return out


def captures(u, l, r, hyps):
    """After replacing u by a fresh variable, some variable of u appears nowhere else: u holds everything the goal
    knows about it, so a property of u's values is all that can be missing."""
    g = ('v', '_cap')
    rest = set()
    for t in (l, r)+tuple(x for h in hyps for x in h):
        rest |= set(D.variables(I.replace(t, u, g)))
    return any(v not in rest for v in D.variables(u))


def numerals(t, out=None):
    """Maximal numeral subterms (S(...(0)) chains) of a term."""
    out = [] if out is None else out
    if t[0] == 'v':
        return out
    k, u = 0, t
    while u[0] == 'S':
        k, u = k+1, u[1]
    if u == D.Z and k > 0:
        if t not in out:
            out.append(t)
        return out
    for a in t[1:]:
        numerals(a, out)
    return out


def invented(name):
    return name[0] == 'p' and name[1:].isdigit()


def rename(t, old, new):
    if t[0] == 'v':
        return t
    h = new if t[0] == old else t[0]
    return (h,)+tuple(rename(a, old, new) for a in t[1:])


def describe(th, name):
    return '; '.join(f'{D.show(l)} = {D.show(r)}' for l, r in th.eqs[name])


def table(th, name, top=6):
    """Its values at small arguments, to compare with familiar relations afterwards."""
    ar = len(th.eqs[name][0][0])-1
    ev = th.evaluator()
    if ar == 1:
        return {i: ev((name, D.num(i)), {}) for i in range(top)}
    return {(i, j): ev((name, D.num(i), D.num(j)), {}) for i in range(top) for j in range(top)}
