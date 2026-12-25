"""Moves on definitions: unfold, rewrite with proved equations, split on a condition, generalise, and split a natural
into Z or S(m) (induction). Lemmas are found by the engine itself, by evaluating small terms and proving the
equalities they suggest (theory exploration), and on the fly when a proof is stuck. Nothing about arithmetic is
supplied beyond the definitions in defs.py.

Every proof is a certificate, a tree of the moves above with each rewrite step recorded (equation, direction,
position), so that a checker that shares no code with this file can replay it (boundary/induction.py).

Rewriting is ordered: an equation is used in whichever direction makes the term smaller in a lexicographic path
order (later definitions above earlier ones, function symbols above S, Z and the variables). That makes rewriting
terminate, and with commutativity and associativity among the lemmas it sorts sums and products into a normal form.

Certificate nodes:
    ('join', steps_l, steps_r)            both sides rewrite to the same term
    ('rw', steps_l, steps_r, c)           rewrite both sides, then c proves the new goal
    ('cases', cond, c_true, c_false)      cond is true or false; in the first branch the hypotheses gain cond = true
                                          (and s = t when cond is eqn(s, t)), in the second cond = false
    ('induct', var, m, c_base, c_step)    var := Z; var := S(m) with the hypothesis goal[var := m]
    ('gen', term, fresh, c)               replace every occurrence of term, in goal and hypotheses, by a new variable
    ('subst', k, c)                       hypothesis k is var = term: replace var by term everywhere
    ('hypnorm', k, steps_l, steps_r, c)   rewrite hypothesis k's sides
    ('natcases', var, m, c_zero, c_succ) var := Z and var := S(m), in goal and hypotheses (var may be fixed)
    ('absurd', k)                         hypothesis k has different constructors on its two sides
    ('eqhyp', k, c)                       hypothesis k is eqn(s, t) = true: add s = t
    ('inst', i, binding, c)               add an instance of lemma i as a hypothesis
    ('sinduct', var, m, qmap, cb, cs)     induction whose hypothesis holds for all values of the other free
                                          variables (qmap renames each to its quantified name); steps use it as
                                          ('qhyp', k)
A step is (label, direction, path); label is ('def', name, i), ('lemma', i) or ('hyp', k); direction 'lr' or 'rl'.
"""
import itertools
import random
import time

from . import defs as D

ARITH = {'add', 'mul', 'S', 'Z'}


class Budget(Exception):
    pass


def args(t):
    return () if t[0] == 'v' else t[1:]


def match(p, t, b, qvars):
    if p[0] == 'v' and p[1] in qvars:
        if p[1] in b:
            return b[p[1]] == t
        b[p[1]] = t
        return True
    if p[0] != t[0] or len(p) != len(t):
        return False
    if p[0] == 'v':
        return p == t
    return all(match(pi, ti, b, qvars) for pi, ti in zip(p[1:], t[1:]))


def occurs(u, t):
    return t == u or (t[0] != 'v' and any(occurs(u, a) for a in t[1:]))


def replace(t, u, w):
    if t == u:
        return w
    if t[0] == 'v':
        return t
    return (t[0],)+tuple(replace(a, u, w) for a in t[1:])


def size(t):
    return 1 if t[0] == 'v' else 1+sum(size(a) for a in t[1:])


class Order:
    """Lexicographic path order, with variables (fixed in a goal) as the smallest constants."""

    def __init__(self, th):
        self.idx = {name: i for i, name in enumerate(th.order)}
        self.cache = {}

    def key(self, t):
        h = t[0]
        if h == 'v':
            return (0, t[1])
        if h in ('Z', 'true', 'false'):
            return (1, h)
        if h in ('S', 'pair'):
            return (2, h)
        return (3, self.idx.get(h, len(self.idx)), h)

    def gt(self, s, t):
        if s == t:
            return False
        k = (s, t)
        if k in self.cache:
            return self.cache[k]
        r = self._gt(s, t)
        if len(self.cache) > 400_000:
            self.cache.clear()
        self.cache[k] = r
        return r

    def _gt(self, s, t):
        sa, ta = args(s), args(t)
        if any(si == t or self.gt(si, t) for si in sa):
            return True
        ks, kt = self.key(s), self.key(t)
        if ks > kt:
            return all(self.gt(s, tj) for tj in ta)
        if ks == kt:
            for si, ti in zip(sa, ta):
                if si != ti:
                    return self.gt(si, ti) and all(self.gt(s, tj) for tj in ta)
        return False


class Rules:
    """Definitions, lemmas and hypotheses as rewrite rules, with innermost normalisation that records its steps."""

    def __init__(self, prover, hyps, forced=None, base=None, lemmas=True):
        self.p = prover
        self.order = prover.order
        self.by_head = {}
        if base is not None:
            self.by_head = {h: list(rs) for h, rs in base.by_head.items()}
        else:
            for lab, l, r in prover.th.equations():
                self.add(lab, 'lr', l, r, set(D.variables(l)), 'always')
            for i, (l, r) in enumerate(prover.lemmas if lemmas else ()):
                if i in prover.inactive:
                    continue
                q = set(D.variables(l)) | set(D.variables(r))
                self.add(('lemma', i), 'lr', l, r, q, 'ordered')
                self.add(('lemma', i), 'rl', r, l, q, 'ordered')
        for k, (s, t, q) in enumerate(prover.qh):
            self.add(('qhyp', k), 'lr', s, t, set(q), 'ordered')
            self.add(('qhyp', k), 'rl', t, s, set(q), 'ordered')
        for k, (s, t) in enumerate(hyps):
            if s == t:
                continue
            mode = (forced or {}).get(k)
            if mode == 'lr' or (mode is None and self.order.gt(s, t)):
                self.add(('hyp', k), 'lr', s, t, set(), 'always')
            elif mode == 'rl' or (mode is None and self.order.gt(t, s)):
                self.add(('hyp', k), 'rl', t, s, set(), 'always')
        self.cache = {}
        self.depth = 0

    def add(self, lab, d, src, dst, q, kind):
        if src[0] == 'v' and src[1] in q:
            return
        if not {u for u in D.variables(dst) if u in q} <= set(D.variables(src)):
            return
        rs = self.by_head.setdefault(src[0], [])
        if lab[0] == 'hyp':
            rs.insert(0, (lab, d, src, dst, q, kind))
        else:
            rs.append((lab, d, src, dst, q, kind))

    def root(self, u):
        for lab, d, src, dst, q, kind in self.by_head.get(u[0], ()):
            b = {}
            if match(src, u, b, q):
                w = D.subst(dst, b) if q else dst
                if w == u:
                    continue
                if kind == 'ordered' and not self.order.gt(u, w):
                    continue
                return lab, d, w
        return None

    def nf(self, t):
        if t in self.cache:
            return self.cache[t]
        if t[0] == 'v':
            return t, []
        self.depth += 1
        try:
            if self.depth > 1500:
                raise Budget                      # a rewrite that keeps growing the term
            return self._nf(t)
        finally:
            self.depth -= 1

    def _nf(self, t):
        steps, kids = [], []
        for i, a in enumerate(t[1:]):
            na, sa = self.nf(a)
            steps += [(lab, d, (i+1,)+p) for lab, d, p in sa]
            kids.append(na)
        u = (t[0],)+tuple(kids)
        r = self.root(u)
        if r is not None:
            self.p.spend(1)
            lab, d, w = r
            steps.append((lab, d, ()))
            w, s2 = self.nf(w)
            steps = steps+s2
            u = w
        if len(steps) > 4_000:
            raise Budget                          # a term that keeps growing wider
        if len(self.cache) > 5_000:
            self.cache.clear()
        self.cache[t] = (u, steps)
        return u, steps


def clash(s, t):
    """Two sides that no values can make equal: different constructors at the top."""
    while s[0] == 'S' and t[0] == 'S':
        s, t = s[1], t[1]
    cons = ('Z', 'S', 'true', 'false')
    return s[0] in cons and t[0] in cons and s[0] != t[0]


ITES = ('ite', 'itep', 'iteb')


def conditions(t, out):
    if t[0] in ITES and t[1] not in (D.T, D.F):
        out.append(t[1])
    for a in args(t):
        conditions(a, out)
    return out


def stuck(t, th, out, pred):
    """Maximal subterms headed by a defined function (no equation applies) that satisfy pred."""
    if t[0] == 'v':
        return out
    if t[0] in th.eqs and t[0] not in ITES+('eqn', 'ind') and th.kinds.get(t[0]) == 'nat' and pred(t):
        if t not in out:
            out.append(t)
        return out
    for a in t[1:]:
        stuck(a, th, out, pred)
    return out


DEFAULT_STRATEGY = ('absurd', 'eqhyp', 'subst', 'cases', 'induct', 'invent', 'natcases', 'speculate')
MOVES = DEFAULT_STRATEGY


class Prover:
    def __init__(self, th, lemmas=None, max_work=2_000_000, speculate=True, step_limit=60_000, natural_cases=False):
        self.th = th
        self.natural_cases = natural_cases        # cases on a natural a hypothesis mentions, absurd hypotheses, eqn
        self.natcase_depth = 3
        self.in_step = 0                          # inside the step of an induction
        self.deadline = None                      # wall-clock limit (time.time()), if any
        self.calls = 0
        self.strategy = DEFAULT_STRATEGY          # the order of moves: data (bwire.strategy), not code
        self.qh = ()                              # quantified hypotheses (s, t, qvars) of strengthened induction
        self.strong = False                       # try an induction hypothesis over the other variables
        self.plain = False                        # after a failed step, try it as cases without the hypothesis
        self.order = Order(th)
        self.lemmas = list(lemmas or [])          # (lhs, rhs) statements, all variables universal
        self.certs = []                           # certificate of each lemma this prover proved, by index
        self.inactive = set()                     # lemmas the others cover: kept for proofs, not used to rewrite
        self.max_work = max_work
        self.work = 0
        self.speculate = speculate
        self.step_limit = step_limit
        self.fresh_n = 0
        self.rules_cache = {}

    def child(self, th, **kw):
        """A prover for an extended theory that starts with this one's lemmas and their certificates."""
        kw.setdefault('max_work', self.max_work)
        kw.setdefault('step_limit', self.step_limit)
        kw.setdefault('speculate', self.speculate)
        kw.setdefault('natural_cases', self.natural_cases)
        p = Prover(th, self.lemmas, **kw)
        p.strategy = self.strategy
        p.strong = self.strong
        p.plain = self.plain
        p.certs = list(self.certs)
        p.inactive = set(self.inactive)
        return p

    def library(self):
        """Every lemma with its certificate, in order, for the checker."""
        return [(lm, c) for lm, c in zip(self.lemmas, self.certs)]

    def spend(self, k):
        self.work += k
        self.local += k
        if self.work > self.max_work or self.local > self.step_limit:
            raise Budget
        if self.deadline is not None and self.work % 256 == 0 and time.time() > self.deadline:
            self.work = self.max_work+1           # out of time: stop everything, like running out of work
            raise Budget

    def fresh(self, base):
        self.fresh_n += 1
        return f'{base}{self.fresh_n}'

    def rules(self, hyps, forced=None):
        k = (len(self.lemmas), tuple(hyps), tuple(sorted((forced or {}).items())), self.qh)
        r = self.rules_cache.get(k)
        if r is None:
            if len(self.rules_cache) > 16:
                self.rules_cache = {kk: vv for kk, vv in self.rules_cache.items() if not kk[1]}
            if hyps or forced or self.qh:
                qh, self.qh = self.qh, ()
                try:
                    base = self.rules(())
                finally:
                    self.qh = qh
                r = Rules(self, list(hyps), forced, base=base)
            else:
                r = Rules(self, [])
            self.rules_cache[k] = r
        return r

    def normal(self, l, r):
        """Both sides with the definitions unfolded (not the lemmas: those would make a conjecture look trivial at
        plain variables when it is not true of larger terms)."""
        self.local = 0
        try:
            R = Rules(self, [], lemmas=False)
            return R.nf(l)[0], R.nf(r)[0]
        except Budget:
            return l, r

    def arith(self):
        return getattr(self.th, 'arith', ARITH)

    def joinable(self, l, r, robust=False, strict=False):
        """Both sides rewrite to one term. Robust: also with the variables replaced by terms of different sizes, in
        every order, since ordered rewriting can join two sides at plain variables and not at larger instances."""
        self.local = 0
        try:
            R = self.rules(())
            if R.nf(l)[0] != R.nf(r)[0]:
                return False
            if not robust:
                return True
            vs = list(dict.fromkeys(D.variables(l)+D.variables(r)))
            # terms of different sizes, and terms that sort above every symbol (an uninterpreted head), since
            # ordered rewriting treats a variable as the smallest term and a real goal may hold larger ones
            shapes = [D.v('u1'), ('add', D.v('u2'), D.v('u3')), ('mul', ('add', D.v('u4'), D.v('u5')), D.v('u6')),
                      D.S(D.v('u7'))]
            # each larger term in each place on its own, and one assignment of distinct terms to all places
            cases = [{v: sh} for v in vs for sh in shapes[1:]]
            cases.append(dict(zip(vs, shapes[1:]+shapes[:1])))
            if strict:
                # a term above every symbol (an uninterpreted head) in each place, and in all at once
                high = [('~h', D.v(f'w{i}')) for i in range(len(vs))]
                for i, v in enumerate(vs):
                    cases.append({v: high[i]})
                    cases.append({v: D.S(high[i])})
                cases.append(dict(zip(vs, high)))
            for b in cases:
                if R.nf(D.subst(l, b))[0] != R.nf(D.subst(r, b))[0]:
                    return False
            return True
        except Budget:
            return False

    # ------------------------------------------------------------ proving
    def prove(self, l, r, inductions=2, cases=4):
        """A certificate for the universal statement l = r, or None."""
        self.local = 0
        qh, self.qh = self.qh, ()
        try:
            return self.attempt(l, r, (), None, inductions, cases, spec=self.speculate)
        except Budget:
            return None
        finally:
            self.qh = qh

    def settle(self, hyps, forced=None):
        """Rewrite each hypothesis with the others; returns (hyps, wrap) where wrap adds the hypnorm nodes."""
        hyps = list(hyps)
        wraps = []
        for k in range(len(hyps)):
            others = [h if j != k else (D.T, D.T) for j, h in enumerate(hyps)]
            R = self.rules(others, forced)
            s, t = hyps[k]
            ns, ss = R.nf(s)
            nt, st = R.nf(t)
            if ss or st:
                wraps.append((k, ss, st))
                hyps[k] = (ns, nt)

        def wrap(c):
            for k, ss, st in reversed(wraps):
                c = ('hypnorm', k, ss, st, c)
            return c
        return tuple(hyps), wrap

    def attempt(self, l, r, hyps, forced, ind, cases, spec, eqk=frozenset(), nc=None):
        """Normalise, then try the strategy's moves in order. A move that commits (absurd, eqhyp, subst) ends the
        attempt whatever its result; the others fall through to the next move when they fail."""
        nc = self.natcase_depth if nc is None else nc
        self.calls += 1
        if self.deadline is not None and self.calls % 32 == 0 and time.time() > self.deadline:
            self.work = self.max_work+1           # out of time, even if no rewriting is happening
            raise Budget
        if self.work > self.max_work:
            raise Budget
        R = self.rules(hyps, forced)
        nl, sl = R.nf(l)
        nr, sr = R.nf(r)
        if nl == nr:
            return ('join', sl, sr)

        def rw(c):
            return c if c is None or not (sl or sr) else ('rw', sl, sr, c)
        st = dict(l=nl, r=nr, hyps=hyps, forced=forced, ind=ind, cases=cases, spec=spec, eqk=eqk, nc=nc)
        for move in self.strategy:
            done, c = getattr(self, 'move_'+move)(st)
            if done:
                return rw(c)
        return None

    # each move returns (committed, certificate or None)
    def move_absurd(self, st):
        if self.natural_cases:
            for k, h in enumerate(st['hyps']):
                if clash(*h):
                    return True, ('absurd', k)
        return False, None

    def move_eqhyp(self, st):
        if not self.natural_cases:
            return False, None
        l, r, hyps = st['l'], st['r'], st['hyps']
        for k, (s, t) in enumerate(hyps):
            if t == D.T and s[0] == 'eqn' and (s[1], s[2]) not in hyps and (s[2], s[1]) not in hyps \
                    and s[1] != s[2]:
                nh, wrap = self.settle(hyps+((s[1], s[2]),))
                c = self.attempt(l, r, nh, None, st['ind'], st['cases'], st['spec'], st['eqk'] | {len(hyps)},
                                 st['nc'])
                return True, c and ('eqhyp', k, wrap(c))
        return False, None

    def move_subst(self, st):
        """A hypothesis var = term from a split: substitute, generalising first what keeps var on both sides."""
        l, r, hyps, eqk = st['l'], st['r'], st['hyps'], st['eqk']
        ind, cases, spec, nc = st['ind'], st['cases'], st['spec'], st['nc']
        for k, (s, t) in enumerate(hyps):
            if k not in eqk:                        # only equations from a split, never an induction hypothesis
                continue
            for a, b in ((s, t), (t, s)):
                if a[0] != 'v' or a == b:
                    continue
                if not occurs(a, b):
                    goal = (D.subst(l, {a[1]: b}), D.subst(r, {a[1]: b}))
                    nh = tuple((D.subst(x, {a[1]: b}), D.subst(y, {a[1]: b})) for x, y in hyps)

                    def go():
                        nh2, wrap = self.settle(nh)
                        c = self.attempt(*goal, nh2, None, ind, cases, spec, eqk - {k}, nc)
                        return c and ('subst', k, wrap(c))
                    return True, self.with_qh(lambda x: D.subst(x, {a[1]: b}), go)
                us = stuck(b, self.th, [], lambda u: occurs(a, u))
                if us:
                    u = us[0]
                    g = self.fresh('g')
                    gv = D.v(g)
                    goal = (replace(l, u, gv), replace(r, u, gv))
                    nh = tuple((replace(x, u, gv), replace(y, u, gv)) for x, y in hyps)
                    c = self.with_qh(lambda x: replace(x, u, gv),
                                     lambda: self.attempt(*goal, nh, None, ind, cases, spec, eqk, nc))
                    return True, c and ('gen', u, g, c)
        return False, None

    def move_cases(self, st):
        l, r, hyps, eqk = st['l'], st['r'], st['hyps'], st['eqk']
        conds = conditions(l, [])+conditions(r, [])
        if not conds or st['cases'] <= 0:
            return False, None
        c0 = conds[0]
        out = []
        for val in (D.T, D.F):
            nh = hyps+((c0, val),)
            ek = eqk
            if val == D.T and c0[0] == 'eqn':
                ek = eqk | {len(nh)}
                nh = nh+((c0[1], c0[2]),)
            nh, wrap = self.settle(nh)
            c = self.attempt(l, r, nh, None, st['ind'], st['cases']-1, st['spec'], ek, st['nc'])
            if c is None:
                break
            out.append(wrap(c))
        if len(out) == 2:
            return True, ('cases', c0, out[0], out[1])
        return False, None

    def fixed(self, hyps):
        out = set()
        for s, t in hyps:
            out |= set(D.variables(s)) | set(D.variables(t))
        for s, t, q in self.qh:
            out |= (set(D.variables(s)) | set(D.variables(t))) - set(q)
        return out

    def with_qh(self, f, fn):
        """Run fn with the quantified hypotheses transformed by f (the same change made to goal and hypotheses)."""
        saved = self.qh
        self.qh = tuple((f(s), f(t), q) for s, t, q in saved)
        try:
            return fn()
        finally:
            self.qh = saved

    def move_induct(self, st):
        """Induction on a variable the hypotheses do not mention."""
        l, r, hyps = st['l'], st['r'], st['hyps']
        if st['ind'] <= 0:
            return False, None
        fixed = self.fixed(hyps)
        free = list(dict.fromkeys(u for u in D.variables(l)+D.variables(r) if u not in fixed))
        for u in free:
            c = self.induct(l, r, u, hyps, st['ind'], st['cases'], st['spec'])
            if c is not None:
                return True, c
        return False, None

    def move_invent(self, st):
        """A missing property, found from where the stuck goal stops being true (invent.py)."""
        c = self.stuck_hook(st['l'], st['r'], st['hyps'], st['ind'], st['cases'], st['eqk'])
        return (c is not None), c

    def move_natcases(self, st):
        """Cases on a natural that blocks a definition, when a split's hypotheses mention it."""
        if not (self.natural_cases and st['nc'] > 0):
            return False, None
        c = self.natcases(st['l'], st['r'], st['hyps'], self.fixed(st['hyps']), st['ind'], st['cases'], st['spec'],
                          st['eqk'], st['nc'])
        return (c is not None), c

    def move_speculate(self, st):
        """Generalise what is not arithmetic, prove it on its own, keep it as a lemma."""
        if not (st['spec'] and st['ind'] > 0):
            return False, None
        c = self.speculate_lemma(st['l'], st['r'], st['hyps'], st['forced'], st['ind'], st['cases'])
        return (c is not None), c

    def stuck_hook(self, l, r, hyps, ind, cases, eqk):
        return None

    def blockers(self, terms):
        """Variables and stuck subterms at an argument where some equation of the enclosing definition expects a
        constructor: Z or S(m) there would let the definition unfold."""
        out = []

        def go(t):
            if t[0] == 'v' or t[0] in D.CONSTRUCTORS:
                for a in args(t):
                    go(a)
                return
            for a in t[1:]:
                go(a)
            eqs = self.th.eqs.get(t[0], ())
            for i, a in enumerate(t[1:]):
                if any(lhs[i+1][0] in D.CONSTRUCTORS for lhs, _ in eqs) and a not in out:
                    if a[0] == 'v' or (a[0] in self.th.eqs and a[0] not in ITES+('eqn', 'ind')
                                       and self.th.kinds.get(a[0]) == 'nat'):
                        out.append(a)
        for t in terms:
            go(t)
        return out

    def natcases(self, l, r, hyps, fixed, ind, cases, spec, eqk, nc):
        # only what a split's own hypotheses mention (a condition, or an equation from eqn), never what only an
        # induction hypothesis mentions
        split = [h for k, h in enumerate(hyps) if h[1] in (D.T, D.F) or k in eqk]
        if not split:
            return None
        sv = set()
        for h in split:
            for x in h:
                sv |= set(D.variables(x))
        terms = [x for h in split for x in h]+[l, r]
        for b in self.blockers(terms):
            if b[0] == 'v' and b[1] not in fixed:
                continue                          # induction covers it
            if not set(D.variables(b)) & sv:
                continue
            wrap_gen = None
            if b[0] != 'v':
                if not any(occurs(b, x) for h in hyps for x in h):
                    continue
                g = self.fresh('g')
                gv = D.v(g)
                l2, r2 = replace(l, b, gv), replace(r, b, gv)
                hy = tuple((replace(x, b, gv), replace(y, b, gv)) for x, y in hyps)
                wrap_gen = (b, g)
                var = gv
            else:
                l2, r2, hy, var = l, r, hyps, b
            m = self.fresh('m')
            out = []
            for val in (D.Z, D.S(D.v(m))):
                bb = {var[1]: val}
                nh = tuple((D.subst(x, bb), D.subst(y, bb)) for x, y in hy)

                def go(nh=nh, bb=bb):
                    nh2, wrap = self.settle(nh)
                    c = self.attempt(D.subst(l2, bb), D.subst(r2, bb), nh2, None, ind, cases, spec, eqk, nc-1)
                    return c and wrap(c)
                f = (lambda x, bb=bb: D.subst(replace(x, b, var), bb)) if wrap_gen else (lambda x, bb=bb: D.subst(x, bb))
                try:
                    c = self.with_qh(f, go)
                except Budget:
                    if self.work > self.max_work:
                        raise
                    c = None
                if c is None:
                    break
                out.append(c)
            if len(out) == 2:
                c = ('natcases', var[1], m, out[0], out[1])
                return ('gen', wrap_gen[0], wrap_gen[1], c) if wrap_gen else c
        return None

    def induct(self, l, r, u, hyps, ind, cases, spec):
        m = self.fresh('m')
        mv = D.v(m)
        base = (D.subst(l, {u: D.Z}), D.subst(r, {u: D.Z}))
        ih = (D.subst(l, {u: mv}), D.subst(r, {u: mv}))
        step = (D.subst(l, {u: D.S(mv)}), D.subst(r, {u: D.S(mv)}))
        saved = self.local
        try:
            cb = self.attempt(*base, hyps, None, ind-1, cases, spec)
        except Budget:
            if self.work > self.max_work:
                raise
            cb = None
        if cb is None:
            return None
        k = len(hyps)
        for mode in (None, 'lr', 'rl'):
            self.local = saved
            self.in_step += 1
            try:
                cs = self.attempt(*step, hyps+(ih,), {k: mode} if mode else None, ind-1, cases, spec)
            except Budget:
                if self.work > self.max_work:
                    raise
                cs = None
            finally:
                self.in_step -= 1
            if cs is not None:
                return ('induct', u, m, cb, cs)
        # strengthened: the hypothesis holds for every value of the goal's other free variables
        fixed = self.fixed(hyps)
        others = [w for w in dict.fromkeys(D.variables(l)+D.variables(r)) if w != u and w not in fixed]
        if not (self.strong and others):
            return self.plain_cases(step, u, m, cb, hyps, ind, cases, spec, saved)
        qmap = {w: self.fresh(w+'_q') for w in others}
        b = {u: mv, **{w: D.v(q) for w, q in qmap.items()}}
        qih = (D.subst(l, b), D.subst(r, b), tuple(qmap.values()))
        self.local = saved
        self.in_step += 1
        saved_qh = self.qh
        self.qh = saved_qh+(qih,)
        try:
            cs = self.attempt(*step, hyps, None, ind-1, cases, spec)
        except Budget:
            if self.work > self.max_work:
                raise
            cs = None
        finally:
            self.qh = saved_qh
            self.in_step -= 1
        if cs is not None:
            return ('sinduct', u, m, qmap, cb, cs)
        return self.plain_cases(step, u, m, cb, hyps, ind, cases, spec, saved)

    def plain_cases(self, step, u, m, cb, hyps, ind, cases, spec, saved):
        """The step without its hypothesis: cases Z and S(m), with m free for a nested induction. Used only after
        every way of using the hypothesis failed."""
        if not self.plain or ind <= 1:
            return None
        self.local = saved
        try:
            cs = self.attempt(*step, hyps, None, ind-1, cases, spec)
        except Budget:
            if self.work > self.max_work:
                raise
            cs = None
        return ('natcases', u, m, cb, cs) if cs is not None else None

    def speculate_lemma(self, l, r, hyps, forced, ind, cases):
        names = {}

        def gen(t):
            if t[0] == 'v':
                return t
            if t[0] not in self.arith():
                if t not in names:
                    names[t] = D.v(f'x{len(names)}')
                return names[t]
            return (t[0],)+tuple(gen(a) for a in t[1:])
        gl, gr = gen(l), gen(r)
        ren = {u: D.v(f'y{i}') for i, u in enumerate(dict.fromkeys(D.variables(gl)+D.variables(gr)))}
        gl, gr = D.subst(gl, {k: w for k, w in ren.items()}), D.subst(gr, {k: w for k, w in ren.items()})
        if not D.variables(gl)+D.variables(gr) or not self.plausible(gl, gr):
            return None
        saved = self.local
        self.local = 0
        qh, self.qh = self.qh, ()
        try:
            c = self.attempt(gl, gr, (), None, min(ind, 2), cases, spec=False)
        except Budget:
            if self.work > self.max_work:
                raise
            c = None
        finally:
            self.qh = qh
        self.local = saved
        if c is None:
            return None
        self.add_lemma(gl, gr, c)
        R = self.rules(hyps, forced)
        nl, sl = R.nf(l)
        nr, sr = R.nf(r)
        return ('join', sl, sr) if nl == nr else None

    def plausible(self, l, r, trials=12):
        """Test a speculated lemma at small values before trying to prove it."""
        rng = random.Random(7)
        vs = list(dict.fromkeys(D.variables(l)+D.variables(r)))
        ev = self.th.evaluator()
        for _ in range(trials):
            env = {u: rng.randint(0, 5) for u in vs}
            try:
                if ev(l, env) != ev(r, env):
                    return False
            except D.Big:
                pass
        return True

    def prune(self):
        """Retire each lemma (newest first) that the active others already prove by rewriting alone."""
        out = []
        for i in reversed(range(len(self.lemmas))):
            if i in self.inactive:
                continue
            self.inactive.add(i)
            self.rules_cache.clear()
            if self.joinable(*self.lemmas[i], robust=True, strict=True):
                out.append(i)
            else:
                self.inactive.discard(i)
        self.rules_cache.clear()
        return out

    def add_lemma(self, l, r, cert):
        self.lemmas.append((l, r))
        self.certs.append(cert)
        self.rules_cache.clear()
        return len(self.lemmas)-1


# ---------------------------------------------------------------- theory exploration
NAT, BOOL = 'nat', 'bool'
SIGNATURE = {'add': ((NAT, NAT), NAT), 'mul': ((NAT, NAT), NAT), 'pow': ((NAT, NAT), NAT),
             'eqn': ((NAT, NAT), BOOL)}


def canonical(pair):
    """A statement with its variables renamed in order of appearance."""
    names = {}

    def go(t):
        if t[0] == 'v':
            names.setdefault(t[1], f'_{len(names)}')
            return ('v', names[t[1]])
        return (t[0],)+tuple(go(a) for a in t[1:])
    return (go(pair[0]), go(pair[1]))


def fingerprint(th, t, envs):
    ev = th.evaluator()
    out = []
    for e in envs:
        try:
            out.append(ev(t, e))
        except D.Big:
            return None
    return tuple(out)


def terms_by_size(sig, leaves, max_size, keep, after=None):
    """Bottom-up enumeration of well-kinded terms; keep(term, kind) says whether a term is a new representative
    (only representatives are used to build larger terms)."""
    reps = {}                                     # (kind, size) -> [terms]

    def put(t, k, s):
        if keep(t, k):
            reps.setdefault((k, s), []).append(t)
    for t, k in leaves:
        put(t, k, 1)
    for s in range(2, max_size+1):
        for t in reps.get((NAT, s-1), []):
            put(D.S(t), NAT, s)
        for f, (aks, rk) in sig.items():
            if len(aks) != 2:
                continue
            for s1 in range(1, s-1):
                s2 = s-1-s1
                for a in reps.get((aks[0], s1), []):
                    for b in reps.get((aks[1], s2), []):
                        put((f, a, b), rk, s)
        if after:
            after(s)
    return reps


def explore(prover, sig=None, max_size=7, bool_size=5, nvars=3, nsamples=24, seed=1, log=None):
    """Conjecture equalities between small terms that agree at sample values, and prove them; proved ones become
    lemmas. Returns a record of conjectures (proved, rejected as already known, or unproved)."""
    sig = sig or {k: SIGNATURE[k] for k in ('add', 'mul', 'eqn')}
    rng = random.Random(seed)
    names = ['x', 'y', 'z'][:nvars]
    envs = [{u: rng.randint(0, 5) for u in names} for _ in range(nsamples)]
    envs[:2] = [{u: 0 for u in names}, {u: 1 for u in names}]
    th = prover.th
    leaves = [(D.Z, NAT)]+[(D.v(u), NAT) for u in names]+[(D.T, BOOL), (D.F, BOOL)]
    seen = {}
    record = dict(proved=[], known=0, refuted=0, unproved=[])
    more = [{u: rng.randint(0, 9) for u in names} for _ in range(300)]

    def plausible(a, b):
        return fingerprint(th, a, more) == fingerprint(th, b, more)
    pending = []

    def keep(t, k):
        if k == BOOL and size(t) > bool_size:
            return False
        fp = fingerprint(th, t, envs)
        if fp is None:
            return False
        key = (k, fp)
        if key in seen:
            rep = seen[key]
            if prover.joinable(rep, t):              # cheap now; checked robustly at the end
                record['known'] += 1
                known.append((rep, t))
            elif plausible(rep, t):
                pending.append((rep, t))
            else:
                record['refuted'] += 1
            return False
        seen[key] = t
        return True

    tried = {}
    known = []                                    # judged already known when they came up

    def retry(_size=None):
        progress = True
        while progress and pending:
            progress = False
            pending.sort(key=lambda pr: size(pr[0])+size(pr[1]))
            for pair in list(pending):
                if progress:
                    break                          # start again from the smallest
                rep, t = pair
                if tried.get(pair) == len(prover.lemmas):
                    continue                      # nothing new to try it with
                if prover.joinable(rep, t, robust=True):
                    pending.remove(pair)
                    record['known'] += 1
                    known.append(pair)
                    continue
                tried[pair] = len(prover.lemmas)
                # state it in what the definitions unfold to: a lemma about a wrapper (add = join) never fires
                st = prover.normal(t, rep)
                if st[0] == st[1]:
                    pending.remove(pair)          # the same once the definitions are unfolded
                    record['known'] += 1
                    continue
                c = prover.prove(*st)
                if c is not None:
                    pending.remove(pair)
                    i = prover.add_lemma(*st, c)
                    record['proved'].append(i)
                    if log:
                        log(f'  lemma {i}: {D.show(t)} = {D.show(rep)}')
                    progress = True
    spec, prover.speculate = prover.speculate, False
    try:
        terms_by_size(sig, leaves, max_size, keep, after=retry)
        # a later lemma can change how terms rewrite, so something judged known earlier may no longer join:
        # check again, and prove what no longer follows
        seen_shapes = set()
        unique = []
        for pr in known:                          # statements that differ only in variable names: check once
            k = canonical(pr)
            if k not in seen_shapes:
                seen_shapes.add(k)
                unique.append(pr)
        known[:] = unique
        for _ in range(3):
            again = [pr for pr in known if not prover.joinable(*pr, robust=True)]
            if not again:
                break
            known[:] = [pr for pr in known if pr not in again]
            record['rechecked'] = record.get('rechecked', 0)+len(again)
            pending.extend(again)
            retry()
    finally:
        prover.speculate = spec
    record['retired'] = prover.prune()
    record['unproved'] = [(D.show(a), D.show(b)) for a, b in pending]
    return record


# ---------------------------------------------------------------- closed forms
def closed_forms(th, target, params, sig_names=('add', 'mul', 'pow', 'quot', 'mod'), max_size=9, factors=(1, 2, 3, 4, 6),
                 offsets=(0, 1), envs=None, limit=8):
    """Terms over the parameters, built only from library definitions, that agree with c * target + d at every
    sample: statements (c * target + d, term) to be proved, smallest first."""
    if envs is None:
        rng = random.Random(3)
        envs = [{p: (i if j == 0 else rng.randint(0, 4)) for j, p in enumerate(params)} for i in range(0, 11)]
        envs += [{p: rng.randint(0, 9) for p in params} for _ in range(14)]
    tv = fingerprint(th, target, envs)
    sig = {k: ((NAT, NAT), NAT) for k in sig_names}
    wanted = {}
    for c in factors:
        for d in offsets:
            wanted.setdefault(tuple(c*x+d for x in tv), (c, d))
    leaves = [(D.Z, NAT)]+[(D.v(p), NAT) for p in params]
    found = []
    seen = set()

    def keep(t, k):
        fp = fingerprint(th, t, envs)
        if fp is None or fp in seen:
            return False
        seen.add(fp)
        if fp in wanted and len(found) < limit:
            found.append((wanted[fp], t))
        return True
    terms_by_size(sig, leaves, max_size, keep)
    out = []
    for (c, d), t in found:
        lhs = target if c == 1 else ('mul', D.num(c), target)
        if d:
            lhs = ('add', lhs, D.num(d))
        out.append((c, d, lhs, t))
    out.sort(key=lambda x: (x[0] != 1 or x[1] != 0, size(x[3])))
    return out
