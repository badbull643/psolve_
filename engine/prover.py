"""A goal-directed prover that writes steps/v1 proofs, for claims the cover search cannot state.

The cover search (claims.search) needs a chain of one quantifier. This prover takes any claim in the step language and
works on goals: a list of hypotheses and a formula to show. For each goal it tries tactics:

  connectives   and: both parts; or: either part; implies: assume the left; not: refute (refute below)
  for-all       generalize: the variable becomes free, with its range as hypotheses
  there-exists  a witness term, guessed from small cases and corrected by counterexamples (witness below); when no
                single polynomial fits, split a free variable by its residue and find a witness in each case
  atoms         arithmetic from the hypotheses: evident nonnegativity, squares, a hypothesis subtracted, the termwise
                bound with the hypotheses' upper bounds, AM-GM from an allocator, a congruence, an identity, and for
                p % k the quotient and remainder; failing those, a cover found by claims.search, used as a lemma
  closed        evaluation

A guessed witness is a conjecture. It is checked at fresh points before any step is written; a point where it fails is
a counterexample that refits it. A wrong witness therefore costs a refit, not a rejected proof.

Proofs are built with stepwrite.Builder and checked by the boundary, which this module never imports.
"""
from fractions import Fraction
from itertools import product
import random

import steplang as S
import stepwrite as W


class Fail(Exception):
    pass


def ge(p):
    return S.atom('ge', p)


ge_ = ge


def T(p):
    return S.show_poly(p)


# ---------------------------------------------------------------- facts the hypotheses give about variables

def facts(given):
    """signs: variables known >= 0; low/high: constant bounds per variable, from atoms with one variable."""
    signs, low, high = set(), {}, {}
    for f in given:
        if f[0] != 'ge':
            continue
        p = S.thaw(f[1])
        vs = S.variables(p)
        if len(vs) != 1:
            continue
        x = next(iter(vs))
        lin = p.get(((x, 1),))
        if lin is None or set(p) - {(), ((x, 1),)}:
            continue
        c = p.get((), Fraction(0))
        if lin > 0:                               # lin*x + c >= 0: x >= -c/lin
            b = -c/lin
            low[x] = max(low.get(x, b), b)
            if b >= 0:
                signs.add(x)
        else:                                     # x <= c/|lin|
            b = c/(-lin)
            high[x] = min(high.get(x, b), b)
    return signs, low, high


def index_of(given, f):
    for i, g in enumerate(given):
        if g == f:
            return f'h{i}'
    return None


# ---------------------------------------------------------------- closing an atom from the hypotheses

class Prover:
    def __init__(self, b=None, allocator=None, rng=None, cover=True, depth=6, work=10**6):
        self.b = b or W.Builder()
        self.allocator = allocator
        self.rng = rng or random.Random(0)
        self.cover = cover
        self.max_depth = depth
        self.work = work
        self.log = []                             # (event, detail): witnesses tried, refuted, splits

    def spend(self, n):
        self.work -= n
        if self.work < 0:
            raise Fail('prover budget spent')

    # -- atoms

    def sign_lemmas(self, given):
        """x >= 0 for variables with a constant lower bound >= 0 that is not already stated."""
        signs, low, high = facts(given)
        out = []
        for x, lo in low.items():
            if lo >= 0 and ge(S.var(x)) not in given:
                src = next(g for g in given if g[0] == 'ge' and S.variables(S.thaw(g[1])) == {x}
                           and S.thaw(g[1]).get(((x, 1),), 0) > 0 and -S.thaw(g[1]).get((), 0)/S.thaw(g[1])[((x, 1),)] >= 0)
                q = S.thaw(src[1])
                lin = q[((x, 1),)]
                out.append((ge(S.var(x)), [[index_of(given, src), str(1/lin)]]))
        return out

    def close_ge(self, given, p):
        """A step proving p >= 0 from the hypotheses, or None."""
        b = self.b
        self.spend(1+len(p))
        signs, low, high = facts(given)
        phi = ge(p)
        if phi in given:
            return b.emit(given, phi, 'hyp')
        hyps = [(i, g) for i, g in enumerate(given) if g[0] == 'ge']
        for extra in [None]+hyps:
            q = dict(p) if extra is None else S.add(p, S.thaw(extra[1][1]), -1)
            use_extra = [] if extra is None else [[f'h{extra[0]}', '1']]
            if S.evidently(q, signs) is None:
                return b.emit(given, phi, 'combine', use={'ge': use_extra} if use_extra else {})
            sq = W.gram_squares(q, sorted(S.variables(q)))
            if sq is not None:
                return b.emit(given, phi, 'combine', use={'squares': sq, **({'ge': use_extra} if use_extra else {})})
            tw = self.termwise(q, given, signs, high)
            if tw is not None:
                return b.emit(given, phi, 'combine', use={'ge': tw+use_extra})
        if getattr(self, 'lemmas', None) is not None and self.lemmas.entries:
            got = self.by_lemma(given, p, signs)
            if got is not None:
                return got
        if self.allocator is not None:
            got = self.amgm(given, p, signs)
            if got is not None:
                return got
        return None

    def by_lemma(self, given, p, signs, beam=8):
        """p >= 0 as a sum of positive multiples of instances of learned lemmas (engine/lemmas.py), plus what is left
        evidently nonnegative or a sum of squares. Instances are taken greedily, each one removing a term that stops
        the rest from being evidently nonnegative, at most one more than there are such terms (and 8), keeping the
        `beam` most promising partial sums."""
        import lemmas as L
        names = sorted(S.variables(p))
        if not names:
            return None

        def rest_ok(r):
            if S.evidently(r, signs) is None:
                return {}
            sq = W.gram_squares(r, sorted(S.variables(r))) if S.variables(r) else None
            return {'squares': sq} if sq is not None else None

        def wrong(r):
            """The terms that stop r from being evidently nonnegative."""
            return {m: c for m, c in r.items() if c < 0 or any(k % 2 and x not in signs for x, k in m)}

        def bad(r):
            w = wrong(r)
            return len(w), sum(abs(c) for c in w.values())
        pool = []
        for li, lem in enumerate(self.lemmas.entries):
            for values, q in L.instances(lem, names, self.b.meter):
                self.spend(1)
                pool.append((li, values, q))
        # Instances only add their constants: with none below zero, a sum whose constant is negative is a dead end.
        can_raise = any(q.get((), 0) < 0 for _, _, q in pool)
        frontier = [(p, [])]
        for _ in range(min(8, len(wrong(p))+1)):
            nxt = []
            for r, uses in frontier:
                w = wrong(r)
                for li, values, q in pool:
                    lams = [w[m]/c for m, c in q.items() if m in w and w[m]/c > 0]
                    if not lams:
                        continue
                    for lam in ([Fraction(1)]+sorted(set(lams)))[:4]:
                        self.spend(1+len(r))
                        r2 = S.add(r, q, -lam)
                        step = uses+[(li, values, q, lam)]
                        extra = rest_ok(r2)
                        if extra is not None:
                            return self.emit_lemmas(given, p, step, extra)
                        if bad(r2) < bad(r) and (can_raise or r2.get((), 0) >= 0):
                            nxt.append((r2, step))
            nxt.sort(key=lambda t: bad(t[0]))
            frontier = nxt[:beam]
            if not frontier:
                break
        return None

    def emit_lemmas(self, given, p, uses, extra):
        """Copy each lemma's proof in once, instantiate it, and combine."""
        b = self.b
        cache = self.__dict__.setdefault('lemma_ids', {})
        present = {st['id'] for st in b.out}
        refs, ge = [], []
        for li, values, q, lam in uses:
            lem = self.lemmas.entries[li]
            if cache.get(li) not in present:
                cache[li] = self.splice(lem.steps)
                present = {st['id'] for st in b.out}
            cur, f = cache[li], lem.formula
            for x in lem.names:
                f = S.subst(f[4], x, values.get(x, S.var(x)), b.meter)
                cur = b.emit([], f, 'instance', [cur], {'term': S.show_poly(values.get(x, S.var(x)))})
            refs.append(cur)
            ge.append([cur, str(lam)])
            lem.uses += 1
            self.log.append(('lemma', S.show_poly(lem.q)))
        return b.emit(given, ge_(p), 'combine', refs, {'ge': ge, **extra})

    def termwise(self, q, given, signs, high):
        """Bound each negative term by the hypotheses x <= N (with x >= 0), as stepwrite.termwise does in a cell."""
        names = sorted(S.variables(q))
        if any(x not in signs for x in names):
            return None
        tops = {}
        for x in names:
            if x in high and high[x].denominator == 1:
                N = int(high[x])
                f = ge(S.add(S.const(N), S.var(x), -1))
                ref = index_of(given, f)
                if ref is not None:
                    tops[x] = (N, ref)
        cell = W.Cell(names, [tops[x][0]+1 if x in tops else None for x in names], [])
        mult = W.termwise(q, cell)
        if mult is None:
            return None
        return [[tops[x[2:]][1], m] for x, m in mult]

    def amgm(self, given, p, signs):
        b = self.b
        names = sorted(S.variables(p))
        G = list(given)
        mark = len(b.out)
        sid = W.direct_amgm(p, names, signs, self.allocator, b, G, ge(p))
        if sid is None:
            del b.out[mark:]
        return sid

    def close_atom(self, given, f):
        b = self.b
        k = f[0]
        if k == 'ge':
            sid = self.close_ge(given, S.thaw(f[1]))
            if sid is not None:
                return sid
        elif k == 'eq':
            p = S.thaw(f[1])
            if not p:
                return b.emit(given, f, 'combine')
            for i, g in enumerate(given):
                if g[0] == 'eq':
                    h = S.thaw(g[1])
                    if not h:
                        continue
                    lead = max(h)
                    if lead in p:
                        lam = p[lead]/h[lead]
                        if not S.add(p, {m: lam*c for m, c in h.items()}, -1):
                            return b.emit(given, f, 'combine', use={'eq': [[f'h{i}', str(lam)]]})
        elif k == 'ne':
            p = S.thaw(f[1])
            from math import gcd
            rest = [int(c) for m, c in p.items() if m]
            g = gcd(*rest) if rest else 0
            if g >= 2 and int(p.get((), 0)) % g:
                return b.emit(given, f, 'congruence', use={'k': g})
            for q in (S.add(p, S.const(1), -1), S.add({m: -c for m, c in p.items()}, S.const(1), -1)):
                sid = self.close_ge(given, q)
                if sid is not None:
                    return b.emit(given, f, 'apart', [sid])
        if self.cover:
            return self.by_cover(given, f)
        return None

    def by_cover(self, given, f):
        """The atom over the variables' ranges in the hypotheses, proved by a cover (claims.search) and instantiated."""
        names = sorted(S.free(f))
        if not names or len(names) > 4:
            return None
        signs, low, high = facts(given)
        levels = []
        for x in names:
            lo = low.get(x)
            hi = high.get(x)
            if (lo is not None and lo.denominator != 1) or (hi is not None and hi.denominator != 1):
                return None
            levels.append((x, None if lo is None else S.frozen(S.const(int(lo))),
                           None if hi is None else S.frozen(S.const(int(hi)))))
        U = f
        for x, lo, hi in reversed(levels):
            U = ('forall', x, lo, hi, U)
        term = to_term(U)
        if term is None:
            return None
        import claims
        import claim_deep
        from inquiry.spaces import statement
        from psolve.base_objects import Arena
        from psolve.universal_discovery import Meter, Exhausted
        cap = min(200_000, max(0, self.work))
        m = Meter(cap)
        mission = dict(schema='psolver-v185', kind='evaluate', parameters={}, term=term)
        try:
            value, tree = claims.search(statement(Arena(m), mission), m, {}, claims.default,
                                        deep=claim_deep.settings(None))
        except Exception:
            self.spend(m.paid)
            return None
        self.spend(m.paid)
        if value is not True:
            return None
        sub = W.Builder()
        sub.fresh_count = self.b.fresh_count+1000
        try:
            proof, why = W.write(term, {}, tree, value)
        except Exception:
            return None
        if proof is None or S.translate(term) != U:
            return None
        # Splice the lemma's steps in under new ids, then instantiate it at the variables.
        lemma = self.splice(proof['steps'])
        cur, g = lemma, U
        for x, lo, hi in levels:
            nxt = g[4]
            ids = []
            for bd in S.bounds(x, lo, hi):
                if bd not in given:
                    return None
            cur = self.b.emit(given, nxt, 'instance', [cur], {'term': x})
            g = nxt
        return cur

    def splice(self, steps):
        """Copy a proof's steps into this builder with new ids; return the id of its last step."""
        ren = {}
        for st in steps:
            new = f's{len(self.b.out)+1}'
            ren[st['id']] = new
            row = dict(st, id=new)
            if 'from' in st:
                row['from'] = [ren[r] for r in st['from']]
            if 'use' in st:
                row['use'] = rename_refs(st['use'], ren)
            self.b.out.append(row)
        return ren[steps[-1]['id']]

    # -- goals

    def prove(self, given, phi, depth=0):
        """A step id proving given |- phi, or raise Fail."""
        if depth > self.max_depth:
            raise Fail('too deep')
        self.spend(1)
        b = self.b
        k = phi[0]
        if not S.free(phi) and W.computable(phi):
            try:
                if W.truth(phi, {}):
                    return b.emit(given, phi, 'compute')
            except W.Unsupported:
                pass
            raise Fail('a closed statement is false')
        sub = substitution(given, phi)
        if sub is not None:
            # A hypothesis x = t: prove the statement with t in place of x (as a residue case does).
            x, t = sub
            moved = [g for g in b.subst_all(given, x, t) if g != ('eq', ())]
            inner = self.prove(moved, S.subst(phi, x, t, b.meter), depth+1)
            return b.emit(given, phi, 'substitute', [inner], {'var': x, 'term': T(t)})
        if k in S.ATOMS:
            sid = self.close_atom(given, phi)
            if sid is None:
                sid = self.with_signs(given, phi, depth)
            if sid is None:
                raise Fail(f'no argument for {S.text(phi)}')
            return sid
        if k == 'true':
            return b.emit(given, phi, 'compute')
        if k == 'and':
            x, y = self.prove(given, phi[1], depth+1), self.prove(given, phi[2], depth+1)
            return b.emit(given, phi, 'and', [x, y])
        if k == 'or':
            for side, rule in ((phi[1], 'or_left'), (phi[2], 'or_right')):
                mark = len(b.out)
                try:
                    return b.emit(given, phi, rule, [self.prove(given, side, depth+1)])
                except Fail:
                    del b.out[mark:]
            raise Fail('neither side of a disjunction')
        if k == 'implies':
            inner = self.prove(given+[phi[1]], phi[2], depth+1)
            return b.emit(given, phi, 'intro', [inner])
        if k == 'not':
            return self.refute(given, phi[1], depth+1)
        if k == 'forall':
            d = W.division(phi)
            if d is not None:
                return self.division(given, phi, d, depth)
            x, lo, hi, body = phi[1:]
            if any(x in S.free(g) for g in given):
                raise Fail(f'{x} is not fresh')
            inner = self.prove(given+S.bounds(x, lo, hi), body, depth+1)
            return b.emit(given, phi, 'generalize', [inner])
        if k == 'exists':
            return self.exists(given, phi, depth)
        raise Fail(f'no tactic for {k}')

    def with_signs(self, given, phi, depth):
        """Add x >= 0 lemmas for variables bounded below by a constant >= 0, then try the atom again."""
        lemmas = self.sign_lemmas(given)
        if not lemmas:
            return None
        G = given+[f for f, _ in lemmas]
        mark = len(self.b.out)
        sid = self.close_atom(G, phi)
        if sid is None:
            del self.b.out[mark:]
            return None
        for j in range(len(lemmas)-1, -1, -1):
            fact, use = lemmas[j]
            ctx = given+[f for f, _ in lemmas[:j]]
            lid = self.b.emit(ctx, fact, 'combine', use={'ge': use})
            sid = self.b.emit(ctx, phi, 'lemma', [lid, sid])
        return sid

    # -- division

    def division(self, given, phi, d, depth):
        """forall q, forall r in 0..k-1: p = k*q + r implies body, when every varying coefficient of p is divisible by k."""
        q, r, p, kk, e, body = d
        rest = {m: c for m, c in p.items() if m}
        if any(c.numerator % kk for c in rest.values()):
            raise Fail('a varying coefficient is not divisible by k')
        R = S.const(int(p.get((), 0)) % kk)
        Q = {m: c/kk for m, c in S.add(p, R, -1).items()}
        b = self.b
        bounds_r = S.bounds(r, S.frozen(S.const(0)), S.frozen(S.const(kk-1)))
        G = given+bounds_r+[e]
        stored = S.thaw(e[1])
        raw = S.add(S.add(p, {((q, 1),): Fraction(kk)}, -1), S.var(r), -1)
        sE = 1 if stored == raw else -1
        hE = f'h{len(G)-1}'
        hr, htop = index_of(G, bounds_r[0]), index_of(G, bounds_r[1])
        lowR = b.emit(G, ge(R), 'compute')
        highR = b.emit(G, ge(S.add(S.const(kk-1), R, -1)), 'compute')
        kq_Q = S.add({((q, 1),): Fraction(kk)}, {m: kk*c for m, c in Q.items()}, -1)
        a = b.emit(G, ge(S.add(kq_Q, S.const(kk-1))), 'combine', [lowR],
                   {'ge': [[htop, '1'], [lowR, '1']], 'eq': [[hE, str(-sE)]]})
        q_ge = b.emit(G, ge(S.add(S.var(q), Q, -1)), 'divide', [a], {'k': kk})
        c = b.emit(G, ge(S.add({m: -v for m, v in kq_Q.items()}, S.const(kk-1))), 'combine', [highR],
                   {'ge': [[hr, '1'], [highR, '1']], 'eq': [[hE, str(sE)]]})
        Q_ge = b.emit(G, ge(S.add(Q, S.var(q), -1)), 'divide', [c], {'k': kk})
        qQ = S.add(S.var(q), Q, -1)
        eq_q = S.atom('eq', qQ)
        e_q = b.emit(G, eq_q, 'equal', [q_ge, Q_ge])
        s_e = 1 if S.thaw(eq_q[1]) == qQ else -1
        eq_r = S.atom('eq', S.add(S.var(r), R, -1))
        e_r = b.emit(G, eq_r, 'combine', [e_q], {'eq': [[e_q, str(-kk*s_e)], [hE, str(-sE)]]})
        inner = S.subst(S.subst(body, r, R, b.meter), q, Q, b.meter)
        Wp = self.prove(given, inner, depth+1)
        G2 = G+[eq_r, eq_q]
        after_r = S.subst(body, r, R, b.meter)
        Z = b.emit([S.subst(x, r, R, b.meter) for x in G2], after_r, 'substitute', [Wp], {'var': q, 'term': T(Q)}) \
            if q in S.free(after_r) else Wp
        Y = b.emit(G2, body, 'substitute', [Z], {'var': r, 'term': T(R)})
        X = b.emit(G+[eq_r], body, 'lemma', [e_q, Y])
        g1 = b.emit(G, body, 'lemma', [e_r, X])
        intro = b.emit(given+bounds_r, phi[4][4], 'intro', [g1])
        gen_r = b.emit(given, phi[4], 'generalize', [intro])
        return b.emit(given, phi, 'generalize', [gen_r])

    # -- there-exists

    def samples(self, given, names, count=24, spread=6):
        """Points satisfying the atomic hypotheses, for the free variables."""
        signs, low, high = facts(given)
        atoms = [g for g in given if g[0] in S.ATOMS and S.free(g) <= set(names)]
        out, tries = [], 0
        while len(out) < count and tries < 40*count:
            tries += 1
            env = {}
            for x in names:
                lo = int(low.get(x, -spread)) if x in low else -spread
                hi = int(high.get(x, lo+2*spread)) if x in high else lo+2*spread
                if hi < lo:
                    return out
                env[x] = Fraction(self.rng.randint(lo, hi))
            if all(W.truth(g, env) for g in atoms) and env not in out:
                out.append(env)
        return out

    GRID = (-30, -10, -4, -2, -1, 0, 1, 2, 3, 5, 11, 30)

    def grid(self, given, names, limit=1728):
        """Points on a fixed grid, with large values, that satisfy the atomic hypotheses."""
        atoms = [g for g in given if g[0] in S.ATOMS and S.free(g) <= set(names)]
        out = []
        for point in product(self.GRID, repeat=len(names)):
            env = {x: Fraction(v) for x, v in zip(names, point)}
            if all(W.truth(g, env) for g in atoms):
                out.append(env)
            if len(out) >= limit:
                break
        return out

    def valid(self, phi_body, x, env, lo, hi, reach=60):
        """Values of x that make the body true at env, nearest to zero first, within reach."""
        a = -reach if lo is None else int(S.evaluate(S.thaw(lo), env))
        c = reach if hi is None else int(S.evaluate(S.thaw(hi), env))
        a, c = max(a, -reach), min(c, reach)
        vals = []
        for v in sorted(range(a, c+1), key=lambda t: (abs(t), t)):
            try:
                if approx_truth(phi_body, {**env, x: Fraction(v)}):
                    vals.append(v)
            except W.Unsupported:
                return []
            if len(vals) >= 6:
                break
        return vals

    def fit(self, names, data, degree):
        """Integer polynomials of the given degree through (env, value) pairs, trying each choice of witness."""
        monos = [()]
        for dg in range(1, degree+1):
            for combo in product(names, repeat=dg):
                m = tuple(sorted({v: combo.count(v) for v in combo}.items()))
                if m not in monos:
                    monos.append(m)
        if len(data) < len(monos):
            return None
        for pick in ('first', 'last'):
            rows, rhs = [], []
            for env, vals in data:
                rows.append([monomial_value(m, env) for m in monos])
                rhs.append(Fraction(vals[0] if pick == 'first' else vals[-1]))
            sol = solve_exact(rows, rhs)
            if sol is not None and all(c.denominator == 1 for c in sol):
                return {m: c for m, c in zip(monos, sol) if c}
        return None

    def solved(self, body, x):
        """Witnesses read off an equation in the body that is linear in x: c*x + rest = 0 gives x = -rest/c.
        Returns (polynomial, None) when it has integer coefficients, else (None, c) so a residue split can help."""
        atoms = [body] if body[0] == 'eq' else [g for g in conjuncts(body) if g[0] == 'eq']
        for a in atoms:
            p = S.thaw(a[1])
            c = p.get(((x, 1),))
            if c is None or any(dict(m).get(x) for m in p if m != ((x, 1),)):
                continue
            rest = {m: v for m, v in p.items() if m != ((x, 1),)}
            t = {m: -v/c for m, v in rest.items()}
            if all(v.denominator == 1 for v in t.values()):
                return t, None
            return None, int(abs(c))
        return None, None

    def small_polys(self, names, limit=6000):
        """Integer polynomials of degree at most 2 in the free variables: up to two non-constant terms with
        coefficients from -2 to 2, plus any constant from -8 to 8; fewest terms and smallest constants first."""
        from itertools import combinations
        monos = [((v, 1),) for v in names]
        for i, a in enumerate(names):
            for c in names[i:]:
                monos.append(((a, 2),) if a == c else tuple(sorted(((a, 1), (c, 1)))))
        consts = sorted(range(-8, 9), key=lambda v: (abs(v), v))
        count = 0
        for size in (0, 1, 2):
            for ms in combinations(monos, size):
                for cs in product((1, -1, 2, -2), repeat=size):
                    base = {m: Fraction(c) for m, c in zip(ms, cs)}
                    for k in consts:
                        if size == 0 and k == 0:
                            continue
                        out = dict(base)
                        if k:
                            out[()] = Fraction(k)
                        yield out
                        count += 1
                        if count >= limit:
                            return

    def witness_terms(self, given, phi):
        x, lo, hi, body = phi[1:]
        names = sorted(S.free(phi))
        found = []
        library = getattr(self, 'library', None)
        t, den = self.solved(body, x)
        if t is not None and t not in found:
            found.append(t)
        pts = self.samples(given, names, spread=4)
        data = []
        for env in pts:
            vals = self.valid(body, x, env, lo, hi, reach=200)
            if not vals:
                data = None                       # a point with no witness nearby
                break
            data.append((env, vals))
        self.spend(1+len(pts)*20)
        if data:
            if all(d[1][0] == data[0][1][0] for d in data):
                found.append(S.const(data[0][1][0]))
            for degree in (1, 2, 3):
                cand = self.fit(names, data, degree)
                if cand is not None and cand not in found:
                    found.append(cand)
        # The library's predictions come after the prover's own data fit, which finds the smallest witnesses, so
        # what it records stays canonical; they come before the costly enumeration.
        if library is not None:
            found += [t_ for t_ in library.predict(phi) if t_ not in found]
        # Small polynomials that work at every sample point and then on the grid.
        grid = self.grid(given, names)
        if pts:
            kept = 0
            for cand in self.small_polys(names):
                self.spend(1)
                if cand in found:
                    continue
                try:
                    if all(approx_truth(body, {**env, x: S.evaluate(cand, env)}) for env in pts[:12]):
                        self.spend(len(grid))
                        if all(approx_truth(body, {**env, x: S.evaluate(cand, env)}) for env in grid):
                            found.append(cand)
                            kept += 1
                            if kept >= 6:
                                break
                        else:
                            self.log.append(('refuted witness', T(cand)))
                except W.Unsupported:
                    break
        # Check each candidate on the grid; a failure is a counterexample that refits it.
        good = []
        avoid = getattr(self, 'avoid', set())
        found = [t for t in found if T(t) not in avoid]
        for t in found:
            for attempt in range(4):
                bad = None
                for env in grid:
                    self.spend(1)
                    if not approx_truth(body, {**env, x: S.evaluate(t, env)}):
                        bad = env
                        break
                if bad is None:
                    good.append(t)
                    break
                self.log.append(('refuted witness', T(t)))
                vals = self.valid(body, x, bad, lo, hi, reach=200)
                if not vals or data is None:
                    break
                data.append((bad, vals))
                t = self.fit(names, data, max(1, max((sum(k for _, k in m) for m in t), default=1)))
                if t is None:
                    break
        return good

    def exists(self, given, phi, depth):
        b = self.b
        x, lo, hi, body = phi[1:]
        for t in self.witness_terms(given, phi):
            mark = len(b.out)
            try:
                inner = self.prove(given, S.subst(body, x, t, b.meter), depth+1)
                ids = [self.prove(given, S.subst(bd, x, t, b.meter), depth+1) for bd in S.bounds(x, lo, hi)]
                self.log.append(('witness', T(t)))
                if getattr(self, 'library', None) is not None:
                    predicted = self.library.predict(phi)
                    if t in predicted:
                        self.library.hits += 1
                        self.log.append(('predicted', T(t)))
                    self.library.record(phi, t)
                return b.emit(given, phi, 'witness', [inner]+ids, {'term': T(t)})
            except Fail:
                del b.out[mark:]
        return self.split_residues(given, phi, depth)

    def split_residues(self, given, phi, depth, moduli=(2, 3, 4, 6)):
        """No single polynomial witness: split a free variable by its residue and look in each case. When an equation
        fixes the witness up to a denominator c, residues mod c come first."""
        names = sorted(S.free(phi))
        if phi[0] == 'exists':
            _, den = self.solved(phi[4], phi[1])
            if den and den >= 2:
                moduli = (den,)+tuple(m for m in moduli if m != den)
        if depth > self.max_depth-2 or not names:
            raise Fail('no witness')
        b = self.b
        for y in names:
            for k in moduli:
                mark = len(b.out)
                try:
                    qn = b.fresh('q')
                    cases = []
                    for r in range(k):
                        term = S.add({((qn, 1),): Fraction(k)}, S.const(r))
                        moved = b.subst_all(given, y, term)
                        inner = self.prove(moved, S.subst(phi, y, term, b.meter), depth+2)
                        eqh = S.atom('eq', S.add(S.add(S.var(y), {((qn, 1),): Fraction(k)}, -1), S.const(r), -1))
                        cases.append(b.emit(given+[eqh], phi, 'substitute', [inner], {'var': y, 'term': T(term)}))
                    self.log.append(('residues', f'{y} mod {k}'))
                    return b.emit(given, phi, 'residues', cases, {'poly': y, 'k': k, 'name': qn})
                except Fail:
                    del b.out[mark:]
        raise Fail('no witness in any residue split')

    # -- refutation

    def refute(self, given, f, depth):
        """A proof of not f."""
        b = self.b
        if f[0] in S.ATOMS:
            if f[0] == 'ge':
                sid = self.close_ge(given, S.add(S.const(-1), S.thaw(f[1]), -1))
                if sid is None:
                    raise Fail('cannot refute an inequality')
                return b.emit(given, ('not', f), 'negate', [sid])
            other = S.atom('ne' if f[0] == 'eq' else 'eq', S.thaw(f[1]))
            sid = self.close_atom(given, other)
            if sid is None:
                raise Fail('cannot refute an atom')
            return b.emit(given, ('not', f), 'negate', [sid])
        if f[0] == 'forall':
            # a counterexample: a value where the body fails, then refute the body there
            x, lo, hi, body = f[1:]
            names = sorted(S.free(f))
            for env in (self.samples(given, names, count=1) or [{}]):
                for v in sorted(range(-40, 41), key=lambda t: (abs(t), t)):
                    point = {**env, x: Fraction(v)}
                    if lo is not None and Fraction(v) < S.evaluate(S.thaw(lo), env):
                        continue
                    if hi is not None and Fraction(v) > S.evaluate(S.thaw(hi), env):
                        continue
                    try:
                        if approx_truth(body, point):
                            continue
                    except W.Unsupported:
                        continue
                    if names:
                        break                      # only closed counterexamples are used here
                    t = S.const(v)
                    mark = len(b.out)
                    try:
                        G = given+[f]
                        h = b.emit(G, f, 'hyp')
                        ids = [self.prove(G, S.subst(bd, x, t, b.meter), depth+1) for bd in S.bounds(x, lo, hi)]
                        inst = b.emit(G, S.subst(body, x, t, b.meter), 'instance', [h]+ids, {'term': str(v)})
                        nope = self.prove(given, ('not', S.subst(body, x, t, b.meter)), depth+1)
                        false = b.emit(G, ('false',), 'absurd', [inst, nope])
                        self.log.append(('counterexample', f'{x} = {v}'))
                        return b.emit(given, ('not', f), 'not_intro', [false])
                    except Fail:
                        del b.out[mark:]
            raise Fail('no counterexample found')
        if f[0] == 'exists':
            # not exists x. P: name a witness and show P fails for it
            x, lo, hi, body = f[1:]
            y = b.fresh('y')
            G = given+[f]
            inst = [S.subst(body, x, S.var(y), b.meter)]+[S.subst(bd, x, S.var(y), b.meter)
                                                         for bd in S.bounds(x, lo, hi)]
            G2 = G+inst
            nope = self.prove(given+inst[1:], ('not', inst[0]), depth+1)
            have = b.emit(G2, inst[0], 'hyp')
            false = b.emit(G2, ('false',), 'absurd', [have, nope])
            ex = b.emit(G, f, 'hyp')
            ch = b.emit(G, ('false',), 'choose', [ex, false], {'name': y})
            return b.emit(given, ('not', f), 'not_intro', [ch])
        if f[0] == 'and':
            for part, rule in ((f[1], 'and_left'), (f[2], 'and_right')):
                mark = len(b.out)
                try:
                    nope = self.refute(given, part, depth+1)
                    G = given+[f]
                    have = b.emit(G, part, rule, [b.emit(G, f, 'hyp')])
                    return b.emit(given, ('not', f), 'not_intro', [b.emit(G, ('false',), 'absurd', [have, nope])])
                except Fail:
                    del b.out[mark:]
            raise Fail('neither part of a conjunction fails')
        if f[0] == 'or':
            a, c = self.refute(given, f[1], depth+1), self.refute(given, f[2], depth+1)
            G = given+[f]
            left = b.emit(G+[f[1]], ('false',), 'absurd', [b.emit(G+[f[1]], f[1], 'hyp'), a])
            right = b.emit(G+[f[2]], ('false',), 'absurd', [b.emit(G+[f[2]], f[2], 'hyp'), c])
            return b.emit(given, ('not', f), 'not_intro', [b.emit(G, ('false',), 'cases', [b.emit(G, f, 'hyp'),
                                                                                             left, right])])
        if f[0] == 'not':
            inner = self.prove(given, f[1], depth+1)
            G = given+[f]
            return b.emit(given, ('not', f), 'not_intro', [b.emit(G, ('false',), 'absurd', [inner, b.emit(G, f, 'hyp')])])
        raise Fail(f'cannot refute {f[0]}')


# ---------------------------------------------------------------- helpers

def substitution(given, phi):
    """(x, t) for a hypothesis x = t, with x free in the goal and absent from t, or None."""
    free = S.free(phi)
    for g in given:
        if g[0] != 'eq':
            continue
        p = S.thaw(g[1])
        for m, c in p.items():
            if len(m) == 1 and m[0][1] == 1 and abs(c) == 1 and m[0][0] in free:
                x = m[0][0]
                rest = {n: v for n, v in p.items() if n != m}
                if all(x not in dict(n) for n in rest):
                    return x, {n: -v/c for n, v in rest.items()}
    return None


def conjuncts(f):
    return conjuncts(f[1])+conjuncts(f[2]) if f[0] == 'and' else [f]


def rename_refs(use, ren):
    out = {}
    for k, v in use.items():
        if k in ('ge', 'eq') and type(v) is list:
            out[k] = [[ren.get(r, r), m] for r, m in v]
        else:
            out[k] = v
    return out


def monomial_value(m, env):
    v = Fraction(1)
    for x, k in m:
        v *= env[x]**k
    return v


def solve_exact(rows, rhs):
    """A solution of the square-or-overdetermined system by exact elimination, consistent with every row, or None."""
    n = len(rows[0])
    A = [list(r)+[b] for r, b in zip(rows, rhs)]
    piv, r = [], 0
    for col in range(n):
        p = next((i for i in range(r, len(A)) if A[i][col]), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        A[r] = [v/A[r][col] for v in A[r]]
        for i in range(len(A)):
            if i != r and A[i][col]:
                f = A[i][col]
                A[i] = [a-f*c for a, c in zip(A[i], A[r])]
        piv.append(col)
        r += 1
    if any(not any(row[:n]) and row[n] for row in A):
        return None
    sol = [Fraction(0)]*n
    for i, col in enumerate(piv):
        sol[col] = A[i][n]
    return sol


def nesting(f):
    """How many unbounded quantifiers are nested in f, at most."""
    k = f[0]
    if k in S.QUANTS:
        return (1 if (f[2] is None or f[3] is None) else 0)+nesting(f[4])
    if k in ('and', 'or', 'implies', 'not'):
        return max(nesting(g) for g in f[1:])
    return 0


POINTS = 8000


def approx_truth(f, env, reach=None):
    """The value of a statement at a point, reading an unbounded quantifier over -reach..reach (40, or less when
    three or more are nested, so that at most about POINTS points are read). Used only to guess and to look for
    counterexamples; nothing here is a proof."""
    if reach is None:
        d = nesting(f)
        reach = 40 if d < 3 else max(1, int((POINTS**(1/d)-1)//2))
    k = f[0]
    if k in S.QUANTS and (f[2] is None or f[3] is None) and W.division(f) is None:
        x, lo, hi, body = f[1:]
        a = -reach if lo is None else int(S.evaluate(S.thaw(lo), env))
        c = reach if hi is None else int(S.evaluate(S.thaw(hi), env))
        vals = (approx_truth(body, {**env, x: Fraction(v)}, reach) for v in range(max(a, -reach), min(c, reach)+1))
        return all(vals) if k == 'forall' else any(vals)
    if k in ('and', 'or', 'implies', 'not'):
        if k == 'not':
            return not approx_truth(f[1], env, reach)
        a = approx_truth(f[1], env, reach)
        if k == 'and':
            return a and approx_truth(f[2], env, reach)
        if k == 'or':
            return a or approx_truth(f[2], env, reach)
        return (not a) or approx_truth(f[2], env, reach)
    if k in S.QUANTS and W.division(f) is None:
        x, lo, hi, body = f[1:]
        a, c = int(S.evaluate(S.thaw(lo), env)), int(S.evaluate(S.thaw(hi), env))
        vals = (approx_truth(body, {**env, x: Fraction(v)}, reach) for v in range(a, c+1))
        return all(vals) if k == 'forall' else any(vals)
    return W.truth(f, env)


def to_term(f):
    """A formula back in the problem language, for the cover search. None for forms it does not take."""
    k = f[0]
    if k in S.ATOMS:
        p = T(S.thaw(f[1]))
        return f'({p}){">=" if k == "ge" else "==" if k == "eq" else "!="}0'
    if k in ('and', 'or'):
        a, c = to_term(f[1]), to_term(f[2])
        return None if a is None or c is None else f"{'And' if k == 'and' else 'Or'}({a},{c})"
    if k == 'not':
        a = to_term(f[1])
        return None if a is None else f'Not({a})'
    if k in S.QUANTS:
        if W.division(f) is not None:
            return None
        x, lo, hi, body = f[1:]
        inner = to_term(body)
        if inner is None:
            return None
        lo_t = 'None' if lo is None else T(S.thaw(lo))
        hi_t = 'None' if hi is None else T(S.thaw(hi))
        return f'{k}({x},integers({lo_t},{hi_t}),{inner})'
    return None


def prove_claim(term, params=None, allocator=None, work=10**6, seed=0, library=None, lemmas=None):
    """(proof, value, log) for a claim, trying the claim and then its negation; (None, None, log) if neither."""
    goal = S.translate(term, params or {})
    if goal is None:
        return None, None, [('fail', 'outside the step language')]
    for target, value in ((goal, True), (('not', goal), False)):
        p = Prover(allocator=allocator, rng=random.Random(seed), work=work)
        p.library = library
        p.lemmas = lemmas
        try:
            p.prove([], target)
            p.log.append(('work', work-p.work))
            return dict(kind=S.KIND, steps=p.b.out), value, p.log
        except Fail as e:
            last = p.log+[('fail', str(e))]
    return None, None, last


# ---------------------------------------------------------------- the route

def mixed(mission):
    """After the claim's leading run of one quantifier, does another quantifier remain (other than a division's)?"""
    try:
        goal = S.translate(mission['term'], mission.get('parameters', {}))
    except Exception:
        return False
    if goal is None or goal[0] not in S.QUANTS:
        return False
    kind, f = goal[0], goal
    while f[0] == kind and W.division(f) is None:
        f = f[4]

    def inside(g):
        if g[0] in S.QUANTS:
            if W.division(g) is not None:
                return inside(g[4][4][2])
            return True
        return any(inside(h) for h in g[1:] if type(h) is tuple and h and type(h[0]) is str)
    return inside(f)


ATTEMPTS = 3


def route(ctx, cap):
    """Prove a claim in the step language, or its negation. Before submitting, the proof is checked with the boundary's
    `check` question; a failed step is reported back, and the search runs again with another seed, avoiding the
    witnesses that the failed proof used. Charged by the prover's own work and the cover searches it ran."""
    mission = ctx['mission']
    goal = S.translate(mission['term'], mission.get('parameters', {}))
    if goal is None:
        return dict(status='not_applicable', reason='outside the step language', paid=0)
    boundary = ctx.get('boundary')
    amgm = None
    campaign = ctx.get('campaign')
    if campaign is not None:
        import claim_amgm
        amgm = claim_amgm.learner(campaign.state, None)
    alloc = amgm.direct_allocations if amgm is not None and amgm.patterns is not None else None
    stored = campaign.state.get('prover', {}).get('library') if campaign is not None else None
    library = Library.load(stored) if campaign is not None else None
    lemmas = None
    if campaign is not None and campaign.state.get('prover', {}).get('lemmas'):
        import lemmas as LM
        lemmas = LM.Library.load(campaign.state['prover']['lemmas'])
    paid, reports, avoid = 0, [], set()
    templates = campaign.state.get('prover', {}).get('templates') if campaign is not None else None
    replayed = None
    if templates and boundary is not None and hasattr(boundary, 'check'):
        # A learned proof template first: written with no search, repaired by step where the boundary rejects it.
        import replay
        T = replay.Templates(templates)
        got = replay.replay(mission['term'], T, boundary.check, cap//2, mission.get('parameters', {}),
                            allocator=alloc, library=library, lemmas=lemmas)   # half: the search keeps the rest
        paid += got['work']+got['checks']
        replayed = dict(source=got['source'], checks=got['checks'], tried=got['tried'],
                        events=[list(map(str, e)) for e in got['events']][:20])
        if got['proof'] is not None:
            learned = library.records() if library is not None else []
            return dict(status='candidate', answer=got['value'], kind='computed', paid=min(paid, cap),
                        evidence=dict(certificate=got['proof'], proof_steps=len(got['proof']['steps']),
                                      replay=replayed, witnesses=learned[:40], predicted=0))
    for attempt in range(ATTEMPTS):
        left = cap-paid
        if left <= 0:
            break
        found = None
        for target, value in ((goal, True), (('not', goal), False)):
            p = Prover(allocator=alloc, rng=random.Random(attempt), work=left)
            p.avoid = avoid
            p.library = library
            p.lemmas = lemmas
            try:
                p.prove([], target)
                found = (dict(kind=S.KIND, steps=p.b.out), value, p)
                break
            except Fail:
                pass
            finally:
                paid += left-max(p.work, 0)
                left = cap-paid
            if left <= 0:
                break
        if found is None:
            break
        proof, value, p = found
        if boundary is None or not hasattr(boundary, 'check'):
            return dict(status='candidate', answer=value, kind='computed', paid=paid,
                        evidence=dict(certificate=proof, proof_steps=len(proof['steps']), log=p.log[:20]))
        paid += 1+len(proof['steps'])
        reply = boundary.check(proof)
        if reply.get('ok'):
            learned = library.records() if library is not None else []
            return dict(status='candidate', answer=value, kind='computed', paid=min(paid, cap),
                        evidence=dict(certificate=proof, proof_steps=len(proof['steps']), log=p.log[:20],
                                      reports=reports, witnesses=learned[:40], replay=replayed,
                                      lemmas_used=sorted({d for k, d in p.log if k == 'lemma'}),
                                      predicted=sum(k == 'predicted' for k, _ in p.log)))
        reports.append({k: reply.get(k) for k in ('step', 'rule', 'why', 'witness')})
        failed = next((st for st in proof['steps'] if st['id'] == reply.get('step')), None)
        if failed and failed.get('by') == 'witness':
            avoid.add(failed['use']['term'])
        if reply.get('status') == 'refused':
            break
    return dict(status='no_candidate', reason='no checked proof', paid=min(paid, cap), evidence=dict(reports=reports))


# ---------------------------------------------------------------- learned witness templates

def shape(f, free_order=None):
    """(key, constants, names): the formula with every coefficient and range end replaced by a slot, its variables
    renamed by first appearance, and the numbers in slot order."""
    names = {}
    consts = []

    def nm(x):
        if x not in names:
            names[x] = f'v{len(names)}'
        return names[x]
    for x in (free_order or []):
        nm(x)

    def poly(p):
        rows = []
        for m, c in sorted(p.items(), key=lambda t: t[0]):
            consts.append(c)
            rows.append(tuple((nm(x), k) for x, k in m))
        return tuple(rows)

    def go(g):
        k = g[0]
        if k in S.ATOMS:
            return (k, poly(S.thaw(g[1])))
        if k in ('true', 'false'):
            return (k,)
        if k in S.QUANTS:
            x, lo, hi, body = g[1:]
            v = nm(x)
            return (k, v, None if lo is None else poly(S.thaw(lo)), None if hi is None else poly(S.thaw(hi)), go(body))
        return (k,)+tuple(go(h) for h in g[1:])
    key = go(f)
    return repr(key), consts, names


def features(consts, kind):
    """Feature rows for a fit of one coefficient in terms of the goal's numbers."""
    if kind == 'constant':
        return [Fraction(1)]
    if kind[0] == 'linear':
        return [Fraction(1), consts[kind[1]]]
    if kind[0] == 'square':
        return [Fraction(1), consts[kind[1]], consts[kind[1]]**2]
    return [Fraction(1)]+list(consts)


KEYS = 200                       # shapes kept in a stored library


def check_library(d):
    """Validate a stored library: shapes as text, numbers as fractions, at most KEYS shapes of 24 rows."""
    if type(d) is not dict or len(d) > KEYS:
        raise ValueError('invalid prover library')
    for k, rows in d.items():
        if type(k) is not str or len(k) > 4000 or type(rows) is not list or len(rows) > 24:
            raise ValueError('invalid prover library')
        for cs, co in rows:
            [Fraction(x) for x in cs]
            for m, c in co:
                Fraction(c)
                if not all(type(v) is str and type(e) is int and e >= 0 for v, e in m):
                    raise ValueError('invalid prover library')


class Library:
    """Witnesses of solved there-exists goals, kept by shape, and fitted as functions of the goals' numbers."""

    def __init__(self, data=None):
        self.data = dict(data or {})              # key -> [(constants, {monomial in v-names: coefficient})]
        self.used = self.hits = 0
        self.loaded = {(k, repr((cs, co))) for k, rows in self.data.items() for cs, co in rows}

    def record(self, phi, t):
        free = sorted(S.free(phi))
        key, consts, names = shape(phi, free)
        coeffs = {tuple((names[x], k) for x, k in m): c for m, c in t.items()}
        rows = self.data.setdefault(key, [])
        if (consts, coeffs) not in rows:
            rows.append((consts, coeffs))
            del rows[:-24]

    def predict(self, phi):
        """Predicted witnesses for a goal of a known shape; [] when the shape is new or no fit holds."""
        free = sorted(S.free(phi))
        key, consts, names = shape(phi, free)
        rows = self.data.get(key, [])
        if not rows:
            return []
        back = {v: x for x, v in names.items()}
        monos = sorted({m for _, c in rows for m in c})
        kinds = ['constant']+[('linear', i) for i in range(len(consts))]+[('square', i) for i in range(len(consts))]
        kinds.append(('all',))
        out = {}
        for m in monos:
            ys = [c.get(m, Fraction(0)) for _, c in rows]
            got = None
            for kind in kinds:
                X = [features(cs, kind) for cs, _ in rows]
                if len(rows) < len(X[0])+1:
                    continue                     # one more instance than parameters, so a fit is a claim, not a copy
                sol = solve_exact(X, ys)
                if sol is None:
                    continue
                got = sum(a*b for a, b in zip(sol, features(consts, kind)))
                break
            if got is None:
                return []
            if got:
                out[m] = got
        if any(v.denominator != 1 for v in out.values()):
            return []
        self.used += 1
        return [{tuple((back[v], k) for v, k in m): c for m, c in out.items()}]

    def records(self):
        """What this job learned, for upkeep: [key, constants, coefficients] rows added since loading."""
        return [[k, [str(x) for x in cs], [[list(map(list, m)), str(c)] for m, c in co.items()]]
                for k, rows in self.data.items() for cs, co in rows if (k, repr((cs, co))) not in self.loaded]

    def merge(self, rec):
        k, cs, co = rec
        row = ([Fraction(x) for x in cs], {tuple(tuple(e) for e in m): Fraction(c) for m, c in co})
        rows = self.data.setdefault(k, [])
        if row not in rows:
            rows.append(row)
            del rows[:-24]
        del_keys = list(self.data)[:-KEYS]
        for key in del_keys:
            del self.data[key]

    def export(self):
        return {k: [[[str(x) for x in cs], [[list(map(list, m)), str(c)] for m, c in co.items()]] for cs, co in rows]
                for k, rows in self.data.items()}

    @classmethod
    def load(cls, d):
        data = {}
        for k, rows in (d or {}).items():
            data[k] = [([Fraction(x) for x in cs], {tuple(tuple(e) for e in m): Fraction(c) for m, c in co})
                       for cs, co in rows]
        return cls(data)
