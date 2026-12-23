"""Write a steps/v1 proof of a claim from the engine's own cover (claims.search), for boundary/steps.py to check.

The engine's own version of harness/steps/chains.py: it uses the engine's statement language (steplang) and the
engine's own cell arithmetic (claims.Cell.divide), never the boundary. The cover's structure becomes integer case
steps; each settled cell becomes explicit arithmetic: the termwise bound as multipliers, sums of squares as weighted
squares, the gcd argument as a congruence, a range hypothesis by subtracting it, the exchange argument by a new
coordinate, and a division by its quotient and remainder. AM-GM is not among the engine's own arguments; an
allocator (for example the learned patterns of claim_settle) can supply allocations, which become amgm steps.

`write` returns (proof, None) or (None, reason). A proof the boundary rejects comes back with the failing step.
"""
import ast
from fractions import Fraction
from math import gcd

import steplang as S


class Unsupported(Exception):
    pass


def P(text_):
    return S.parse(text_, fractions=True)


def T(p):
    return S.show_poly(p)


class Builder:
    def __init__(self):
        self.out = []
        self.fresh_count = 0
        self.meter = S.Meter(10**9)

    def fresh(self, base='t'):
        self.fresh_count += 1
        return f'{base}{self.fresh_count}'

    def emit(self, given, show, by, frm=(), use=None):
        sid = f's{len(self.out)+1}'
        self.out.append(dict(id=sid, given=[S.text(g) for g in given], show=S.text(show), by=by, **({'from': list(frm)}
                                                                                                    if frm else {}),
                             **({'use': use} if use else {})))
        return sid

    def subst_all(self, forms, x, t):
        return [S.subst(f, x, t, self.meter) for f in forms]


def ge(p):
    return S.atom('ge', p)


def mono(names, exps):
    return tuple(sorted((x, k) for x, k in zip(names, exps) if k))


# ---------------------------------------------------------------- arithmetic certificates for one cell

class Cell:
    """A cell: coordinate names, their sizes (None for no end), range hypotheses (polynomials >= 0)."""
    def __init__(self, names, sizes, span):
        self.names, self.sizes, self.span = list(names), list(sizes), list(span)

    def context(self):
        out = [ge(S.var(x)) for x in self.names]
        out += [ge(S.add(S.const(n-1), S.var(x), -1)) for x, n in zip(self.names, self.sizes) if n is not None]
        out += [ge(h) for h in self.span]
        return out

    def bound(self, x):
        return self.sizes[self.names.index(x)]


def termwise(r, cell):
    """Multipliers proving r >= 0 by bounding each negative term at the far corner, or None."""
    low = r.get((), Fraction(0))
    mults = {}
    for m, c in r.items():
        if not m or c > 0:
            continue
        exps = dict(m)
        order = [x for x in cell.names if x in exps]
        if set(exps)-set(order):
            return None
        N = {}
        for x in order:
            n = cell.bound(x)
            if n is None:
                return None
            N[x] = n-1
        corner = Fraction(c)
        for x in order:
            corner *= Fraction(N[x])**exps[x]
        low += corner
        # c t^e = c N^e + |c| (N^e - t^e), and N^e - t^e = sum_i (prod_{j<i} t_j^a_j)(N_i^a_i - t_i^a_i)(prod_{j>i} N_j^a_j)
        for i, x in enumerate(order):
            a = exps[x]
            left = {tuple((y, exps[y]) for y in order[:i]): Fraction(1)}
            right = Fraction(1)
            for y in order[i+1:]:
                right *= Fraction(N[y])**exps[y]
            geo = {}
            for s in range(a):
                geo = S.add(geo, {((x, s),) if s else (): Fraction(N[x])**(a-1-s)})
            part = S.times(left, geo, S.Meter(10**9))
            part = {mm: v*(-c)*right for mm, v in part.items()}
            mults[x] = S.add(mults.get(x, {}), part)
    if low < 0:
        return None
    use = [[f'n:{x}', T(m)] for x, m in mults.items() if m]
    return use


def gram_squares(q, names):
    """Weighted squares summing to q (degree at most two, nonnegative for all reals), or None."""
    vs = sorted({x for m in q for x, _ in m})
    if any(sum(k for _, k in m) > 2 for m in q):
        return None
    n = len(vs)+1
    g = [[Fraction(0)]*n for _ in range(n)]
    for m, c in q.items():
        places = [vs.index(x)+1 for x, k in m for _ in range(k)]
        i, j = ([0, 0]+places)[-2:]
        g[i][j] += c/2
        g[j][i] += c/2
    z = [{(): Fraction(1)}]+[S.var(x) for x in vs]
    out = []
    for i in range(n):
        d = g[i][i]
        if d < 0 or (d == 0 and any(g[i][j] for j in range(i+1, n))):
            return None
        if d == 0:
            continue
        s = dict(z[i])
        for j in range(i+1, n):
            if g[i][j]:
                s = S.add(s, {mm: v*g[i][j]/d for mm, v in z[j].items()})
        out.append([str(d), T(s)])
        for j in range(i+1, n):
            f = g[j][i]/d
            for k in range(i, n):
                g[j][k] -= f*g[i][k]
    rest = dict(q)
    meter = S.Meter(10**9)
    for d, s in out:
        sq = P(s)
        rest = S.add(rest, {mm: v*Fraction(d) for mm, v in S.times(sq, sq, meter).items()}, -1)
    return out if not rest else None


def certificate(r, cell, b, given):
    """Steps proving `given` |- r >= 0 inside a cell. Returns the step id, or None.
    Tries, as the boundary does, the termwise bound, squares, squares of the core, AM-GM, each also after
    subtracting one range hypothesis."""
    ctx = cell.context()
    index = {S.text(f)[1]: i for i, f in enumerate(given) if f[0] == 'ge'}

    def ref_bound(x):
        n = cell.bound(x)
        key = T(S.add(S.const(n-1), S.var(x), -1))
        return f'h{index[key]}'

    for h in [None]+cell.span:
        q = r if h is None else S.add(r, h, -1)
        extra = [] if h is None else [[f'h{index[T(h)]}', '1']]
        tw = termwise(q, cell)
        if tw is not None:
            use = [[ref_bound(x[2:]), m] for x, m in tw]+extra
            return b.emit(given, ge(r), 'combine', use={'ge': use} if use else {})
        sq = gram_squares(q, cell.names)
        if sq is not None:
            return b.emit(given, ge(r), 'combine', use={'squares': sq, **({'ge': extra} if extra else {})})
        core = {m: c for m, c in q.items() if c < 0 or all(k % 2 == 0 for _, k in m)}
        if len(core) < len(q):
            sq = gram_squares(core, cell.names)
            if sq is not None:
                return b.emit(given, ge(r), 'combine', use={'squares': sq, **({'ge': extra} if extra else {})})
        done = amgm(q, cell, b, given, ref_bound, extra, r)
        if done:
            return done
    return None


ALLOCATOR = None        # optional: (exponent-tuple polynomial, sizes) -> [(m, [(e, w), ...])] or None


def amgm(q, cell, b, given, ref_bound, extra, r):
    if ALLOCATOR is None:
        return None
    names = cell.names
    as_box = {}
    for m, c in q.items():
        if c.denominator != 1:
            return None
        d = dict(m)
        if set(d)-set(names):
            return None
        as_box[tuple(d.get(x, 0) for x in names)] = int(c)
    record = ALLOCATOR(as_box, list(cell.sizes))
    if not record:
        return None
    facts, rest = [], dict(q)
    for target, parts in record:
        need_ = -Fraction(as_box[target])
        # scale so the fact has integer coefficients
        scale = need_
        den = 1
        for e, w in parts:
            den = den*(need_*w).denominator//gcd(den, (need_*w).denominator)
        scale *= den
        poly = {}
        for e, w in parts:
            poly = S.add(poly, {mono(names, e): scale*w})
        poly = S.add(poly, {mono(names, target): scale}, -1)
        sid = b.emit(given, ge(poly), 'amgm', use=dict(terms=[[str(w), T({mono(names, e): Fraction(1)})] for e, w in parts],
                                                        target=T({mono(names, target): Fraction(1)}), scale=str(scale)))
        facts.append([sid, str(Fraction(1, den))])
        rest = S.add(rest, {mm: v/den for mm, v in poly.items()}, -1)
    tw = termwise(rest, cell)
    if tw is None:
        return None
    use = facts+[[ref_bound(x[2:]), m] for x, m in tw]+extra
    return b.emit(given, ge(r), 'combine', from_premises(facts), use={'ge': use})


def from_premises(facts):
    return [f for f, _ in facts]


def exchange(p, cell, b, given, depth=0):
    """A range hypothesis h = s - r >= 0, with s a coordinate appearing in h only as s, becomes the coordinate
    u = h >= 0 in place of s (s = u + r). The new cell has no end on that axis and one hypothesis fewer."""
    if depth > 3:
        return None
    for h in cell.span:
        for s_ in cell.names:
            if h.get(((s_, 1),)) != 1 or any(dict(m).get(s_) for m in h if m != ((s_, 1),)):
                continue
            r = S.add(S.var(s_), h, -1)                   # s = h + r, and r does not mention s
            u = b.fresh('u')
            term = S.add(S.var(u), r)
            i = cell.names.index(s_)
            names = cell.names[:i]+[u]+cell.names[i+1:]
            sizes = cell.sizes[:i]+[None]+cell.sizes[i+1:]
            span = [S.substitute(g, s_, term, b.meter) for g in cell.span if g is not h]
            wider = Cell(names, sizes, span)
            q = S.substitute(p, s_, term, b.meter)
            mark = len(b.out)
            inner = certificate(q, wider, b, wider.context())
            if inner is None:
                inner = exchange(q, wider, b, wider.context(), depth+1)
            if inner is None:
                del b.out[mark:]
                continue
            eqh = S.atom('eq', S.add(S.var(s_), term, -1))
            sub = b.emit(given+[eqh], ge(p), 'substitute', [inner], {'var': s_, 'term': T(term)})
            return b.emit(given, ge(p), 'define', [sub], {'name': u, 'term': T(h)})
    return None


# ---------------------------------------------------------------- statements inside a cell

def prove_true(f, cell, b, given):
    k = f[0]
    if k == 'ge':
        sid = certificate(S.thaw(f[1]), cell, b, given)
        if sid is None:
            sid = exchange(S.thaw(f[1]), cell, b, given)
        if sid is None:
            raise Unsupported('no argument for an inequality in a cell')
        return sid
    if k == 'eq':
        if not S.thaw(f[1]):
            return b.emit(given, f, 'combine')
        raise Unsupported('an equation that is not an identity')
    if k == 'ne':
        p = S.thaw(f[1])
        rest = [c for m, c in p.items() if m]
        g = gcd(*(int(c) for c in rest)) if rest else 0
        if g >= 2 and int(p.get((), 0)) % g:
            return b.emit(given, f, 'congruence', use={'k': g})
        for q in (S.add(p, S.const(1), -1), S.add({m: -c for m, c in p.items()}, S.const(1), -1)):
            sid = certificate(q, cell, b, given)
            if sid is not None:
                return b.emit(given, f, 'apart', [sid])
        raise Unsupported('no argument for p != 0 in a cell')
    if k == 'true':
        return b.emit(given, f, 'compute')
    if k == 'and':
        x, y = prove_true(f[1], cell, b, given), prove_true(f[2], cell, b, given)
        return b.emit(given, f, 'and', [x, y])
    if k == 'or':
        for side, rule in ((f[1], 'or_left'), (f[2], 'or_right')):
            try:
                mark = len(b.out)
                x = prove_true(side, cell, b, given)
                return b.emit(given, f, rule, [x])
            except Unsupported:
                del b.out[mark:]
        raise Unsupported('neither side of a disjunction')
    if k == 'forall':
        d = division(f)
        if d is None:
            raise Unsupported('a for-all inside a cell')
        return prove_division(f, d, cell, b, given)
    if k == 'not':
        return prove_not(f[1], cell, b, given)
    raise Unsupported(f'statement form {k} in a cell')


def prove_not(g, cell, b, given):
    """A proof of not g inside a cell."""
    f = ('not', g)
    if g[0] == 'ge':
        q = S.add(S.const(-1), S.thaw(g[1]), -1)
        sid = certificate(q, cell, b, given)
        if sid is None:
            sid = exchange(q, cell, b, given)
        if sid is None:
            raise Unsupported('no argument for a negated inequality')
        return b.emit(given, f, 'negate', [sid])
    if g[0] == 'eq':
        sid = prove_true(S.atom('ne', S.thaw(g[1])), cell, b, given)
        return b.emit(given, f, 'negate', [sid])
    if g[0] == 'ne':
        sid = prove_true(S.atom('eq', S.thaw(g[1])), cell, b, given)
        return b.emit(given, f, 'negate', [sid])
    if g[0] == 'false':
        return b.emit(given, f, 'not_intro', [b.emit(given+[g], g, 'hyp')])
    if g[0] == 'not':
        inner = prove_true(g[1], cell, b, given)
        no = b.emit(given+[g], g, 'hyp')
        return b.emit(given, f, 'not_intro', [b.emit(given+[g], ('false',), 'absurd', [inner, no])])
    if g[0] == 'and':
        for part, rule in ((g[1], 'and_left'), (g[2], 'and_right')):
            mark = len(b.out)
            try:
                nope = prove_not(part, cell, b, given)
            except Unsupported:
                del b.out[mark:]
                continue
            have = b.emit(given+[g], part, rule, [b.emit(given+[g], g, 'hyp')])
            return b.emit(given, f, 'not_intro', [b.emit(given+[g], ('false',), 'absurd', [have, nope])])
        raise Unsupported('neither part of a conjunction is false')
    if g[0] == 'or':
        a, c = prove_not(g[1], cell, b, given), prove_not(g[2], cell, b, given)
        G = given+[g]
        left = b.emit(given+[g, g[1]], ('false',), 'absurd', [b.emit(given+[g, g[1]], g[1], 'hyp'), a])
        right = b.emit(given+[g, g[2]], ('false',), 'absurd', [b.emit(given+[g, g[2]], g[2], 'hyp'), c])
        return b.emit(given, f, 'not_intro', [b.emit(G, ('false',), 'cases', [b.emit(G, g, 'hyp'), left, right])])
    if g[0] == 'forall':
        d = division(g)
        if d is None:
            raise Unsupported('a negated for-all inside a cell')
        q, r, p, kk, e, phi = d
        Q, R = quotient(p, kk, cell)
        G = given+[g]
        cur = b.emit(G, g, 'hyp')
        mid = S.subst(g[4], q, Q, b.meter)
        cur = b.emit(G, mid, 'instance', [cur], {'term': T(Q)})
        lo = prove_true(ge(R), cell, b, G)
        hi = prove_true(ge(S.add(S.const(kk-1), R, -1)), cell, b, G)
        imp = S.subst(mid[4], r, R, b.meter)
        cur = b.emit(G, imp, 'instance', [cur, lo, hi], {'term': T(R)})
        eq = b.emit(G, imp[1], 'combine')                   # p = k*Q + R is an identity
        got = b.emit(G, imp[2], 'apply', [cur, eq])
        nope = prove_not(imp[2], cell, b, given)
        return b.emit(given, f, 'not_intro', [b.emit(G, ('false',), 'absurd', [got, nope])])
    raise Unsupported(f'negated statement form {g[0]} in a cell')


def division(f):
    """(q, r, p, k, the equation, the body) when f is forall q, forall r in 0..k-1: p = k*q + r implies body."""
    if f[0] != 'forall' or f[2] is not None or f[3] is not None:
        return None
    q, inner = f[1], f[4]
    if inner[0] != 'forall' or inner[2] != S.frozen(S.const(0)) or inner[3] is None:
        return None
    r, top, imp = inner[1], S.thaw(inner[3]), inner[4]
    if set(top) - {()} or imp[0] != 'implies' or imp[1][0] != 'eq':
        return None
    kk = int(top.get((), 0))+1
    e = S.thaw(imp[1][1])
    for sign in (1, -1):
        p = S.add(S.add({m: sign*c for m, c in e.items()}, {((q, 1),): Fraction(kk)}), S.var(r))
        if q not in S.variables(p) and r not in S.variables(p):
            return q, r, p, kk, imp[1], imp[2]
    return None


def quotient(p, kk, cell):
    """Q and R with p = k*Q + R and 0 <= R <= k - 1 throughout the cell, from the cell's own arithmetic."""
    names = cell.names
    if S.variables(p)-set(names):
        raise Unsupported('a division of something other than the cell coordinates')
    import claims
    from psolve.universal_discovery import Meter, Exhausted
    as_box = {tuple(dict(m).get(x, 0) for x in names): int(c) for m, c in p.items()}
    ec = claims.Cell(list(cell.sizes), Meter(10**12))
    ec.given = [{tuple(dict(m).get(x, 0) for x in names): int(c) for m, c in h.items()} for h in cell.span]
    try:
        Qb, Rb = ec.divide(as_box, ec.constant(kk))
    except (claims.Question, Exhausted, ValueError):
        raise Unsupported('the quotient varies inside the cell')

    def back(t):
        return {mono(names, e): Fraction(c) for e, c in t.items() if c}
    return back(Qb), back(Rb)


def prove_division(f, d, cell, b, given):
    """forall q, forall r in 0..k-1: p = k*q + r implies phi(q, r). Inside the cell p = k*Q + R with 0 <= R <= k-1;
    from the equation and the bounds, k*(q - Q) lies between -(k-1) and k-1, so q = Q and r = R."""
    q, r, p, kk, e, phi = d
    Q, R = quotient(p, kk, cell)
    bounds_r = S.bounds(r, S.frozen(S.const(0)), S.frozen(S.const(kk-1)))
    G = given+bounds_r+[e]
    idx = {S.text(x)[1] if x[0] in S.ATOMS else None: i for i, x in enumerate(G)}
    stored = S.thaw(e[1])
    raw = S.add(S.add(p, {((q, 1),): Fraction(kk)}, -1), S.var(r), -1)
    sE = 1 if stored == raw else -1
    hE = f'h{len(G)-1}'
    lowR = prove_true(ge(R), cell, b, G)
    highR = prove_true(ge(S.add(S.const(kk-1), R, -1)), cell, b, G)
    kq_Q = S.add({((q, 1),): Fraction(kk)}, {m: kk*c for m, c in Q.items()}, -1)
    up = S.add(kq_Q, S.const(kk-1))                                    # k(q - Q) + k - 1 >= 0
    a = b.emit(G, ge(up), 'combine', [lowR], {'ge': [[f"h{idx[T(S.add(S.const(kk-1), S.var(r), -1))]}", '1'],
                                                     [lowR, '1']], 'eq': [[hE, str(-sE)]]})
    q_ge = b.emit(G, ge(S.add(S.var(q), Q, -1)), 'divide', [a], {'k': kk})
    down = S.add({m: -c for m, c in kq_Q.items()}, S.const(kk-1))      # -k(q - Q) + k - 1 >= 0
    c = b.emit(G, ge(down), 'combine', [highR], {'ge': [[f"h{idx[T(S.var(r))]}", '1'], [highR, '1']],
                                                  'eq': [[hE, str(sE)]]})
    Q_ge = b.emit(G, ge(S.add(Q, S.var(q), -1)), 'divide', [c], {'k': kk})
    qQ = S.add(S.var(q), Q, -1)
    eq_q = S.atom('eq', qQ)
    e_q = b.emit(G, eq_q, 'equal', [q_ge, Q_ge])
    s_e = 1 if S.thaw(eq_q[1]) == qQ else -1
    eq_r = S.atom('eq', S.add(S.var(r), R, -1))
    e_r = b.emit(G, eq_r, 'combine', [e_q], {'eq': [[e_q, str(-kk*s_e)], [hE, str(-sE)]]})
    # Now replace r by R and q by Q, and prove the body there.
    body = S.subst(S.subst(phi, r, R, b.meter), q, Q, b.meter)
    W = prove_true(body, cell, b, given)
    G2 = G+[eq_r, eq_q]
    after_r = S.subst(phi, r, R, b.meter)
    Z = b.emit([S.subst(x, r, R, b.meter) for x in G2], after_r, 'substitute', [W], {'var': q, 'term': T(Q)}) \
        if q in S.free(after_r) else W
    Y = b.emit(G2, phi, 'substitute', [Z], {'var': r, 'term': T(R)})
    X = b.emit(G+[eq_r], phi, 'lemma', [e_q, Y])
    g1 = b.emit(G, phi, 'lemma', [e_r, X])
    intro = b.emit(given+bounds_r, f[4][4], 'intro', [g1])
    gen_r = b.emit(given, f[4], 'generalize', [intro])
    return b.emit(given, f, 'generalize', [gen_r])


def closed_proof(f, b):
    """A statement with no free variables: by evaluation when its ranges are finite, otherwise as in a cell with no
    coordinates."""
    if computable(f):
        return b.emit([], f, 'compute')
    empty = Cell([], [], [])
    if f[0] == 'not':
        return prove_not(f[1], empty, b, [])
    return prove_true(f, empty, b, [])


# ---------------------------------------------------------------- the cover

def leaf(cell, phi, b):
    """given = the cell's context; prove phi there. Axes with one position are first set to zero."""
    given = cell.context()
    zero = [x for x, n in zip(cell.names, cell.sizes) if n == 1]
    if not zero:
        return prove_true(phi, cell, b, given)
    # x >= 0 and 0 - x >= 0 give x = 0, then substitute.
    x = zero[0]
    a = b.emit(given, ge(S.var(x)), 'hyp')
    c = b.emit(given, ge({((x, 1),): Fraction(-1)}), 'hyp')
    e = b.emit(given, S.atom('eq', S.var(x)), 'equal', [a, c])
    names = [y for y in cell.names if y != x]
    sizes = [n for y, n in zip(cell.names, cell.sizes) if y != x]
    span = [S.substitute(h, x, {}, b.meter) for h in cell.span]
    inner_cell = Cell(names, sizes, span)
    inner = leaf(inner_cell, S.subst(phi, x, {}, b.meter), b)
    with_eq = given+[S.atom('eq', S.var(x))]
    sub = b.emit(with_eq, phi, 'substitute', [inner], {'var': x, 'term': '0'})
    return b.emit(given, phi, 'lemma', [e, sub])


def derive(b, given, target, use, frm=()):
    return b.emit(given, target, 'combine', frm, use={'ge': use})


def cover(cell, phi, tree, b):
    """Prove cell.context() |- phi following the certificate tree (an iterator of entries)."""
    entry = next(tree)
    given = cell.context()
    if entry == 0:
        return leaf(cell, phi, b)
    if entry == 1:
        raise Unsupported('open cell')
    kind, i, k = entry
    x, n = cell.names[i], cell.sizes[i]
    if kind == 'cut':
        low_cell = Cell(cell.names, cell.sizes[:i]+[k]+cell.sizes[i+1:], cell.span)
        low_proof = cover(low_cell, phi, tree, b)
        y = b.fresh()
        hi_term = S.add(S.var(y), S.const(k))
        hi_cell = Cell(cell.names[:i]+[y]+cell.names[i+1:], cell.sizes[:i]+[None if n is None else n-k]+cell.sizes[i+1:],
                       [S.substitute(h, x, hi_term, b.meter) for h in cell.span])
        hi_phi = S.subst(phi, x, hi_term, b.meter)
        hi_proof = cover(hi_cell, hi_phi, tree, b)
        high = ge(S.add(S.var(x), S.const(k), -1))
        moved = b.subst_all(given+[high], x, hi_term)
        # moved contains y + k >= 0, y >= 0, (n - 1 - k - y >= 0), the substituted range hypotheses: a superset of
        # the new cell's context.
        sub = b.emit(given+[high, S.atom('eq', S.add(S.var(y), S.add(S.var(x), S.const(k), -1), -1))], phi,
                     'substitute', [hi_proof], {'var': x, 'term': T(hi_term)})
        dfn = b.emit(given+[high], phi, 'define', [sub], {'name': y, 'term': T(S.add(S.var(x), S.const(k), -1))})
        del moved
        return b.emit(given, phi, 'split', [low_proof, dfn], {'poly': x, 'at': k-1})
    if kind == 'stride':
        q = b.fresh('q')
        cases = []
        for r in range(k):
            term = S.add({((q, 1),): Fraction(k)}, S.const(r))
            size = None if n is None else (n-r+k-1)//k
            child = Cell(cell.names[:i]+[q]+cell.names[i+1:], cell.sizes[:i]+[size]+cell.sizes[i+1:],
                         [S.substitute(h, x, term, b.meter) for h in cell.span])
            child_phi = S.subst(phi, x, term, b.meter)
            proof = cover(child, child_phi, tree, b)
            moved = b.subst_all(given, x, term)
            # q >= 0 from k q + r >= 0; q <= size - 1 from n - 1 - k q - r >= 0
            low_h = b.emit(moved, ge(term), 'hyp')
            qpos = b.emit(moved, ge(S.var(q)), 'divide', [low_h], {'k': k})
            facts = [ge(S.var(q))]
            lemmas = [qpos]
            if n is not None:
                top = S.add(S.const(n-1-r), {((q, 1),): Fraction(-k)})
                top_h = b.emit(moved, ge(top), 'hyp')
                qtop = b.emit(moved, ge(S.add(S.const(size-1), S.var(q), -1)), 'divide', [top_h], {'k': k})
                facts.append(ge(S.add(S.const(size-1), S.var(q), -1)))
                lemmas.append(qtop)
            # Add the derived facts as hypotheses, innermost first.
            body = proof
            for j in range(len(lemmas)-1, -1, -1):
                body = b.emit(moved+facts[:j], child_phi, 'lemma', [lemmas[j], body])
            eqh = S.atom('eq', S.add(S.add(S.var(x), {((q, 1),): Fraction(k)}, -1), S.const(r), -1))
            sub = b.emit(given+[eqh], phi, 'substitute', [body], {'var': x, 'term': T(term)})
            cases.append(sub)
        return b.emit(given, phi, 'residues', cases, {'poly': x, 'k': k, 'name': q})
    if kind == 'order':
        j = k
        xi, xj = cell.names[i], cell.names[j]
        ni, nj = cell.sizes[i], cell.sizes[j]
        shared = min((s for s in (ni, nj) if s is not None), default=None)
        out = []
        # first: t_i >= t_j, t_i = t_j + h; second: t_j >= t_i + 1, t_j = t_i + 1 + h
        for side in ('first', 'second'):
            h = b.fresh('h')
            if side == 'first':
                a, bb, term, na, nb = xi, xj, S.add(S.var(xj), S.var(h)), ni, nj
                sizes = list(cell.sizes)
                sizes[j] = shared
                hyp = ge(S.add(S.var(xi), S.var(xj), -1))
            else:
                a, bb, term, na, nb = xj, xi, S.add(S.add(S.var(xi), S.var(h)), S.const(1)), nj, ni
                sizes = list(cell.sizes)
                sizes[i] = shared
                hyp = ge(S.add(S.add(S.var(xj), S.var(xi), -1), S.const(1), -1))
            names = list(cell.names)
            names[names.index(a)] = h
            child = Cell(names, sizes, [S.substitute(p, a, term, b.meter) for p in cell.span])
            child_phi = S.subst(phi, a, term, b.meter)
            proof = cover(child, child_phi, tree, b)
            moved = b.subst_all(given+[hyp], a, term)
            have = {S.text(f)[1]: idx for idx, f in enumerate(moved) if f[0] == 'ge'}
            need_ = [f for f in child.context() if f not in moved]
            lemmas, facts = [], []
            off = 0 if side == 'first' else 1
            for f in need_:
                p = S.thaw(f[1])
                # combine from moved: n_a - 1 - t_b - h - off >= 0 plus t_b >= 0 or h >= 0, with a constant left over
                found = None
                top = None if na is None else T(S.add(S.const(na-1-off), S.add(S.var(bb), S.var(h)), -1))
                for helper in (T(S.var(bb)), T(S.var(h))):
                    if top in have and helper in have:
                        use = [[f'h{have[top]}', '1'], [f'h{have[helper]}', '1']]
                        rest = S.add(S.add(p, P(top), -1), P(helper), -1)
                        if S.evidently(rest, {bb, h}) is None:
                            found = use
                            break
                if found is None:
                    raise Unsupported('could not derive an order cell bound')
                lemmas.append(b.emit(moved+facts, f, 'combine', use={'ge': found}))
                facts.append(f)
            body = proof
            for idx in range(len(lemmas)-1, -1, -1):
                body = b.emit(moved+facts[:idx], child_phi, 'lemma', [lemmas[idx], body])
            eqh = S.atom('eq', S.add(S.var(a), term, -1))
            sub = b.emit(given+[hyp, eqh], phi, 'substitute', [body], {'var': a, 'term': T(term)})
            dfn = b.emit(given+[hyp], phi, 'define', [sub],
                         {'name': h, 'term': T(S.add(S.var(a), S.add(term, S.var(h), -1), -1))})
            out.append(dfn)
        # split on t_i - t_j at -1: the low side is the second part, the high side the first
        return b.emit(given, phi, 'split', [out[1], out[0]], {'poly': f'{xi} - {xj}', 'at': -1})
    raise Unsupported('unknown split')


# ---------------------------------------------------------------- whole claims

def peel(goal, n=None):
    """forall x1 .. forall xn. body -> ([(x, lo, hi)], body) for the leading quantifiers of one kind (at most n: the
    claim's own variables, not those a division introduced)."""
    kind, levels, f = goal[0], [], goal
    while f[0] == kind and kind in S.QUANTS and (n is None or len(levels) < n):
        levels.append(f[1:4])
        f = f[4]
    return kind, levels, f


def forms_for(levels):
    out = []
    for x, lo, hi in levels:
        if lo is None and hi is None:
            out.append(('plus', 'minus'))
        elif lo is None or hi is None:
            out.append(('down',) if lo is None else ('up',))
        else:
            loc, hic = S.thaw(lo), S.thaw(hi)
            if set(loc) <= {()} and set(hic) <= {()}:
                out.append(('up',))
            else:
                out.append(('span',))
    return out


def forall_true(goal, tree, b, n=None):
    kind, levels, body = peel(goal, n)
    forms = forms_for(levels)
    it = iter(tree)
    bounds_all = []
    for x, lo, hi in levels:
        bounds_all += S.bounds(x, lo, hi)

    def moved_end(e, subs):
        if e is None:
            return None
        p = S.thaw(e)
        for y, yt in subs:
            p = S.substitute(p, y, yt, b.meter)
        return S.frozen(p)

    def place(i, given, phi, names, sizes, span, subs=()):
        """Introduce coordinates for variables i.. and then follow the tree."""
        if i == len(levels):
            cell = Cell(names, sizes, span)
            missing = [f for f in cell.context() if f not in given]
            if missing:
                raise Unsupported('cell context not available')
            return cover(cell, phi, it, b)
        x, lo, hi = levels[i]
        options = forms[i]
        if options == ('plus', 'minus'):
            parts = []
            for form, side in (('plus', ge(S.var(x))), ('minus', ge(S.add(S.const(-1), S.var(x), -1)))):
                parts.append(one(i, form, given+[side], phi, names, sizes, span, subs))
            return b.emit(given, phi, 'split', [parts[1], parts[0]], {'poly': x, 'at': -1})
        return one(i, options[0], given, phi, names, sizes, span, subs)

    def one(i, form, given, phi, names, sizes, span, subs):
        x, lo, hi = levels[i]
        lo, hi = moved_end(lo, subs), moved_end(hi, subs)
        t = b.fresh()
        if form in ('up', 'span'):
            xt = S.add(S.thaw(lo), S.var(t))
        elif form == 'down':
            xt = S.add(S.thaw(hi), S.var(t), -1)
        elif form == 'plus':
            xt = S.var(t)
        else:
            xt = S.add(S.const(-1), S.var(t), -1)
        size = None
        new_span = [S.substitute(h, x, xt, b.meter) for h in span]
        if form == 'up' and hi is not None:
            size = int(S.thaw(hi).get((), 0)-S.thaw(lo).get((), 0)+1)
            if size < 1:
                raise Unsupported('empty range')
        if form == 'span':
            new_span.append(S.add(S.substitute(S.thaw(hi), x, xt, b.meter), xt, -1))
        moved = b.subst_all(given, x, xt)
        inner = place(i+1, moved, S.subst(phi, x, xt, b.meter), names+[t], sizes+[size], new_span,
                      tuple(subs)+((x, xt),))
        eqh = S.atom('eq', S.add(S.var(x), xt, -1))
        sub = b.emit(given+[eqh], phi, 'substitute', [inner], {'var': x, 'term': T(xt)})
        if form in ('up', 'span'):
            t_is = S.add(S.var(x), S.thaw(lo), -1)
        elif form == 'down':
            t_is = S.add(S.thaw(hi), S.var(x), -1)
        elif form == 'plus':
            t_is = S.var(x)
        else:
            t_is = S.add(S.const(-1), S.var(x), -1)
        return b.emit(given, phi, 'define', [sub], {'name': t, 'term': T(t_is)})

    last = place(0, bounds_all, body, [], [], [])
    try:
        next(it)
        raise Unsupported('unused certificate entries')
    except StopIteration:
        pass
    # generalize from the innermost variable outward
    proof, inner = last, body
    for idx in range(len(levels)-1, -1, -1):
        x, lo, hi = levels[idx]
        inner = (kind, x, lo, hi, inner)
        outer_given = []
        for y, l2, h2 in levels[:idx]:
            outer_given += S.bounds(y, l2, h2)
        proof = b.emit(outer_given, inner, 'generalize', [proof])
    return proof


def exists_false(goal, tree, b, n=None):
    """Not (there exists x1..xn with P): prove for-all x1..xn, not P along the cover, then assume a witness, name it,
    instantiate, and reach a contradiction."""
    kind, levels, body = peel(goal, n)
    fg = ('not', body)
    for x, lo, hi in reversed(levels):
        fg = ('forall', x, lo, hi, fg)
    every = forall_true(fg, tree, b, n)
    H = [goal]
    names = [b.fresh('y') for _ in levels]
    # descend: f_k is the k-th there-exists with earlier witnesses named
    fs, insts, f = [], [], goal
    for (x, _, _), y in zip(levels, names):
        fs.append(f)
        inner = S.subst(f[4], x, S.var(y), b.meter)
        insts.append([inner]+[S.subst(bd, x, S.var(y), b.meter) for bd in S.bounds(x, f[2], f[3])])
        f = inner
    context = H+[g for part in insts for g in part]
    # at the bottom: instantiate the for-all at the names and contradict
    cur, g = every, fg
    for (x, _, _), y in zip(levels, names):
        nxt = S.subst(g[4], x, S.var(y), b.meter)
        cur = b.emit(context, nxt, 'instance', [cur], {'term': y})
        g = nxt
    have = b.emit(context, f, 'hyp')
    proof = b.emit(context, ('false',), 'absurd', [have, cur])
    # wrap the choices from the inside out
    for k in range(len(levels)-1, -1, -1):
        outer = H+[g2 for part in insts[:k] for g2 in part]
        ex = b.emit(outer, fs[k], 'hyp')
        proof = b.emit(outer, ('false',), 'choose', [ex, proof], {'name': names[k]})
    return b.emit([], ('not', goal), 'not_intro', [proof])


def at_point(goal, point, b, refute, n=None):
    """A counterexample to a for-all chain (refute=True) or a witness for a there-exists chain."""
    kind, levels, body = peel(goal, n)
    vals = {}
    for (x, lo, hi), v in zip(levels, point):
        vals[x] = v
    closed = body
    for x, _, _ in levels:
        closed = S.subst(closed, x, S.const(vals[x]), b.meter)
    if refute:
        H = [goal]
        cur = b.emit(H, goal, 'hyp')
        f = goal
        for x, _, _ in levels:
            t = S.const(vals[x])
            # f has the earlier values in its range already
            bounds_ = [S.subst(bd, x, t, b.meter) for bd in S.bounds(x, f[2], f[3])]
            ids = [b.emit(H, bd, 'compute') for bd in bounds_]
            nxt = S.subst(f[4], x, t, b.meter)
            cur = b.emit(H, nxt, 'instance', [cur]+ids, {'term': str(vals[x])})
            f = nxt
        neg = closed_proof(('not', closed), b)
        false = b.emit(H, ('false',), 'absurd', [cur, neg])
        return b.emit([], ('not', goal), 'not_intro', [false])
    # witness: build from the inside out
    chain_ = []
    f = goal
    for x, lo, hi in levels:
        chain_.append(f)
        f = S.subst(f[4], x, S.const(vals[x]), b.meter)
    proof = closed_proof(f, b)
    for g in reversed(chain_):
        x, lo, hi, inner = g[1:]
        t = S.const(vals[x])
        ids = [b.emit([], S.subst(bd, x, t, b.meter), 'compute') for bd in S.bounds(x, lo, hi)]
        target = g
        # g has earlier variables already replaced by their values (we substituted while descending)
        proof = b.emit([], target, 'witness', [proof]+ids, {'term': str(vals[x])})
    return proof


def computable(f, env=None):
    """No free variables and every range finite once the outer values are known."""
    env = env or {}
    k = f[0]
    if k in S.ATOMS:
        return S.variables(S.thaw(f[1])) <= set(env)
    if k in ('true', 'false'):
        return True
    if k in S.QUANTS:
        x, lo, hi, body = f[1:]
        if lo is None or hi is None or not computable(('ge', lo), env) or not computable(('ge', hi), env):
            return False
        return computable(body, {**env, x: 0})
    return all(computable(g, env) for g in f[1:])


def truth(f, env):
    """The value of a statement at a point. A division's for-alls are read by their meaning."""
    k = f[0]
    if k in S.ATOMS:
        v = S.evaluate(S.thaw(f[1]), env)
        return v >= 0 if k == 'ge' else (v == 0 if k == 'eq' else v != 0)
    if k in ('true', 'false'):
        return k == 'true'
    if k == 'not':
        return not truth(f[1], env)
    if k in ('and', 'or', 'implies'):
        a = truth(f[1], env)
        if k == 'and':
            return a and truth(f[2], env)
        if k == 'or':
            return a or truth(f[2], env)
        return (not a) or truth(f[2], env)
    d = division(f)
    if d is not None:
        q, r, p, kk, e, phi = d
        quo, rem = divmod(int(S.evaluate(p, env)), kk)
        return truth(phi, {**env, q: Fraction(quo), r: Fraction(rem)})
    x, lo, hi, body = f[1:]
    if lo is None or hi is None:
        raise Unsupported('an unbounded quantifier inside the statement')
    a, c = int(S.evaluate(S.thaw(lo), env)), int(S.evaluate(S.thaw(hi), env))
    vals = (truth(body, {**env, x: Fraction(v)}) for v in range(a, c+1))
    return all(vals) if k == 'forall' else any(vals)


def corners(goal, tree, n):
    """The corner of every cell of the cover, as values of the claim's variables, in the cover's order."""
    kind, levels, body = peel(goal, n)
    forms = forms_for(levels)
    it = iter(tree)
    meter = S.Meter(10**9)
    count = [0]

    def fresh():
        count[0] += 1
        return f'c{count[0]}'

    def place(i, exprs, sizes, names):
        if i == len(levels):
            yield from walk(exprs, sizes, names)
            return
        x, lo, hi = levels[i]
        for form in forms[i]:
            t = fresh()
            sub = lambda e: None if e is None else S.frozen(substitute_all(S.thaw(e), exprs))
            lo2, hi2 = sub(lo), sub(hi)
            if form in ('up', 'span'):
                xt = S.add(S.thaw(lo2), S.var(t))
            elif form == 'down':
                xt = S.add(S.thaw(hi2), S.var(t), -1)
            elif form == 'plus':
                xt = S.var(t)
            else:
                xt = S.add(S.const(-1), S.var(t), -1)
            size = None
            if form == 'up' and hi is not None:
                size = int(S.thaw(hi).get((), 0)-S.thaw(lo).get((), 0)+1)
            yield from place(i+1, {**exprs, x: xt}, sizes+[size], names+[t])

    def substitute_all(p, exprs):
        for y, yt in exprs.items():
            p = S.substitute(p, y, yt, meter)
        return p

    def walk(exprs, sizes, names):
        entry = next(it)
        if entry in (0, 1):
            point = {}
            for x, e in exprs.items():
                point[x] = int(S.evaluate(e, {t: Fraction(0) for t in names}))
            yield point
            return
        kind_, i, k = entry
        x = names[i]
        def moved(t_, term):
            return {y: S.substitute(e, t_, term, meter) for y, e in exprs.items()}
        if kind_ == 'cut':
            yield from walk(exprs, sizes[:i]+[k]+sizes[i+1:], names)
            y = fresh()
            yield from walk(moved(x, S.add(S.var(y), S.const(k))),
                            sizes[:i]+[None if sizes[i] is None else sizes[i]-k]+sizes[i+1:], names[:i]+[y]+names[i+1:])
        elif kind_ == 'stride':
            for r in range(k):
                q = fresh()
                size = None if sizes[i] is None else (sizes[i]-r+k-1)//k
                yield from walk(moved(x, S.add({((q, 1),): Fraction(k)}, S.const(r))), sizes[:i]+[size]+sizes[i+1:],
                                names[:i]+[q]+names[i+1:])
        else:
            j = k
            xi, xj = names[i], names[j]
            shared = min((s_ for s_ in (sizes[i], sizes[j]) if s_ is not None), default=None)
            h = fresh()
            s1 = list(sizes)
            s1[j] = shared
            yield from walk(moved(xi, S.add(S.var(xj), S.var(h))), s1, [h if v == xi else v for v in names])
            h = fresh()
            s2 = list(sizes)
            s2[i] = shared
            yield from walk(moved(xj, S.add(S.add(S.var(xi), S.var(h)), S.const(1))), s2,
                            [h if v == xj else v for v in names])
    yield from place(0, {}, [], [])


def in_range(goal, point, n):
    kind, levels, body = peel(goal, n)
    env = {}
    for x, lo, hi in levels:
        v = Fraction(point[x])
        if lo is not None and v < S.evaluate(S.thaw(lo), env):
            return False
        if hi is not None and v > S.evaluate(S.thaw(hi), env):
            return False
        env[x] = v
    return True


def deciding_point(goal, tree, n, refute):
    kind, levels, body = peel(goal, n)
    for point in corners(goal, tree, n):
        if not in_range(goal, point, n):
            continue
        env = {x: Fraction(v) for x, v in point.items()}
        try:
            if truth(body, env) != refute:
                return [point[x] for x, _, _ in levels]
        except Unsupported:
            continue
    return None


def leading(term):
    """How many quantifiers of the same kind the claim starts with: its own variables."""
    root = ast.parse(term, mode='eval').body
    n, kind = 0, None
    while isinstance(root, ast.Call) and isinstance(root.func, ast.Name) and root.func.id in ('forall', 'exists') \
            and kind in (None, root.func.id) and len(root.args) == 3:
        kind = root.func.id
        n += 1
        root = root.args[2]
    return n


def write(term, params, tree, value):
    """(proof, None) or (None, reason), for a claim the engine's cover settles with the given value."""
    goal = S.translate(term, params)
    if goal is None:
        return None, 'outside the step language'
    n = leading(term)
    b = Builder()
    try:
        kind = goal[0]
        if kind == 'forall' and value:
            forall_true(goal, tree, b, n)
        elif kind == 'forall' or (kind == 'exists' and value):
            point = deciding_point(goal, tree, n, refute=(kind == 'forall'))
            if point is None:
                return None, 'no deciding point among the cell corners'
            at_point(goal, point, b, refute=(kind == 'forall'), n=n)
        else:
            exists_false(goal, tree, b, n)
    except (Unsupported, S.Bad, StopIteration) as e:
        return None, str(e) or type(e).__name__
    return dict(kind=S.KIND, steps=b.out), None


# ---------------------------------------------------------------- direct proofs, without a cover

def direct(term, params, allocator=None):
    """A proof of 'for all x in their ranges, p >= 0' in the original variables, with no cover: p is evidently
    nonnegative, a sum of squares, or AM-GM steps (from the allocator) plus something evidently nonnegative.
    A variable whose range starts at or above 0 is known nonnegative; any other variable may only appear with even
    exponents where AM-GM needs it. Returns the proof or None."""
    goal = S.translate(term, params)
    if goal is None or goal[0] != 'forall':
        return None
    n = leading(term)
    kind, levels, body = peel(goal, n)
    if body[0] != 'ge':
        return None
    names = [x for x, _, _ in levels]
    b = Builder()
    given = []
    for x, lo, hi in levels:
        given += S.bounds(x, lo, hi)
    # x >= 0 from x - lo >= 0 when lo is a constant >= 0
    lemmas, signs = [], []
    for x, lo, hi in levels:
        if lo is None:
            continue
        low = S.thaw(lo)
        if set(low) <= {()} and low.get((), 0) >= 0:
            fact = ge(S.var(x))
            h = given.index(ge(S.add(S.var(x), low, -1)))
            lemmas.append((fact, dict(given=list(given), use={'ge': [[f'h{h}', '1']]})))
            signs.append(x)
    G = given+[f for f, _ in lemmas]
    p = S.thaw(body[1])
    proof = None
    if S.evidently(p, set(signs)) is None:
        proof = b.emit(G, body, 'combine')
    if proof is None:
        sq = gram_squares(p, names)
        if sq is not None:
            proof = b.emit(G, body, 'combine', use={'squares': sq})
    if proof is None and allocator is not None:
        proof = direct_amgm(p, names, set(signs), allocator, b, G, body)
    if proof is None:
        return None
    # discharge the sign facts, innermost last
    for j in range(len(lemmas)-1, -1, -1):
        fact, spec = lemmas[j]
        ctx = given+[f for f, _ in lemmas[:j]]
        sid = b.emit(ctx, fact, 'combine', use=spec['use'])
        proof = b.emit(ctx, body, 'lemma', [sid, proof])
    for idx in range(len(levels)-1, -1, -1):
        x, lo, hi = levels[idx]
        inner = goal
        for _ in range(idx):
            inner = inner[4]
        outer = []
        for y, l2, h2 in levels[:idx]:
            outer += S.bounds(y, l2, h2)
        proof = b.emit(outer, inner, 'generalize', [proof])
    return dict(kind=S.KIND, steps=b.out)


def direct_amgm(p, names, signs, allocator, b, G, body):
    as_box = {}
    for m, c in p.items():
        d = dict(m)
        as_box[tuple(d.get(x, 0) for x in names)] = int(c)
    record = allocator(as_box, [None]*len(names))
    if not record:
        return None
    facts, rest = [], dict(p)
    for target, parts in record:
        for i, x in enumerate(names):
            if x not in signs and any(e[i] % 2 for e, _ in parts):
                return None                       # AM-GM needs x >= 0 or even exponents
        need_ = -Fraction(as_box[target])
        den = 1
        for e, w in parts:
            den = den*(need_*w).denominator//gcd(den, (need_*w).denominator)
        scale = need_*den
        poly = {}
        for e, w in parts:
            poly = S.add(poly, {mono(names, e): scale*w})
        poly = S.add(poly, {mono(names, target): scale}, -1)
        sid = b.emit(G, ge(poly), 'amgm', use=dict(terms=[[str(w), T({mono(names, e): Fraction(1)})] for e, w in parts],
                                                    target=T({mono(names, target): Fraction(1)}), scale=str(scale)))
        facts.append([sid, str(Fraction(1, den))])
        rest = S.add(rest, {mm: v/den for mm, v in poly.items()}, -1)
    if S.evidently(rest, signs) is not None:
        return None
    return b.emit(G, body, 'combine', [f for f, _ in facts], use={'ge': facts})
