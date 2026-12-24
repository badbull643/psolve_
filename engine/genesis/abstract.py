"""Abstraction across inventions: separate definitions that are one concept with a parameter.

invent.py makes a predicate for each obstruction, so the same idea can appear several times: x < 2 for n mod 2 and
x < 3 for n mod 3, written differently (p1(S(x)) = eqn(x, 0); p3(S(x)) = p1(x)). Their definitions do not align,
but their uses do. Anti-unifying the use sites as B objects (bwire; the spine rule of psolve/induce_core.py: keep the
common constructor spine, make each differing leaf a hole) gives mod(_, k) with only the numeral k varying. As in
V2's vocabulary.abstract, a varying literal must be explained: here, by a parameter of one new definition.

    1. Group one-argument predicates whose uses anti-unify to one template with a single numeral hole k.
    2. Fit a two-argument definition Q with Q(x, k_i) = P_i(x) at every small x, for each member P_i (earlier
       two-argument inventions first, then the same two-argument shapes invent.py proposes).
    3. Prove each bridge Q(x, k_i) = P_i(x). Q is kept only if every bridge is proved.
    4. Generalise the members' property lemmas: try Q(u[k := t], t) = true for t in k, S(k), S(S(k)) (the first
       that holds at sample values), and prove it once for every k.

Kept abstractions come first when invent.py looks for a property, with second arguments drawn from the stuck
subterm's own numerals.
"""
import random

DEPTH = 3                       # nested inductions for bridges and the family lemma (the prover's default is 2)

from . import defs as D
from . import induct as I
from . import bwire as W
from . import invent as V


def numeral(t):
    k = 0
    while t[0] == 'S':
        k, t = k+1, t[1]
    return k if t == D.Z else None


def antiunify(x, y, holes):
    """Common spine of two terms (compared as interned B objects); differing leaves become holes. Numerals are
    leaves: S(S(0)) against S(S(S(0))) is one hole, not a hole under two S."""
    if x == y:
        return x
    if numeral(x) is not None and numeral(y) is not None:
        holes.append(('num', numeral(x), numeral(y)))
        return ('hole', len(holes)-1)
    if x[0] == 'v' and y[0] == 'v':
        holes.append(('var', x[1], y[1]))
        return ('hole', len(holes)-1)
    if x[0] == y[0] and len(x) == len(y) and x[0] != 'v':
        return (x[0],)+tuple(antiunify(a, b, holes) for a, b in zip(x[1:], y[1:]))
    holes.append(('other', x, y))
    return ('hole', len(holes)-1)


def same_object(x, y):
    a = W.arena()
    return W.term(a, x) is W.term(a, y)


def fill(t, values):
    if t[0] == 'hole':
        return values[t[1]]
    if t[0] == 'v':
        return t
    return (t[0],)+tuple(fill(a, values) for a in t[1:])


def groups(uses, th):
    """Members of one family: (template, {predicate: k}, a sample use per member)."""
    one = [(p, u) for p, u in uses if V.invented(p) and len(th.eqs[p][0][0]) == 2]
    out = []
    for i, (p, u) in enumerate(one):
        for q, w in one[i+1:]:
            if p == q:
                continue
            holes = []
            tpl = antiunify(u, w, holes)
            nums = [h for h in holes if h[0] == 'num']
            if len(nums) != 1 or any(h[0] == 'other' for h in holes) or nums[0][1] == nums[0][2]:
                continue
            k = [j for j, h in enumerate(holes) if h[0] == 'num'][0]
            for g in out:
                if same_object(g['template_key'], key(tpl, k)):
                    g['members'].setdefault(p, nums[0][1])
                    g['members'].setdefault(q, nums[0][2])
                    break
            else:
                out.append(dict(template=tpl, hole=k, holes=holes, template_key=key(tpl, k),
                                members={p: nums[0][1], q: nums[0][2]}, use={p: u, q: w}))
    return [g for g in out if len(set(g['members'].values())) == len(g['members'])]


def key(tpl, k):
    """The template with its numeral hole marked and every other hole made one variable, to compare families."""
    def go(t):
        if t[0] == 'hole':
            return D.v('_k') if t[1] == k else D.v('_')
        if t[0] == 'v':
            return t
        return (t[0],)+tuple(go(a) for a in t[1:])
    return go(tpl)


def two_argument_shapes(th):
    x, y = D.v('x'), D.v('y')
    lib2 = [n for n in th.order if V.invented(n) and len(th.eqs[n][0][0]) == 3]
    for n in lib2:
        yield n, None
    for c00 in (D.T, D.F):
        for c01 in (D.T, D.F):
            for c10 in (D.T, D.F):
                for body in (D.T, D.F, ('@', x, y)):
                    yield None, [(('@', D.Z, D.Z), c00), (('@', D.Z, D.S(y)), c01), (('@', D.S(x), D.Z), c10),
                                 (('@', D.S(x), D.S(y)), body)]


def fits(th, name, eqs, members, top=16):
    t2 = th.copy()
    nm = name
    if eqs is not None:
        nm = '_fit'
        t2.define(nm, [(V.rename(l, '@', nm), V.rename(r, '@', nm)) for l, r in eqs], 'bool')
    ev = t2.evaluator()
    try:
        return all(ev((nm, D.num(xv), D.num(k)), {}) == ev((p, D.num(xv)), {}) for p, k in members.items()
                   for xv in range(top))
    except (D.Big, ValueError, KeyError):
        return False


def abstract(p, log=None, limit=3):
    """Look for one abstraction among the prover's invented predicates. Returns a record or None. Changes the
    prover's theory and library only when everything is proved."""
    done = {m for ab in p.abstractions for m in ab['members']}
    for g in groups([u for u in p.uses if u[0] not in done], p.th):
        tried = 0
        for name, eqs in two_argument_shapes(p.th):
            if not fits(p.th, name, eqs, g['members']):
                continue
            tried += 1
            if tried > limit:
                break
            rec = attempt(p, g, name, eqs, log)
            if rec is not None:
                return rec
    return None


def attempt(p, g, name, eqs, log):
    saved = (len(p.lemmas), len(p.certs))
    new = eqs is not None
    if new:
        name = f'p{sum(1 for n in p.th.order if V.invented(n))+1}'
        p.th.define(name, [(V.rename(l, '@', name), V.rename(r, '@', name)) for l, r in eqs], 'bool')
        p.refresh()
    x = D.v('x')
    bridges = []
    inventing, p.inventing = p.inventing, True
    try:
        for member, k in sorted(g['members'].items(), key=lambda mk: mk[1]):
            st = ((name, x, D.num(k)), (member, x))
            c = p.prove(*st, inductions=DEPTH)
            if c is None:
                rollback(p, saved, name, new)
                p.record['rejected'].append(dict(predicate=f'abstraction {name}', rejected=f'bridge to {member}'))
                return None
            p.add_lemma(*st, c)
            bridges.append(f'{D.show(st[0])} = {D.show(st[1])}')
        p.inventing = inventing                     # the family lemma may need inventions of its own
        general = generalise(p, g, name)
    finally:
        p.inventing = inventing
    rec = dict(name=name, definition=V.describe(p.th, name), members=dict(g['members']), bridges=bridges,
               family=D.show(fill(g['template'], [D.v('k') if h[0] == 'num' else D.v(h[1]) for h in g['holes']])),
               general=general)
    p.abstractions.append(rec)
    if log:
        log(f'  abstraction {name}: {rec["definition"]}  members {rec["members"]}  general: {general}')
    return rec


def generalise(p, g, name, samples=60):
    """One property lemma for the whole family: Q(u[k := t], t) = true for every value of k."""
    kv = D.v('k_')
    rng = random.Random(5)
    ev = p.th.evaluator()
    for t in (kv, D.S(kv), D.S(D.S(kv))):
        vals = [t if h[0] == 'num' else D.v(h[1]) for h in g['holes']]
        u = fill(g['template'], vals)
        st = ((name, u, t), D.T)
        vs = D.variables(st[0])
        ok = True
        for _ in range(samples):
            env = {v: rng.randint(0, 9) for v in vs}
            try:
                if ev(st[0], env) is not True:
                    ok = False
                    break
            except D.Big:
                continue
        if not ok:
            continue
        c = p.prove(*st, inductions=DEPTH)
        if c is not None:
            p.add_lemma(*st, c)
            return f'{D.show(st[0])} = true'
        return f'not proved: {D.show(st[0])} = true'
    return None


def rollback(p, saved, name, new):
    del p.lemmas[saved[0]:]
    del p.certs[saved[1]:]
    p.inactive = {i for i in p.inactive if i < saved[0]}
    if new:
        p.th.undefine(name)
    p.refresh()
