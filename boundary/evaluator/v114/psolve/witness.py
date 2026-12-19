"""V107 · naming witnesses: the optimal objects found at small sizes become a named template that scales.

Procedure (DESIGN.md §4, applied to witnesses instead of constraints):
1. Collect the optimal objects (witnesses) of the small cases, exhaustively, for each size the time allows.
2. Represent each witness by its special part: for a colouring, the cells whose colour differs from the most common
   colour; for a set, its elements. Positions are integers or tuples of integers.
3. Anti-unify witnesses of different sizes: match the special parts element by element (in sorted order) and write
   every coordinate as an affine function a + b·n of the size. Sizes are tried all together, then by residue class.
   A third size, when there is one, is a held-out check.
4. Name the template, build it at sizes beyond the exhaustive range, check it is a valid object there, and compute
   its score. The scores form a sequence that the verb relations describe; its prediction at the stated size is a
   bound (upper for a minimum, lower for a maximum) that matched the true optimum at every exhaustive size.
"""
import itertools, time
from collections import Counter
from fractions import Fraction as F
from . import spaces as SP

def _special(x, default=None):
    """(kind, special part, default) for an object, or None if this representation does not apply. For a map the
    special part is the positions whose value differs from the default (the most common value unless given)."""
    if isinstance(x, SP.FrozenMap):
        if default is None: default = Counter(x.values()).most_common(1)[0][0]
        return 'map', tuple(sorted((k, v) for k, v in x.items() if v != default)), default
    if isinstance(x, frozenset): return 'set', tuple(sorted(x)), None
    return None

def _coords(pos):
    return pos if isinstance(pos, tuple) else (pos,)

def _optima(spec, P, deadline, cap=200000):
    """All optimal objects at the constants P, by listing (None if too many objects or out of time)."""
    S = spec.space(P)
    try:
        n = S.size()
    except Exception:
        n = None
    if n is None or n > cap: return None
    best, W = None, []
    for x in S:
        if time.time() > deadline: return None
        if not spec.holds(x, P): continue
        v = spec.val(x, P)
        if best is None or (v < best if spec.kind == 'min' else v > best): best, W = v, [x]
        elif v == best and len(W) < 400: W.append(x)
    return best, W

def _fit(sizes, parts):
    """Each part is a sorted tuple of positions (or (position, value) pairs). Fit every coordinate as a + b·n.
    Returns the template (a function of n giving the part) or None."""
    if len({len(p) for p in parts}) != 1: return None
    n0, n1 = sizes[0], sizes[1]
    tmpl = []
    for items in zip(*parts):
        val = None
        if isinstance(items[0], tuple) and len(items[0]) == 2 and not isinstance(items[0][1], int):
            if len({it[1] for it in items}) != 1: return None
            val = items[0][1]; items = [it[0] for it in items]
        cs = [_coords(it) for it in items]
        if len({len(c) for c in cs}) != 1: return None
        aff = []
        for j in range(len(cs[0])):
            y0, y1 = cs[0][j], cs[1][j]
            b = F(y1 - y0, n1 - n0); a = y0 - b * n0
            if any(a + b * n != c[j] for n, c in zip(sizes, cs)):
                # V110: a quadratic in the size, fitted on three sizes and checked on the rest (needs at least four)
                if len(sizes) < 4: return None
                xs3 = sizes[:3]; ys3 = [c[j] for c in cs[:3]]
                def lag(n, xs3=xs3, ys3=ys3):
                    tot = F(0)
                    for i in range(3):
                        term = F(ys3[i])
                        for k in range(3):
                            if k != i: term *= F(n - xs3[k], xs3[i] - xs3[k])
                        tot += term
                    return tot
                if any(lag(n) != c[j] for n, c in zip(sizes, cs)): return None
                c2 = (lag(2) - 2 * lag(1) + lag(0)) / 2; c1 = lag(1) - lag(0) - c2; c0 = lag(0)
                aff.append((c0, c1, c2)); continue
            aff.append((a, b))
        tmpl.append((aff, val, isinstance(items[0], tuple)))
    return tmpl

def _build(tmpl, n):
    out = []
    for aff, val, is_tuple in tmpl:
        c = [sum(co * n ** i for i, co in enumerate(af)) for af in aff]
        if any(x.denominator != 1 for x in c): return None
        pos = tuple(int(x) for x in c) if is_tuple else int(c[0])
        out.append(pos if val is None else (pos, val))
    return out

def _show(tmpl):
    def aff(*co):
        s = []
        for i in range(len(co) - 1, 0, -1):
            if co[i]: s.append(('' if co[i] == 1 else f'{co[i]}·') + ('n' if i == 1 else f'n^{i}'))
        if co[0] or not s: s.append(str(co[0]))
        return ' + '.join(s)
    parts = []
    for afs, val, is_tuple in tmpl:
        c = ', '.join(aff(*af) for af in afs); c = f'({c})' if is_tuple else c
        parts.append(c if val is None else f'{c} -> {val}')
    return '{' + '; '.join(parts) + '}'

def stage(spec, P, p, deadline, log, describe):
    """Witness naming for the constant p. describe(seq, deadline) returns (text, predictor, ...) or None."""
    if spec.kind not in ('min', 'max'): return None
    t0 = time.time()
    found = {}
    for n in range(1, 40):
        if time.time() > deadline - (deadline - t0) * 0.5: break
        Q = dict(P, **{p: n})
        try: r = _optima(spec, Q, deadline - (deadline - t0) * 0.5)
        except Exception: r = None
        if r is None:
            if n > 3: break
            continue
        best, W = r
        if best is None: continue
        found[n] = (best, W)
    if len(found) < 2: log.append('Witness naming: fewer than two sizes could be solved exhaustively'); return None
    log.append('Witness naming: optimal objects collected at sizes ' + ', '.join(f'{n} ({len(W)} optimal, value {b})' for n, (b, W) in found.items()))
    sizes_all = sorted(found)
    groups = [sizes_all] + [[n for n in sizes_all if n % m == r] for m in (2, 3) for r in range(m)]
    tried = set()
    for g in groups:
        g = tuple(g)
        if len(g) < 2 or g in tried: continue
        tried.add(g)
        first = found[g[0]][1][0]
        defaults = sorted({v for n in g for w in found[n][1] for v in w.values()}, key=repr) if isinstance(first, SP.FrozenMap) else [None]
        def combos_for(dflt):
            reps = []
            for n in g:
                sp = [_special(w, dflt) for w in found[n][1]]
                if any(s is None for s in sp): return iter(())
                reps.append(sorted(sp, key=lambda s: (len(s[1]), s[1])))
            return itertools.product(*[r[:6] for r in reps])
        for combo in itertools.islice(itertools.chain(*[combos_for(d) for d in defaults]), 4000):
            if time.time() > deadline: return None
            if len({c[2] for c in combo}) != 1: continue
            tmpl = _fit(list(g), [c[1] for c in combo])
            if tmpl is None: continue
            kind, default = combo[0][0], combo[0][2]
            name = f'{spec.name}:witness[{p}]'
            log.append(f'Witness naming: named {name} := {_show(tmpl)}' + (f' (all other positions {default})' if kind == 'map' else '') +
                       f', fitted on sizes {list(g)}' + (f', {len(g) - 2} held-out' if len(g) > 2 else ''))
            # build at larger sizes of the same class, check validity, compute the score
            step = (g[1] - g[0]) if len(g) > 1 else 1
            seq = {i: found[n][0] for i, n in enumerate(g)}
            n = g[-1]; i = len(g) - 1
            build_until = time.time() + max(1.0, (deadline - time.time()) * 0.6)
            while time.time() < build_until and len(seq) < 14:
                n += step; i += 1
                part = _build(tmpl, n)
                if part is None: break
                Q = dict(P, **{p: n})
                try:
                    S = spec.space(Q)
                    if kind == 'map':
                        dom = S.domain if hasattr(S, 'domain') else None
                        d = {k: default for k in dom}; d.update(dict(part)); x = SP.FrozenMap(d.items())
                    else: x = frozenset(part)
                    if not spec.holds(x, Q): log.append(f'  the template is not a valid object at size {n}'); break
                    seq[i] = spec.val(x, Q)
                except Exception as e:
                    log.append(f'  building the template at size {n} failed: {e!r}'[:200]); break
            log.append(f'  template scores by size: ' + ', '.join(f'{g[0] + step * k}: {v}' for k, v in sorted(seq.items())))
            target = P[p]
            if (target - g[0]) % step: log.append('  the stated size is not in this class'); continue
            k_t = (target - g[0]) // step
            d = describe(seq, max(deadline, time.time() + 5))
            if not d: log.append('  no relation describes the template scores'); continue
            text, pred = d[0], d[1]
            v = pred(k_t)
            if isinstance(v, F) and v.denominator == 1: v = int(v)
            bound = 'upper' if spec.kind == 'min' else 'lower'
            log.append(f'  template scores satisfy {text}; at {p} = {target}: {v} (an {bound} bound, equal to the optimum at sizes {list(g)})')
            return ('pattern', v, f'named witness template {_show(tmpl)}, scaled to {p} = {target}; '
                                  f'its value is an {bound} bound that matched the exhaustive optimum at sizes {list(g)}'), \
                   dict(name=name, kind='witness template', definition=_show(tmpl), default=str(default), sizes=list(g),
                        type=f'Func(size, Set(positions))')
    r = predicate_templates(spec, P, p, found, deadline, log, describe)
    if r: return r
    log.append('Witness naming: no template (coordinates polynomial in the size, or a predicate on coordinates) fits the witnesses (recorded as a naming certificate)')
    return None

def _pred_atoms():
    """Predicates on a position's coordinates c and the size n (V110: the special part may grow with the size)."""
    A = []
    for j in (0, 1):
        for m in (2, 3, 4):
            for r in range(m): A.append((f'c{j}%{m}={r}', (lambda j, m, r: lambda c, n: len(c) > j and c[j] % m == r)(j, m, r)))
        A.append((f'c{j}=1', (lambda j: lambda c, n: len(c) > j and c[j] == 1)(j)))
        A.append((f'c{j}=n', (lambda j: lambda c, n: len(c) > j and c[j] == n)(j)))
        A.append((f'c{j}<=n/2', (lambda j: lambda c, n: len(c) > j and 2 * c[j] <= n)(j)))
        A.append((f'c{j}>n/2', (lambda j: lambda c, n: len(c) > j and 2 * c[j] > n)(j)))
        A.append((f'c{j} in {{n/2, n/2+1}}', (lambda j: lambda c, n: len(c) > j and c[j] in (n / 2, n / 2 + 1))(j)))
    A.append(('c0=c1', lambda c, n: len(c) > 1 and c[0] == c[1]))
    A.append(('c0+c1=n+1', lambda c, n: len(c) > 1 and c[0] + c[1] == n + 1))
    for m in (2, 3):
        for r in range(m): A.append((f'(c0+c1)%{m}={r}', (lambda m, r: lambda c, n: len(c) > 1 and (c[0] + c[1]) % m == r)(m, r)))
    return A

def predicate_templates(spec, P, p, found, deadline, log, describe):
    """Name the witnesses' special parts by a predicate (one atom, or two joined by 'and'), then scale as before."""
    sizes = sorted(found)
    if len(sizes) < 2: return None
    first = found[sizes[0]][1][0]
    ismap = isinstance(first, SP.FrozenMap)
    defaults = sorted({v for n in sizes for w in found[n][1] for v in w.values()}, key=repr) if ismap else [None]
    A = _pred_atoms(); preds = [(a[0], (lambda f: lambda c, n: f(c, n))(a[1])) for a in A]
    preds += [(f'{a[0]} and {b[0]}', (lambda f, g: lambda c, n: f(c, n) and g(c, n))(a[1], b[1])) for a, b in itertools.combinations(A, 2)]
    for dflt in defaults:
        specials = {}
        for n in sizes:
            sp = set()
            for w in found[n][1]:
                k = _special(w, dflt)
                if k is None: return None
                vals = {v for _, v in k[1]} if ismap else {None}
                if len(vals) > 1: continue
                sp.add((frozenset(pos for pos, _ in k[1]) if ismap else frozenset(k[1]), next(iter(vals), None)))
            specials[n] = sp
        for name, pr in preds:
            if time.time() > deadline: return None
            val = None; ok = True
            for n in sizes:
                Q = dict(P, **{p: n}); S = spec.space(Q)
                univ = list(S.domain) if ismap else list(S.ground)
                want = frozenset(e for e in univ if _coords(e) is not None and pr(_coords(e), n))
                hit = [v for (st, v) in specials[n] if st == want]
                if not hit: ok = False; break
                val = hit[0]
            if not ok or not want: continue
            tname = f'{{e : {name}}}' + (f' -> {val}, others {dflt}' if ismap else '')
            log.append(f'Witness naming: named {spec.name}:witness[{p}] := {tname} (a predicate template; fits the witnesses at sizes {sizes})')
            import math as _m
            step = 0
            for a_, b_ in zip(sizes, sizes[1:]): step = _m.gcd(step, b_ - a_)
            step = step or 1
            seq = {}; i = 0; n = sizes[0]
            build_until = time.time() + max(1.0, (deadline - time.time()) * 0.6)
            while time.time() < build_until and len(seq) < 14:
                Q = dict(P, **{p: n})
                try:
                    S = spec.space(Q); univ = list(S.domain) if ismap else list(S.ground)
                    sel = [e for e in univ if _coords(e) is not None and pr(_coords(e), n)]
                    x = SP.FrozenMap({e: (val if e in sel else dflt) for e in univ}.items()) if ismap else frozenset(sel)
                    if not spec.holds(x, Q): break
                    seq[i] = spec.val(x, Q)
                except Exception: break
                i += 1; n += step
            target = P[p]
            if (target - sizes[0]) % step: continue
            k_t = (target - sizes[0]) // step
            d = describe(seq, max(deadline, time.time() + 5)) if len(seq) >= 7 else None
            if not d: log.append('  the predicate template\'s scores are not described by a relation'); continue
            v = d[1](k_t)
            if isinstance(v, F) and v.denominator == 1: v = int(v)
            bound = 'upper' if spec.kind == 'min' else 'lower'
            log.append(f'  template scores satisfy {d[0]}; at {p} = {target}: {v} (an {bound} bound)')
            return ('pattern', v, f'named predicate template {tname}, scaled to {p} = {target}; an {bound} bound equal to the optimum at sizes {sizes}'), \
                   dict(name=f'{spec.name}:witness[{p}]', kind='witness template', definition=tname, sizes=sizes, type='Func(size, Set(positions))',
                        payload=dict(pred=name, val=val, default=dflt))
    return None
