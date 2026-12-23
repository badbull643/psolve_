"""Proof templates: checked step proofs learned as functions of the claim's numbers, replayed, and repaired by step.

A checked proof of one claim is split into a skeleton (its rules, references and the monomials of every polynomial
it writes) and slots (every coefficient). Proofs of claims of the same shape whose skeletons agree are rows of one
template, and each slot is fitted as a function of the claim's numbers, as prover.Library fits witnesses. For a new
claim of that shape the template writes a whole proof at the cost of its slots, with no search. Such a proof can be
wrong: a slot may not follow the fitted rule, or the proof's structure may change with the numbers.

When the boundary rejects a step, the report names it. `repair` re-proves only that step with the prover's search,
or, when its statement is wrong (the boundary's witness point makes it false, or a slot of it could not be fitted),
the nearest step above it whose statement is still known. The steps that checked are kept. The repaired proof,
once checked, is a new row: of the template if its skeleton is unchanged, of a new template if not.

Nothing here imports the boundary: proofs are checked through the session's `check` question, passed in.
"""
from fractions import Fraction
import json
import re

import prover as P
import steplang as S

MAX_ROWS = 12
KINDS_PER_SLOT = 64


# ---------------------------------------------------------------- skeletons and slots

def polynomial(text):
    """The polynomial a string in a proof denotes, or None when it is not one."""
    if type(text) is not str or not text or len(text) > 20_000:
        return None
    try:
        return S.parse(text, fractions=True)
    except Exception:
        return None


FRESH = re.compile(r'[a-z]+[0-9]+$')


def names_of(f):
    """Every variable a formula names, bound ones included."""
    out = set()

    def go(g):
        if g[0] in S.ATOMS:
            out.update(S.variables(S.thaw(g[1])))
        elif g[0] in S.QUANTS:
            out.add(g[1])
            for e in g[2:4]:
                if e is not None:
                    out.update(S.variables(S.thaw(e)))
            go(g[4])
        else:
            for h in g[1:]:
                if type(h) is tuple:
                    go(h)
    go(f)
    return out


def canonical(proof, keep=()):
    """The proof with step ids s1, s2, ... in order and the prover's fresh names (t1, q3, ...) renamed u1x, u2x, ...
    by first appearance, so proofs of the same structure have the same skeleton."""
    ids = {st['id']: f's{i+1}' for i, st in enumerate(proof['steps'])}
    names = {}

    def nm(x):
        if x in keep or not FRESH.match(x) and not re.match(r'u[0-9]+x$', x):
            return x
        if x not in names:
            names[x] = f'u{len(names)+1}x'
        return names[x]

    def poly_text(t):
        p = polynomial(t)
        if p is None or t in ids or re.match(r'h[0-9]+$', t):
            return ids.get(t, t)
        q = {}
        for m, c in p.items():
            q[tuple(sorted((nm(x), k) for x, k in m))] = c
        return S.show_poly(q)

    def go(x, key=None):
        if key == 'id':
            return ids[x]
        if key == 'from':
            return [ids[r] for r in x]
        if key == 'by':
            return x
        if type(x) is str:
            return poly_text(x)
        if type(x) is list:
            return [go(y) for y in x]
        if type(x) is dict:
            return {k: go(v, k) for k, v in x.items()}
        return x
    return dict(kind='steps/v1', steps=[go(st) for st in proof['steps']])


def split(proof):
    """(skeleton, slots): the proof with each polynomial's coefficients taken out, in order."""
    slots = []

    def go(x, key=None):
        if key in ('id', 'by', 'from'):
            return x
        if type(x) is str:
            p = polynomial(x)
            if p is None:
                return ('lit', x)
            rows = []
            for m, c in sorted(p.items()):
                slots.append(c)
                rows.append(m)
            return ('poly', tuple(rows))
        if type(x) is list:
            return ('list', tuple(go(y) for y in x))
        if type(x) is dict:
            return ('dict', tuple((k, go(v, k)) for k, v in sorted(x.items())))
        return ('lit', x)
    skeleton = ('list', tuple(go(st) for st in proof['steps']))
    return skeleton, slots


def build(skeleton, values):
    """(proof, holes): the proof a skeleton writes with these slot values. A slot with no value (None) makes its step
    a hole: holes[id] is the set of the step's fields with an unknown slot ('given', 'show', 'use')."""
    it = iter(values)
    holes = {}

    def go(node, where):
        kind, body = node
        if kind == 'lit':
            return body
        if kind == 'poly':
            p, unknown = {}, False
            for m in body:
                v = next(it)
                if v is None:
                    unknown = True
                elif v:
                    p[m] = v
            if unknown:
                where.add(True)
            return S.show_poly(p)
        if kind == 'list':
            return [go(y, where) for y in body]
        return {k: go(v, where) for k, v in body}
    steps = []
    for st in skeleton[1]:
        row = {}
        sid = dict(st[1]).get('id')
        for k, v in st[1]:
            if k in ('id', 'by', 'from'):
                row[k] = list(v) if k == 'from' else v
                continue
            where = set()
            row[k] = go(v, where)
            if where:
                holes.setdefault(sid, set()).add(k)
        steps.append(row)
    return dict(kind='steps/v1', steps=steps), holes


# ---------------------------------------------------------------- fitting slots in the claim's numbers

def features(consts, kind):
    if kind == 'constant':
        return [Fraction(1)]
    t, i = kind[0], kind[1] if len(kind) > 1 else None
    if t == 'linear':
        return [Fraction(1), consts[i]]
    if t == 'square':
        return [Fraction(1), consts[i], consts[i]**2]
    if t == 'inverse':
        return [Fraction(1), 1/consts[i]] if consts[i] else None
    return [Fraction(1)]+list(consts)


def kinds(n):
    out = ['constant']+[('linear', i) for i in range(n)]+[('inverse', i) for i in range(n)]
    out += [('square', i) for i in range(n)]+[('all',)]
    return out[:KINDS_PER_SLOT]


def fit_slot(rows, ys, consts, guess=True):
    """The slot's value at the new numbers by the simplest rule that fits every row with a row to spare, or None.
    With guess, a rule with exactly as many parameters as rows is tried last: it always fits, so it is only a guess,
    and the boundary's check is what tests it."""
    if all(y == ys[0] for y in ys) and len(ys) >= 2:
        return ys[0], False
    for spare in ((1, 0) if guess else (1,)):
        for kind in kinds(len(consts)):
            X = [features(cs, kind) for cs in rows]
            f = features(consts, kind)
            if f is None or any(x is None for x in X) or len(rows) < len(f)+spare:
                continue
            sol = P.solve_exact(X, ys)
            if sol is not None:
                return sum(a*b for a, b in zip(sol, f)), spare == 0
    return None, False


class Templates:
    """Templates by the claim's shape: {shape key: [{'skeleton': text, 'rows': [[constants], [slots]]}]}."""

    def __init__(self, data=None):
        self.data = {k: [dict(skeleton=t['skeleton'], rows=[[list(map(Fraction, cs)), list(map(Fraction, vs))]
                                                             for cs, vs in t['rows']],
                              tries=int(t.get('tries', 0)), wins=int(t.get('wins', 0)))
                         for t in ts] for k, ts in (data or {}).items()}
        self.added = []

    @staticmethod
    def key(term, params=None):
        goal = S.translate(term, params or {})
        key, consts, _ = P.shape(goal, sorted(S.free(goal)))
        return key, consts

    def learn(self, term, proof, params=None):
        """Add a checked proof as a row; True when it joined a template that already had rows."""
        key, consts = self.key(term, params)
        skel, slots = split(canonical(proof, names_of(S.translate(term, params or {}))))
        text = json.dumps(skel)
        ts = self.data.setdefault(key, [])
        t = next((t for t in ts if t['skeleton'] == text), None)
        joined = t is not None
        if t is None:
            t = dict(skeleton=text, rows=[])
            ts.append(t)
        if all(cs != consts for cs, _ in t['rows']):
            t['rows'].append([consts, slots])
            del t['rows'][:-MAX_ROWS]
            self.added.append((key, text, consts, slots))
        ts.sort(key=lambda t: -len(t['rows']))
        del ts[6:]
        return joined

    def instantiate(self, term, params=None):
        """[(proof, holes, guessed)] for each template of this shape with at least two rows, most rows first: guessed
        maps steps to the fields holding a guessed slot (one fitted with no row to spare), as holes does for holes."""
        key, consts = self.key(term, params)
        out = []
        for t in self.data.get(key, []):
            if len(t['rows']) < 2:
                continue
            rows = [cs for cs, _ in t['rows']]
            fits = [fit_slot(rows, [vs[j] for _, vs in t['rows']], consts) for j in range(len(t['rows'][0][1]))]
            skeleton = tuple_of(json.loads(t['skeleton']))
            proof, holes = build(skeleton, [v for v, _ in fits])
            _, guessed = build(skeleton, [None if g else v for v, g in fits])
            for sid in holes:
                guessed.pop(sid, None) if guessed.get(sid) == holes[sid] else None
            prepare(proof, holes, S.translate(term, params or {}))
            local(skeleton, t['rows'], proof, holes, guessed)
            out.append((proof, holes, guessed, t['skeleton']))
        # Templates whose proofs have checked go first: (wins + 1) / (tries + 2), then rows.
        record = {t['skeleton']: t for t in self.data.get(key, [])}
        out.sort(key=lambda c: (-(record[c[3]].get('wins', 0)+1)/(record[c[3]].get('tries', 0)+2),
                                -len(record[c[3]]['rows'])))
        return out

    def feedback(self, term, tried, params=None):
        """Record which templates' proofs checked as written: tried is [(skeleton text, checked)]."""
        key, _ = self.key(term, params)
        record = {t['skeleton']: t for t in self.data.get(key, [])}
        for text, ok in tried:
            if text in record:
                record[text]['tries'] = record[text].get('tries', 0)+1
                record[text]['wins'] = record[text].get('wins', 0)+int(ok)

    def export(self):
        return {k: [dict(skeleton=t['skeleton'], rows=[[list(map(str, cs)), list(map(str, vs))] for cs, vs in t['rows']],
                         tries=t.get('tries', 0), wins=t.get('wins', 0))
                    for t in ts] for k, ts in self.data.items()}


def layout(skeleton):
    """For each step, the slot positions of its statement (given and show) and of its justification (use)."""
    out, at = [], 0

    def count(node):
        kind, body = node
        if kind == 'poly':
            return len(body)
        if kind == 'list':
            return sum(count(y) for y in body)
        if kind == 'dict':
            return sum(count(v) for _, v in body)
        return 0
    for st in skeleton[1]:
        row = {}
        for k, v in st[1]:
            if k in ('id', 'by', 'from'):
                continue
            n = count(v)
            row[k] = (at, at+n)
            at += n
        out.append(row)
    return out


def local(skeleton, rows, proof, holes, guessed):
    """Refit the justification of steps whose fit failed or was a guess, from the step's own statement instead of
    the claim's numbers: a multiplier or a square is often a simple function of the inequality it proves, which the
    claim's statement fixes once statements are derived top-down."""
    lay = layout(skeleton)
    for i, st in enumerate(proof['steps']):
        sid = st['id']
        if 'use' not in lay[i] or not ('use' in holes.get(sid, set()) or 'use' in guessed.get(sid, set())):
            continue
        if holes.get(sid, set()) & {'given', 'show'}:
            continue
        spans = [lay[i][k] for k in ('given', 'show') if k in lay[i]]
        node = skeleton[1][i]
        mini = dict(given=st.get('given', []), show=st['show'])
        skel_mini, now = split(dict(steps=[mini]))
        want = ('list', (('dict', tuple((k, v) for k, v in node[1] if k in ('given', 'show'))),))
        if skel_mini != want:
            continue                      # the derived statement has other monomials: no common features
        feats = [[vs[j] for a, b in spans for j in range(a, b)] for _, vs in rows]
        a, b = lay[i]['use']
        got, guess = [], False
        for j in range(a, b):
            v, g = fit_slot(feats, [vs[j] for _, vs in rows], now)
            if v is None:
                break
            got.append(v)
            guess |= g
        else:
            if guess and 'use' in guessed.get(sid, set()) and 'use' not in holes.get(sid, set()):
                continue                  # a guess for a guess: keep the claim-level one
            values = now+got
            built, _ = build(('list', (node,)), values)
            st['use'] = built['steps'][0]['use']
            for d in (holes, guessed):
                if sid in d:
                    d[sid] -= {'use'}
                    if not d[sid]:
                        del d[sid]
            if guess:
                guessed.setdefault(sid, set()).add('use')


def tuple_of(x):
    """JSON lists back to the tuples a skeleton is made of."""
    if type(x) is list:
        return tuple(tuple_of(y) for y in x)
    return x


# ---------------------------------------------------------------- repair by step

def statement(step):
    """(hypotheses, conclusion) of a step, or None when its text is not a well-formed statement."""
    try:
        return [S.formula(g) for g in step.get('given', [])], S.formula(step['show'])
    except Exception:
        return None


def consumers(steps, sid):
    return [st['id'] for st in steps if sid in st.get('from', [])]


def collect(steps):
    """Only the steps the last one depends on, in order."""
    need = {steps[-1]['id']}
    for st in reversed(steps):
        if st['id'] in need:
            need.update(st.get('from', []))
    return [st for st in steps if st['id'] in need]


class Repairer:
    """Proves single steps with the prover's search and splices them into a proof."""

    def __init__(self, work, allocator=None, library=None, seed=0, lemmas=None):
        self.left = work
        self.allocator, self.library, self.seed, self.lemmas = allocator, library, seed, lemmas
        self.rounds = 0
        self.spent = 0
        self.failed = set()

    def reprove(self, steps, sid):
        """Steps with step sid proved anew by search, or None (the statement is unknown, false, or out of reach)."""
        i = next((k for k, st in enumerate(steps) if st['id'] == sid), None)
        if i is None:
            return None
        seq = statement(steps[i])
        if seq is None or self.left <= 0:
            return None
        self.rounds += 1
        budget = max(1, self.left//4) if self.left > 4000 else self.left
        p = P.Prover(allocator=self.allocator, rng=__import__('random').Random(self.seed+self.rounds), work=budget)
        p.library = self.library
        p.lemmas = self.lemmas
        p.b.fresh_count = 1000*self.rounds
        given, phi = seq
        try:
            last = p.prove(given, phi)
        except P.Fail:
            return None
        finally:
            used = budget-max(0, p.work)
            self.left -= used
            self.spent += used
        tag = f'r{self.rounds}_'
        ren = {st['id']: (sid if st['id'] == last else tag+st['id']) for st in p.b.out}
        new = []
        for st in p.b.out:
            row = dict(st, id=ren[st['id']])
            if 'from' in st:
                row['from'] = [ren[r] for r in st['from']]
            if 'use' in st:
                row['use'] = P.rename_refs(st['use'], ren)
            new.append(row)
        # The new proof of sid must end at sid's position; drop steps after `last` the search left behind.
        cut = next(k for k, st in enumerate(new) if st['id'] == sid)
        out = steps[:i]+new[:cut+1]+steps[i+1:]
        return collect(out)


def unknown(holes, sid):
    """Whether the step's statement has an unknown slot."""
    return bool(holes.get(sid, set()) & {'given', 'show'})


def premises(G, phi, rule, refs, use, steps_by_id):
    """[(ref, hypotheses, statement)] that the kernel's rule asks of its premises, where they follow from the
    step's own statement; refs whose statements are not determined are left out."""
    m = S.Meter(10**8)
    out = []
    try:
        if rule == 'and' and phi[0] == 'and' and len(refs) == 2:
            out = [(refs[0], G, phi[1]), (refs[1], G, phi[2])]
        elif rule in ('or_left', 'or_right') and phi[0] == 'or' and len(refs) == 1:
            out = [(refs[0], G, phi[1] if rule == 'or_left' else phi[2])]
        elif rule == 'intro' and phi[0] == 'implies' and len(refs) == 1:
            out = [(refs[0], G+[phi[1]], phi[2])]
        elif rule == 'not_intro' and phi[0] == 'not' and len(refs) == 1:
            out = [(refs[0], G+[phi[1]], ('false',))]
        elif rule == 'generalize' and phi[0] == 'forall' and len(refs) == 1:
            x, lo, hi, body = phi[1:]
            out = [(refs[0], G+S.bounds(x, lo, hi), body)]
        elif rule == 'witness' and phi[0] == 'exists' and refs and type(use.get('term')) is str:
            t = S.parse(use['term'])
            x, lo, hi, body = phi[1:]
            fs = [S.subst(body, x, t, m)]+[S.subst(b, x, t, m) for b in S.bounds(x, lo, hi)]
            out = [(r, G, f) for r, f in zip(refs, fs)]
        elif rule == 'substitute' and len(refs) == 1 and type(use.get('var')) is str:
            x, t = use['var'], S.parse(use.get('term', ''))
            moved = [g for g in (S.subst(g, x, t, m) for g in G) if g != ('eq', ())]
            out = [(refs[0], moved, S.subst(phi, x, t, m))]
        elif rule == 'residues' and type(use.get('k')) is int and len(refs) == use['k']:
            p, k, q = S.parse(use.get('poly', '')), use['k'], use.get('name')
            out = [(ref, G+[S.atom('eq', S.add(S.add(p, {((q, 1),): Fraction(k)}, -1), S.const(r), -1))], phi)
                   for r, ref in enumerate(refs)]
        elif rule == 'lemma' and len(refs) == 2 and refs[0] in steps_by_id:
            first = statement(steps_by_id[refs[0]])
            if first is not None:
                out = [(refs[1], G+[first[1]], phi)]
    except Exception:
        return []
    return out


def derive(steps, holes):
    """Write each premise's statement from its consumer's, top-down, where the rule determines it: the claim's own
    numbers then reach every such step, and fitted statements are only needed where nothing determines them."""
    by_id = {st['id']: st for st in steps}
    uses = {}
    for st in steps:
        for r in st.get('from', []):
            uses[r] = uses.get(r, 0)+1
    for st in reversed(steps):
        if unknown(holes, st['id']):
            continue
        seq = statement(st)
        if seq is None:
            continue
        for ref, G, phi in premises(seq[0], seq[1], st['by'], st.get('from', []), st.get('use', {}), by_id):
            if ref in by_id and uses.get(ref) == 1:
                by_id[ref]['given'] = [S.text(g) for g in G]
                by_id[ref]['show'] = S.text(phi)
                if ref in holes:
                    holes[ref] -= {'given', 'show'}
                    if not holes[ref]:
                        del holes[ref]
    return steps


def prepare(proof, holes, goal):
    """The template's proof made to end at this claim (or its negation)."""
    steps = proof['steps']
    last = steps[-1]
    negated = type(last.get('show')) is list and last['show'][:1] == ['not']
    last['given'], last['show'] = [], S.text(('not', goal) if negated else goal)
    if last['id'] in holes:
        holes[last['id']] -= {'given', 'show'}
        if not holes[last['id']]:
            del holes[last['id']]
    return derive(steps, holes)


def above(steps, sid, holes):
    """The nearest step at or above sid whose statement is known, or None."""
    target = sid
    while target is not None:
        st = next((x for x in steps if x['id'] == target), None)
        if st is not None and not unknown(holes, target) and statement(st) is not None:
            return target
        up = consumers(steps, target)
        target = up[0] if up else None
    return None


def climb(fixer, steps, target, holes, events, label, height):
    """Prove target again; when that fails (its statement may be false), the nearest known step above it, at most
    `height` steps up. Steps whose statement already failed are not tried again."""
    for _ in range(height+1):
        if target is None:
            return None
        key = repr(statement(next(st for st in steps if st['id'] == target)))
        if key not in fixer.failed:
            got = fixer.reprove(steps, target)
            events.append((label, target, got is not None))
            if got is not None:
                return got
            fixer.failed.add(key)
        up = consumers(steps, target)
        target = above(steps, up[0], holes) if up else None
    return None


def replay(term, templates, check, work, params=None, allocator=None, library=None, repair=True, rounds=8,
           seed=0, candidates=3, height=6, lemmas=None):
    """Prove a claim from its templates. check(proof) is the boundary's report.

    Each template's proof is checked once; one that checks is the answer. Otherwise, with repair, holes and rejected
    steps are proved again by search, keeping the steps that checked. The cheapest repairs go first: every candidate
    is repaired at the failing step itself, then up to one step above it, and so on, up to `height`. Each search for
    one step may use a quarter of the work left. Returns a dict with the checked proof (or None), its value, the work
    and checks spent, and the events."""
    params = params or {}
    goal = S.translate(term, params)
    out = dict(proof=None, value=None, work=0, checks=0, events=[], source=None)

    def accept(steps, r, source):
        out.update(proof=canonical(dict(kind='steps/v1', steps=steps), names_of(goal)), value=r['value'],
                   source=source)
        return out
    states = []
    out['tried'] = []
    for proof, holes, guessed, text in templates.instantiate(term, params)[:candidates]:
        steps = proof['steps']
        out['work'] += sum(len(json.dumps(st)) for st in steps)//40+1      # writing the proof: about one unit a slot
        if holes:
            # A known hole would only be rejected: it goes straight to repair, with no check spent.
            out['tried'].append((text, False))
            states.append(dict(steps=steps, holes=holes, r=None, checks=0, proved=-1, guessed=guessed))
            continue
        r = check(dict(kind='steps/v1', steps=steps))
        out['checks'] += 1
        out['tried'].append((text, bool(r.get('ok'))))
        if r.get('ok'):
            return accept(steps, r, 'template')
        out['events'].append(('rejected', r.get('step'), r.get('rule'), str(r.get('why'))[:80], len(holes)))
        proved = r.get('proved', [])
        states.append(dict(steps=steps, holes=holes, r=r, checks=1, guessed=guessed,
                           proved=proved if type(proved) is int else len(proved)))
    if not repair or not states:
        return out
    states.sort(key=lambda t: -t['proved'])
    fixer = Repairer(work-out['work'], allocator, library, seed, lemmas)

    def advance(st, h):
        """'ok', 'stuck' (no repair within height h) or 'dead' (out of checks or nothing left to repair)."""
        while True:
            steps, holes = st['steps'], st['holes']
            order = [x['id'] for x in steps]
            live = [x for x in holes if x in order]
            if live:
                sid = max(live, key=order.index)
                got = climb(fixer, steps, above(steps, sid, holes), holes, out['events'], 'fill', h)
                if got is None:
                    return 'stuck'
                kept = {x['id'] for x in got}
                st['steps'], st['holes'], st['r'] = got, {k: v for k, v in holes.items() if k in kept and k != sid}, None
                continue
            if st['r'] is None:
                if st['checks'] >= rounds:
                    return 'dead'
                r = check(dict(kind='steps/v1', steps=steps))
                out['checks'] += 1
                st['checks'] += 1
                if r.get('ok'):
                    accept(steps, r, 'repaired')
                    return 'ok'
                out['events'].append(('rejected', r.get('step'), r.get('rule'), str(r.get('why'))[:80]))
                st['r'] = r
            r = st['r']
            sid = r.get('step')
            if sid is None or sid not in order:
                return 'dead'
            # A rejected step whose justification was guessed casts doubt on every step of the same rule whose
            # justification was guessed: they are proved again too, before the next check.
            g = st['guessed']
            if 'use' in g.get(sid, set()):
                rule = next(x['by'] for x in steps if x['id'] == sid)
                for x in steps:
                    if x['id'] != sid and x['by'] == rule and 'use' in g.get(x['id'], set()):
                        st['holes'][x['id']] = {'use'}
                        g.pop(x['id'])
                g.pop(sid)
            if r.get('witness') is not None:        # the statement is false here: the error is above it
                up = consumers(steps, sid)
                sid = up[0] if up else None
            got = climb(fixer, steps, above(steps, sid, {}) if sid is not None else None, {}, out['events'],
                        'repair', h)
            if got is None:
                return 'stuck'
            st['steps'], st['r'] = got, None
    for h in range(height+1):
        for st in states:
            if st.get('dead'):
                continue
            got = advance(st, h)
            if got == 'ok':
                out['work'] += fixer.spent
                return out
            if got == 'dead':
                st['dead'] = True
        if fixer.left <= 0:
            break
    out['work'] += fixer.spent
    return out


KEYS = 60
SKELETON_TEXT = 400_000


def check_store(d):
    """Validate stored templates: at most KEYS shapes, 6 templates a shape, MAX_ROWS rows, bounded skeletons."""
    if type(d) is not dict or len(d) > KEYS:
        raise ValueError('invalid proof templates')
    for k, ts in d.items():
        if type(k) is not str or len(k) > 4000 or type(ts) is not list or len(ts) > 6:
            raise ValueError('invalid proof templates')
        for t in ts:
            if type(t) is not dict or set(t) - {'skeleton', 'rows', 'tries', 'wins'}:
                raise ValueError('invalid proof templates')
            if type(t['skeleton']) is not str or len(t['skeleton']) > SKELETON_TEXT:
                raise ValueError('invalid proof templates')
            json.loads(t['skeleton'])
            if type(t['rows']) is not list or len(t['rows']) > MAX_ROWS:
                raise ValueError('invalid proof templates')
            for cs, vs in t['rows']:
                [Fraction(x) for x in cs]
                [Fraction(x) for x in vs]
            if type(t.get('tries', 0)) is not int or type(t.get('wins', 0)) is not int:
                raise ValueError('invalid proof templates')


def trim(templates):
    """Keep the stored shapes within KEYS, dropping the oldest."""
    for k in list(templates.data)[:-KEYS]:
        del templates.data[k]
    for ts in templates.data.values():
        ts[:] = [t for t in ts if len(t['skeleton']) <= SKELETON_TEXT]
