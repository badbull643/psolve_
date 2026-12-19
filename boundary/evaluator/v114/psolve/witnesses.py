"""V114 · witnesses as objects the engine reasons over (the V76 thesis: a failure witness names the next construction).

A witness is a typed object: a kind, its data, where it came from. Witnesses are emitted by the stages that observe
them; they are no longer just report lines.

Reasoning happens in three steps.
1. **Obligations from witnesses.** Each obligation names the witness kinds it requires (one or several: combining
   witnesses is how the engine reasons across them), what must be constructed, and the exact test a construction has
   to pass. The table OBLIGATIONS is definitional (declared): it says what a witness of each kind asks for.
2. **Constructions are compositions of verbs** that try to meet an obligation, each with its own exact test.
   Learned links are tried first.
3. **Links are learned, not written.** Every attempt is recorded in the library as a link (witness kinds → obligation
   → construction) with successes and failures, and later runs order constructions by those records. Links whose
   constructions succeed for different witness kinds are compared (anti-unified) into a general link that applies to
   both. The V113 hand-written rules are now initial links whose weights are learned like any other.
"""
import time

# what a witness of each kind asks for (declared core). requires: witness kinds that must all be present.
OBLIGATIONS = [
    dict(name='explain the product structure', requires=['product structure'],
         statement='find a class z of positions such that each prime exponent is a sum over the classes of z (multiplicative law)',
         constructions=['group positions by a key, then fit exponents over the classes', 'describe each exponent sequence']),
    dict(name='get more sizes cheaply', requires=['product structure', 'cost blow-up'],
         statement='find a cheaper exact counter (a separator to decide first, or residual classes) and predict the next size within budget',
         constructions=['separator classes from the interaction graph, decided first', 'residual classes (interface)']),
    dict(name='find a separator', requires=['near split'],
         statement='find a class of constraints which, decided first, makes the rest split and the count cheaper (measured)',
         constructions=['separator classes from the interaction graph, decided first']),
    dict(name='describe the sequence another way', requires=['no description'],
         statement='find a transform, inverse or combination under which a relation fits and predicts held-out terms',
         constructions=['describe each exponent sequence', 'inverse description', 'conjecture from named sequences']),
    dict(name='refine the summary', requires=['insufficient information'],
         statement='find a second quantity that separates the objects in the conflicting fibres (the pair must be sufficient)',
         constructions=['refine the summary on its conflicting fibres']),
    dict(name='exploit the symmetry', requires=['symmetry'],
         statement='search orbit unions under subgroups; an exhaustive family gives a certified family optimum',
         constructions=['orbit languages under subgroups']),
    dict(name='settle the rivals', requires=['rival disagreement'],
         statement='compute the small case that splits the rival explanations most evenly',
         constructions=['compute the most even splitting case']),
]

def _same(a, b):
    try: return a == b
    except Exception: return False

class Registry:
    def __init__(self, library, problem):
        self.ws = []; self.library = library; self.problem = problem; self.done = set()
    def emit(self, kind, data=None, origin=''):
        data = data or {}
        old = [w for w in self.ws if w['kind'] == kind]
        if any(_same(w['data'], data) for w in old): return
        # new data for a kind already seen (for example more exact counts): the witness is replaced, and obligations
        # that require it are opened again, so constructions can be retried with the stronger witness
        self.ws = [w for w in self.ws if w['kind'] != kind]
        self.ws.append(dict(kind=kind, data=data, origin=origin, time=time.time()))
        for o in OBLIGATIONS:
            if kind in o['requires']: self.done.discard(o['name'])
    def kinds(self): return {w['kind'] for w in self.ws}
    def get(self, kind): return [w for w in self.ws if w['kind'] == kind]
    def open_obligations(self):
        ks = self.kinds()
        return [o for o in OBLIGATIONS if set(o['requires']) <= ks and o['name'] not in self.done]

    # ------------------------------------------------------------ learned links
    def _link(self, kinds, obligation, construction):
        key = (tuple(sorted(kinds)), obligation, construction)
        for e in self.library:
            if e.get('level') == 'witness-link' and (tuple(e['witness_kinds']), e['obligation'], e['construction']) == key: return e
        e = dict(level='witness-link', origin='learned witness links', witness_kinds=list(key[0]), obligation=obligation,
                 construction=construction, successes=0, failures=0, problems=[])
        self.library.append(e); return e
    def ranked_constructions(self, ob):
        """Constructions for an obligation, ordered by the learned record (successes + 1) / (attempts + 2)."""
        def rate(c):
            e = self._link(ob['requires'], ob['name'], c)
            return (e['successes'] + 1) / (e['successes'] + e['failures'] + 2)
        return sorted(ob['constructions'], key=lambda c: -rate(c))
    def record(self, ob, construction, ok):
        e = self._link(ob['requires'], ob['name'], construction)
        e['successes' if ok else 'failures'] += 1
        if self.problem not in e['problems']: e['problems'].append(self.problem)
        self.generalise()
    def generalise(self):
        """Links whose construction succeeded under different witness kinds are anti-unified into a general link:
        the construction is offered for any of those kinds (its 'requires' is the common part, or 'any of')."""
        good = [e for e in self.library if e.get('level') == 'witness-link' and e['successes'] > 0]
        by_c = {}
        for e in good: by_c.setdefault(e['construction'], []).append(e)
        for c, es in by_c.items():
            kinds = sorted({tuple(e['witness_kinds']) for e in es})
            if len(kinds) < 2: continue
            common = sorted(set.intersection(*[set(k) for k in kinds]))
            g = next((x for x in self.library if x.get('level') == 'general-link' and x['construction'] == c), None)
            if g is None:
                g = dict(level='general-link', origin='anti-unified witness links', construction=c, applies_to=[list(k) for k in kinds],
                         common_kinds=common); self.library.append(g)
            else: g['applies_to'] = [list(k) for k in kinds]; g['common_kinds'] = common
    def general_offers(self):
        """Constructions offered by general links for the witness kinds present (transfer across witness kinds)."""
        ks = self.kinds(); out = []
        for g in self.library:
            if g.get('level') == 'general-link' and any(set(a) <= ks for a in g['applies_to']): out.append(g['construction'])
        return out
    def report(self):
        lines = []
        for w in self.ws: lines.append(f'Witness [{w["kind"]}] from {w["origin"]}: ' + ', '.join(f'{k}={str(v)[:60]}' for k, v in w['data'].items()))
        return lines
