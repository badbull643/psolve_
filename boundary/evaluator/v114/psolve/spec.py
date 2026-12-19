"""Load and check an encoding (the single problem format).

An encoding is a Python file defining:
  PARAMS   dict of every constant in the statement, by name
  KIND     'count' | 'max' | 'min' | 'exists' | 'all' | 'sum' | 'value'
  OBJECTS(**PARAMS)       -> a typed space (from psolve.spaces), not needed for KIND 'value'
  ok(x, **PARAMS)         -> bool, the condition as stated (default: always true)
  score(x, **PARAMS)      -> number, for 'max' / 'min' (default: x itself)
  value(**PARAMS)         -> the answer, for KIND 'value' (a direct literal computation)
  OUTSIDE = 'reason'      optional: the translator could not write the problem literally in this format
"""
import os, sys
if hasattr(sys, 'set_int_max_str_digits'): sys.set_int_max_str_digits(0)   # literal encodings may print huge integers
from .spaces import VOCABULARY, Space
from . import terms as TM

KINDS = ('count', 'max', 'min', 'exists', 'all', 'sum', 'value', 'forall')

class Spec:
    def __init__(self, path):
        self.path = path; self.text = open(path, encoding='utf-8').read()
        g = dict(VOCABULARY); g['__name__'] = 'encoding'
        if 'PROBLEM' in self.text: g.update(TM.VOCABULARY)      # a term encoding (V105 format)
        exec(compile(self.text, path, 'exec'), g)
        self.g = g
        self.term = g.get('PROBLEM') if isinstance(g.get('PROBLEM'), TM.Node) else None
        if self.term is not None: self._from_term(g)
        if self.term is not None: return
        self.outside = g.get('OUTSIDE')
        self.params = dict(g.get('PARAMS', {}))
        self.kind = g.get('KIND')
        self.objects = g.get('OBJECTS'); self.ok = g.get('ok'); self.score = g.get('score'); self.value = g.get('value')
        self.name = os.path.splitext(os.path.basename(path))[0]

    def _from_term(self, g):
        """Compile a problem term into the interface the solver stages use, keeping the term for reading."""
        t = self.term; self.outside = g.get('OUTSIDE'); self.params = dict(g.get('PARAMS', {}))
        self.name = os.path.splitext(os.path.basename(self.path))[0]
        self.value = self.objects = self.ok = self.score = None
        if t.op in TM.PROBLEM_KINDS:
            self.kind = TM.PROBLEM_KINDS[t.op]
            self.var_name = t.args[0].args[0]; self.domain_term = t.args[1]
            dom = TM.fast(t.args[1]); self.notes = []
            def objects(**P):
                S = dom(P)
                if getattr(S, 'finite', True) or self.cond_term is None: return S
                from .narrow import narrow          # bound propagation: finite ranges implied by the condition
                try: r = narrow(self, P, S)
                except Exception: r = None
                if r is None: return S
                note = f'bound propagation: the condition limits the unknowns to {r[1]}'
                if note not in self.notes: self.notes.append(note)
                return r[0]
            self.objects = objects
            if t.op in ('count', 'exists', 'forall', 'setof'): cond = t.args[2]; sc = None
            else: sc, cond = t.args[2], t.args[3]
            self.cond_term, self.score_term = cond, sc
            c = TM.fast(cond); vn = self.var_name
            self.ok = lambda x, **P: c(dict(P, **{vn: x}))
            if sc is not None and sc.op == 'var' and sc.args[0] == vn: sc = None      # the score is the object itself
            self.score_term = sc
            if sc is not None:
                s_ = TM.fast(sc); self.score = lambda x, **P: s_(dict(P, **{vn: x}))
        else:
            self.kind = 'value'; self.cond_term = self.score_term = None
            f = TM.fast(t); self.value = lambda **P: f(P)

    def problems(self):
        """Return a list of format errors (empty if the encoding is usable)."""
        if self.outside: return []
        e = []
        if self.kind not in KINDS: e.append(f'KIND must be one of {KINDS}')
        if self.kind == 'value':
            if not callable(self.value): e.append("KIND 'value' needs value(**PARAMS)")
        else:
            if not callable(self.objects): e.append('OBJECTS(**PARAMS) must be defined')
        return e

    def space(self, P):
        S = self.objects(**P)
        if not isinstance(S, Space): raise TypeError('OBJECTS must return a space built with the typed constructors')
        return S
    def holds(self, x, P): return True if self.ok is None else bool(self.ok(x, **P))
    def val(self, x, P): return x if self.score is None else self.score(x, **P)
    def numeric_params(self): return [k for k, v in self.params.items() if isinstance(v, int) and not isinstance(v, bool)]
