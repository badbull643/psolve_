"""The engine state: every choice the engine makes that isn't fixed by the boundary, held as B objects
(BASELINE B9, part 1).

A state is a B record

    state/engine(name, parent-digest, origin, entries[, knowledge])
    state/entry(symbol name, B expression, inputs seq)

Each entry is an expression over named inputs, built only from the approved instruction set (add sub mul div
eq ne lt le and or not, plus if) and constants. Some entries are plain constants, some are choices among
symbols. The engine evaluates an entry with its own metered interpreter (own_cases.Run), so later steps can
rewrite entries as programs, not just tune numbers.

The optional knowledge part holds what the engine has learned from its own experience (engine/knowledge.py).

States are saved as packed B data with a SHA-256 digest. Every report and run records the digest of the state
it used, and every state records its parent, so the history of changes is a chain.

state/seed.json is the starting state: exactly the constants the code used before this module, declared as
supplied (origin 'seed').
"""
import hashlib
import json
from fractions import Fraction
from pathlib import Path

from psolve import base_objects as O
from psolve import universal_discovery as U

HERE = Path(__file__).resolve().parent
SEED_PATH = HERE / 'state' / 'seed.json'
ALLOWED = {'term/const', 'term/var', 'term/add', 'term/sub', 'term/mul', 'term/div', 'term/eq', 'term/ne',
           'term/lt', 'term/le', 'term/and', 'term/or', 'term/not', 'term/if', 'state/symbol', 'state/seq'}


class InvalidState(ValueError):
    pass


# ------------------------------------------------------------------------------------------------ building

def _const(a, v):
    return a.call('term/const', a.datum(v))


def _var(a, name):
    return a.call('term/var', a.datum(name))


def seed_entries(a):
    """The seed: the values small_cases.py, own_cases.py and entry.py used as constants before B9."""
    c, v = (lambda x: _const(a, x)), (lambda n: _var(a, n))
    sym = lambda s: a.call('state/symbol', a.datum(s))
    E = []

    def entry(name, expr, *inputs):
        E.append(a.call('state/entry', a.symbol(name), expr, a.seq(*(a.datum(i) for i in inputs))))

    # routing
    entry('route_order', a.call('state/seq', sym('cp70-hypersection'), sym('small-cases')))
    # small-cases route
    entry('sc_eligible', a.call('term/le', c(3), v('stated')), 'stated')                # vary constants >= 3
    entry('sc_constant_key', a.call('term/sub', c(0), v('stated')), 'stated', 'index')  # largest stated first
    entry('sc_constant_share', a.call('term/if', a.call('term/eq', v('remaining'), c(1)), v('left'),
                                      a.call('term/div', v('left'), c(2))), 'left', 'remaining')
    entry('sc_experiment_share', a.call('term/div', v('share'), c(4)), 'share')
    entry('sc_experiment_cap', a.call('term/div', v('remaining'), c(2)), 'remaining')
    entry('sc_first_value', c(1))
    entry('sc_max_points', c(12))
    entry('sc_min_points', c(8))
    entry('sc_holdout', c(2))
    entry('sc_min_nonzero', c(4))
    entry('sc_min_share', c(5000))
    entry('sc_learner_step_cap', c(4_000_000))
    # own counter
    entry('oc_and_order', sym('as-written'))           # or 'right-first'
    entry('oc_subsets_order', sym('by-size'))          # or 'by-inclusion'
    return E


def make(a, name, entries, parent='', origin='seed', knowledge=None):
    args = [a.datum(name), a.datum(parent), a.datum(origin), a.seq(*entries)]
    if knowledge is not None:                         # learned knowledge, as canonical JSON text
        args.append(a.datum(json.dumps(knowledge, sort_keys=True, separators=(',', ':'))))
    return a.call('state/engine', *args)


# ------------------------------------------------------------------------------------------------ the state

class State:
    def __init__(self, packed):
        self.packed = packed
        self.digest = hashlib.sha256(json.dumps(packed, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
        self._a = O.Arena(U.Meter(10 ** 9))
        root = self._a.unpack(packed)
        if root.op != 'state/engine' or len(root.args) not in (4, 5):
            raise InvalidState('expected state/engine(name, parent, origin, entries[, knowledge])')
        self._knowledge = root.args[4].atom if len(root.args) == 5 else None
        self.name, self.parent, self.origin = (root.args[i].atom for i in range(3))
        self.entries = {}
        for e in root.args[3].args:
            if e.op != 'state/entry' or len(e.args) != 3:
                raise InvalidState('expected state/entry(name, expression, inputs)')
            name = e.args[0].atom
            inputs = tuple(x.atom for x in e.args[2].args)
            _check(e.args[1], set(inputs))
            if name in self.entries:
                raise InvalidState('duplicate entry ' + name)
            self.entries[name] = (e.args[1], inputs)
        self.root = root

    # values ---------------------------------------------------------------------------------------
    def value(self, name, **inputs):
        """Evaluate an entry with the engine's own interpreter. Returns an int, bool, symbol or list."""
        import own_cases
        expr, need = self.entries[name]
        if set(inputs) != set(need):
            raise InvalidState(f'{name} needs inputs {need}, got {sorted(inputs)}')
        return _eval(expr, inputs, own_cases)

    def integer(self, name, **inputs):
        x = self.value(name, **inputs)
        if isinstance(x, Fraction):
            x = x.numerator // x.denominator                 # budgets and counts are whole units
        if type(x) is not int:
            raise InvalidState(f'{name} is not a number')
        return x

    def knowledge(self):
        """What the engine has learned (the small-cases learner's library and priorities), or None."""
        return json.loads(self._knowledge) if self._knowledge is not None else None

    def derive(self, name, origin, replace, knowledge=None, add=None):
        """A new state whose parent is this one. replace maps entry names to functions a -> B expression or
        (a, old expression) -> B expression (a is the new arena), or to plain ints, bools or symbol strings.
        Unmentioned entries are copied. knowledge replaces the learned knowledge; None keeps the parent's.
        add introduces new entries: name -> (value or function a -> B expression, inputs tuple)."""
        a = O.Arena(U.Meter(10 ** 9))
        root = a.unpack(self.packed)
        entries = []
        for e in root.args[3].args:
            key = e.args[0].atom
            if key in replace:
                r = replace[key]
                if callable(r):
                    import inspect
                    required = [q for q in inspect.signature(r).parameters.values()
                                if q.default is q.empty and q.kind in (q.POSITIONAL_ONLY, q.POSITIONAL_OR_KEYWORD)]
                    expr = r(a, e.args[1]) if len(required) >= 2 else r(a)
                else:
                    expr = a.call('state/symbol', a.datum(r)) if isinstance(r, str) else _const(a, r)
                e = a.call('state/entry', e.args[0], expr, e.args[2])
            entries.append(e)
        for key, (r, inputs) in sorted((add or {}).items()):
            if key in self.entries:
                raise InvalidState('entry already exists: ' + key)
            expr = r(a) if callable(r) else (a.call('state/symbol', a.datum(r)) if isinstance(r, str) else _const(a, r))
            entries.append(a.call('state/entry', a.symbol(key), expr, a.seq(*(a.datum(i) for i in inputs))))
        unknown = set(replace) - set(self.entries)
        if unknown:
            raise InvalidState('no such entries: ' + ', '.join(sorted(unknown)))
        k = knowledge if knowledge is not None else self.knowledge()
        return State(a.pack(make(a, name, entries, parent=self.digest, origin=origin, knowledge=k)))

    def summary(self):
        return dict(name=self.name, digest=self.digest, parent=self.parent, origin=self.origin)

    # saving ---------------------------------------------------------------------------------------
    def save(self, path):
        Path(path).write_text(json.dumps(dict(format='psolve/state-v1', digest=self.digest, packed=self.packed),
                                         sort_keys=True, indent=None) + '\n')


def load(path=SEED_PATH):
    data = json.loads(Path(path).read_text())
    if data.get('format') != 'psolve/state-v1':
        raise InvalidState('unknown state format')
    s = State(data['packed'])
    if s.digest != data['digest']:
        raise InvalidState('state digest mismatch')
    return s


def seed():
    a = O.Arena(U.Meter(10 ** 9))
    return State(a.pack(make(a, 'seed', seed_entries(a))))


# ------------------------------------------------------------------------------------------------ helpers

def _check(t, inputs):
    if t.kind != 'apply' or t.op not in ALLOWED:
        raise InvalidState('operation not allowed in a state entry: ' + str(getattr(t, 'op', t)))
    if t.op == 'term/var' and t.args[0].atom not in inputs:
        raise InvalidState('unbound input ' + str(t.args[0].atom))
    if t.op in ('term/const', 'term/var', 'state/symbol'):
        return
    for c in t.args:
        _check(c, inputs)


def _eval(t, env, own_cases):
    if t.op == 'state/symbol':
        return t.args[0].atom
    if t.op == 'state/seq':
        return [_eval(c, env, own_cases) for c in t.args]
    return own_cases.Run(U.Meter(10 ** 6)).value(t, env)


if __name__ == '__main__':
    s = seed()
    SEED_PATH.parent.mkdir(exist_ok=True)
    s.save(SEED_PATH)
    print('seed state', s.digest)
