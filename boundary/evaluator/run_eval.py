"""Hidden evaluator. Runs in its own process with PYTHONPATH set to boundary/evaluator/v114 only.

Reads one JSON request on stdin: {"encoding": <V114 encoding text>, "params": {...}, "work_cap": int}.
Writes one JSON result on stdout: {"status": "done" | "incomplete" | "too_costly" | "error", "value": ..., "work": int}.

Work is counted deterministically: one unit for every domain element any binder visits, every outer object,
and every condition check. When the count passes work_cap the evaluation stops with "too_costly", so the same
request always gives the same result and the same charge, whatever the machine speed.

The evaluator itself is V114's (copied unchanged into v114/psolve); only the counting is added, here.
"""
import json
import os
import sys
import tempfile
from fractions import Fraction

from psolve import terms as T

STATE = {'work': 0, 'cap': None}


class TooCostly(Exception):
    pass


def charge(n=1):
    STATE['work'] += n
    if STATE['cap'] is not None and STATE['work'] > STATE['cap']:
        raise TooCostly()


def counting_iterate(D):
    for x in iter(D):
        charge()
        yield x


T.iterate = counting_iterate          # compiled terms look this name up at call time

from psolve import unbsearch as _U    # noqa: E402
_unbounded = _U.unbounded


def counting_unbounded(q, D, pred, B, env):
    # each step of an unbounded inner search is charged
    return _unbounded(q, D, lambda x: (charge(), pred(x))[1], B, env)


_U.unbounded = counting_unbounded     # _make imports this name when it compiles a term

from psolve import evaluate as E      # noqa: E402
from psolve.spec import Spec          # noqa: E402


class Counted:
    """Wrap the outer search space so every object drawn from it is charged."""
    def __init__(self, S):
        self._S = S

    def __iter__(self):
        for x in self._S:
            charge()
            yield x

    def __len__(self):
        return len(self._S)

    def __getattr__(self, k):
        return getattr(self._S, k)


def norm(v):
    if isinstance(v, bool):
        return v
    if isinstance(v, Fraction):
        return int(v) if v.denominator == 1 else [v.numerator, v.denominator]
    if isinstance(v, (frozenset, set)):
        return sorted((norm(x) for x in v), key=repr)
    if isinstance(v, (list, tuple)):
        return [norm(x) for x in v]
    if isinstance(v, (int, str)) or v is None:
        return v
    return repr(v)


def main():
    req = json.load(sys.stdin)
    STATE['cap'] = int(req['work_cap'])
    with tempfile.TemporaryDirectory() as td:
        path = os.path.join(td, 'problem.py')
        with open(path, 'w') as f:
            f.write(req['encoding'])
        out = {}
        try:
            spec = Spec(path)
            space, holds = spec.space, spec.holds
            spec.space = lambda P: Counted(space(P))
            spec.holds = lambda x, P: (charge(), holds(x, P))[1]
            msgs = []
            # Progress messages carry a copy of everything found so far. Only the last one is used, so keep only that:
            # storing them all took gigabytes on ranges of a few million.
            E._work(spec, dict(req['params']), lambda msg: msgs.append(msg) if msg[0] == 'done' else None)
            done = [m for tag, m in msgs if tag == 'done']
            if done:
                out = dict(status='done' if done[-1].get('exhausted', True) else 'incomplete',
                           value=norm(done[-1].get('value')))
            else:
                out = dict(status='incomplete')
        except TooCostly:
            out = dict(status='too_costly')
        except Exception as e:  # an invalid instance, for example a domain the constants make empty or negative
            out = dict(status='error', error=type(e).__name__)
    out['work'] = min(STATE['work'], STATE['cap'])
    sys.stdout.write(json.dumps(out))


if __name__ == '__main__':
    main()
