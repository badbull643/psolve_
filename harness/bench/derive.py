"""Deriving closed forms from ground-up definitions. See PROTOCOL_DERIVE.md.

Each task is a question (a count or a total over a range). It is described from the ground up (engine/genesis/
defs.py): naturals as Z and S, arithmetic as equations, the question's binder as a new definition. The engine then
conjectures closed forms by evaluation and proves one by its moves on definitions (engine/genesis/induct.py). A task
is solved only when the boundary's independent checker (boundary/induction.py) replays the proof, and the proved
statement also agrees with Python's own arithmetic on the question.

Arms:
  explored   lemmas found by theory exploration before any task (a learning cost, counted apart), and lemmas
             speculated during tasks, kept from task to task
  carried    no exploration; lemmas speculated during tasks, kept from task to task
  fresh      no exploration; lemmas speculated during a task are dropped after it
  bare       no exploration, no speculation: definitions and induction alone
  blackbox   no definitions: the genesis enumerator (B2 instructions, add and mul supplied) on examples of the
             question's value, as in the earlier stage-1 work; whatever it finds is checked at more values only

    python3 harness/bench/derive.py --out harness/bench/derive.json
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT/'engine'))
sys.path.insert(0, str(ROOT))
from genesis import defs as D, induct as I, fast, b3          # noqa: E402
from boundary import induction as K                           # noqa: E402

FILES = ['engine/genesis/defs.py', 'engine/genesis/induct.py', 'boundary/induction.py', 'harness/bench/derive.py']

# Tasks 1-9 were used while building the prover (development). Tasks 10-20 were written down before any of them
# was run (test).
DEV = [
    'count(x, integers(1, N), x % a == 0)',
    'total(x, integers(1, n), 2 * x)',
    'total(x, integers(0, n - 1), 2 * x + 1)',
    'total(x, integers(1, n), x)',
    'total(x, integers(0, n - 1), 2 ** x)',
    'total(x, integers(1, n), x * (x + 1))',
    'total(x, integers(1, n), x * x)',
    'count(x, integers(0, N - 1), x % 2 == 0)',
    'total(x, integers(1, n), x * x * x)',
]
TEST = [
    'total(x, integers(1, n), a)',
    'total(x, integers(1, n), a * x + b)',
    'total(x, integers(0, n - 1), 3 ** x)',
    'count(x, integers(1, N), x % 2 == 0)',
    'count(x, integers(1, N), True)',
    'total(x, integers(1, n), x * a + x)',
    'total(x, integers(0, n - 1), 2 * x + 2)',
    'total(x, integers(1, n), x * 2 ** x)',
    'total(x, integers(0, n - 1), a ** x)',
    'total(x, integers(0, n - 1), x * x)',
    'count(x, integers(1, N), x % 3 == 0)',
]
TASKS = DEV+TEST
ARMS = ['explored', 'carried', 'fresh', 'bare', 'blackbox']
CANDIDATES = 6                  # closed forms tried per task, smallest first
WORK = 1_500_000                # rewrite steps per task
BLACKBOX_SECONDS = 10           # per task


def fingerprint():
    h = sha256()
    for f in FILES:
        h.update((ROOT/f).read_bytes())
    return h.hexdigest()[:16]


def reference(text, env):
    """The question's value by Python's arithmetic, read directly from its text."""
    def count(_x, dom, pred):
        return sum(1 for _ in dom if pred)

    import ast
    tree = ast.parse(text, mode='eval').body
    x = tree.args[0].id
    lo, hi = tree.args[1].args
    lo = eval(compile(ast.Expression(lo), '', 'eval'), {}, dict(env))
    hi = eval(compile(ast.Expression(hi), '', 'eval'), {}, dict(env))
    body = compile(ast.Expression(tree.args[2]), '', 'eval')
    vals = [eval(body, {}, {**env, x: k}) for k in range(lo, hi+1)]
    if tree.func.id == 'count':
        return sum(1 for v in vals if v)
    return sum(vals)


def envs_for(params, big=False):
    top = 30 if big else 12
    out = []
    for n in range(0, top+1):
        for a in range(1, 5):
            for b in range(0, 3):
                e = {}
                for i, p in enumerate(params):
                    e[p] = n if i == 0 else (a if i == 1 else b)
                out.append(e)
    uniq = []
    for e in out:
        if e not in uniq:
            uniq.append(e)
    return uniq


def agrees(text, th, lhs, rhs, c, d, params):
    """The proved statement c * T + d = rhs, read with Python's arithmetic, at many values."""
    ev = th.evaluator()
    for e in envs_for(params, big=True):
        try:
            if c*reference(text, e)+d != ev(rhs, e):
                return False
        except D.Big:
            continue
    return True


def run_task(text, base, prover):
    t0 = time.time()
    term, th, params = D.translate(text, base)
    p = prover.child(th, max_work=WORK)
    w0 = len(p.lemmas)
    cands = I.closed_forms(th, term, params)
    out = dict(task=text, params=params, candidates=len(cands), tried=[], solved=False)
    for c, d, lhs, rhs in cands[:CANDIDATES]:
        cert = p.prove(lhs, rhs)
        stmt = f'{D.show(lhs)} = {D.show(rhs)}'
        if cert is None:
            out['tried'].append(stmt)
            continue
        ok, why = K.check(th.signature(), th.definitions(), p.library(), ((lhs, rhs), cert))
        good = ok and agrees(text, th, lhs, rhs, c, d, params)
        out['tried'].append(stmt+('' if good else f' (proof rejected: {why})'))
        if good:
            out.update(solved=True, statement=stmt, closed_form=(c == 1 and d == 0))
            break
    out['work'] = p.work
    out['seconds'] = round(time.time()-t0, 2)
    out['lemmas_made'] = len(p.lemmas)-w0
    return out, p


def blackbox(text):
    t0 = time.time()
    _, _, params = D.translate(text, base_theory())
    ex = [(tuple(e[p] for p in params), reference(text, e)) for e in envs_for(params)[:40]]
    ex = [(i, v) for i, v in ex if i[0] <= 8][:16]
    out = dict(task=text, solved=False)
    prog, cost, work, log = fast.enumerate_(ex, max_cost=10, budget=400_000_000, timeout=BLACKBOX_SECONDS)
    out['seconds'] = round(time.time()-t0, 2)
    if prog is None:
        out['result'] = 'nothing found' if 'time' not in str(log) else 'out of time'
        return out
    bad = 0
    for e in envs_for(params, big=True):
        try:
            v = b3.run(prog, tuple(e[p] for p in params), b3.Meter(2_000_000))
        except b3.Undefined:
            v = None
        bad += v != reference(text, e)
    out.update(program=b3.show(prog), wrong_at_more_values=bad, solved=False,
               result='fits the examples; not proved' if not bad else 'fits the examples, wrong elsewhere')
    return out


BASE = 'equations'               # 'b': arithmetic compiled from B3 programs over B objects (genesis/bkernel.py)


def base_theory():
    if BASE == 'b':
        from genesis import bkernel
        return bkernel.theory()
    return D.Theory()


def run_arm(arm, log):
    th = base_theory()
    t0 = time.time()
    explore = None
    prover = I.Prover(th, step_limit=20_000, max_work=WORK, speculate=arm != 'bare')
    if arm == 'explored':
        rec = I.explore(prover)
        ok, why = K.check_lemmas(th.signature(), th.definitions(), prover.library())
        explore = dict(seconds=round(time.time()-t0, 2), work=prover.work, lemmas=len(prover.lemmas),
                       active=len(prover.lemmas)-len(prover.inactive), checked=ok, unproved=len(rec['unproved']))
    results = []
    for text in TASKS:
        if arm == 'blackbox':
            r = blackbox(text)
        else:
            r, p = run_task(text, th, prover)
            if arm in ('explored', 'carried'):
                prover = p                                      # keep what was learned
                prover.th = th
        log(f'{arm:9s} {"ok " if r["solved"] else "-- "} {text:45s} {r.get("statement", r.get("result", ""))}')
        results.append(r)
    return dict(arm=arm, exploration=explore, results=results, seconds=round(time.time()-t0, 2))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--out', default=str(ROOT/'harness'/'bench'/'derive.json'))
    ap.add_argument('--arms', default=','.join(ARMS))
    ap.add_argument('--base', default='equations', choices=['equations', 'b'])
    a = ap.parse_args()
    global BASE
    BASE = a.base
    out = dict(fingerprint=fingerprint(), base=BASE, tasks=TASKS, dev=len(DEV), arms=[])
    for arm in a.arms.split(','):
        out['arms'].append(run_arm(arm, print))
    Path(a.out).write_text(json.dumps(out, indent=1))
    print()
    print(f'{"arm":10s} {"dev":>5s} {"test":>5s} {"seconds":>8s}')
    for r in out['arms']:
        dev = sum(x['solved'] for x in r['results'][:len(DEV)])
        test = sum(x['solved'] for x in r['results'][len(DEV):])
        print(f'{r["arm"]:10s} {dev:>3d}/{len(DEV)} {test:>3d}/{len(TEST)} {r["seconds"]:>8.1f}')


if __name__ == '__main__':
    main()
