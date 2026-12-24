"""Inventing definitions from failed proofs. See PROTOCOL_INVENT.md.

Tasks are closed-form questions (as in derive.py) and statements L == R, all described from the ground up. The
theory and the lemma library are kept from task to task, in a fixed order. A task is solved only when the
boundary's checker replays the proof (definitions, invented ones included, then every lemma, then the goal) and the
statement agrees with Python's arithmetic.

Arms:
  control    exploration first, then the prover with cases on naturals and speculation; no invention
  invent     the same, with definitions invented from obstructions (engine/genesis/invent.py)
  isolated   invention, but the theory and library are reset to the explored state before every task

    python3 harness/bench/invent.py --out harness/bench/invent.json
"""
import argparse
import ast
from hashlib import sha256
import json
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT/'engine'))
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT/'harness'/'bench'))
from genesis import defs as D, induct as I, invent as V      # noqa: E402
from boundary import induction as K                         # noqa: E402
import derive                                               # noqa: E402

FILES = ['engine/genesis/defs.py', 'engine/genesis/induct.py', 'engine/genesis/invent.py', 'boundary/induction.py',
         'harness/bench/derive.py', 'harness/bench/invent.py']

OLD = derive.TASKS                     # the derivation benchmark's 20, as a check that nothing is lost
DEV = [                                # used while building invention
    'total(x, integers(0, n - 1), x % 2)',
    'total(x, integers(1, n), x % 2)',
    'count(x, integers(1, N), x % 2 == 1)',
    '(n % 2) * (n % 2) == n % 2',
    '(n % 2 + 1) // 2 == n % 2',
    '(n % a) % a == n % a',
    '(n % a) // a == 0',
    '(n % 3) // 3 == 0',
    '(n % 2) // 2 == 0',
    '(n % 2 == 2) == False',
]
TEST = [                               # written before any was run
    'count(x, integers(0, N - 1), x % 2 == 1)',
    '(n % 2) * (n % 2) * (n % 2) == n % 2',
    '(n % 3 + 3) // 3 == 1',
    '(n % 4) // 4 == 0',
    '(n % 2 + n % 2) // 2 == n % 2',
    '(n % (a + 1)) // (a + 1) == 0',
    '(n % (a + 1) + a + 1) // (a + 1) == 1',
    'count(x, integers(1, N), x % 3 == 1)',
    'total(x, integers(0, n - 1), x % 2 + 1)',
    '(n % 2 == 3) == False',
    '(n % 5) // 5 == 0',
    '((n % 2) * (n % 2) + n % 2) // 2 == n % 2',
]
TASKS = OLD+DEV+TEST
ARMS = ['control', 'invent', 'isolated']
WORK = 300_000
SECONDS = 60                           # per task
CANDIDATES = 4


def fingerprint():
    h = sha256()
    for f in FILES:
        h.update((ROOT/f).read_bytes())
    return h.hexdigest()[:16]


def is_statement(text):
    return not text.startswith(('count(', 'total('))


def statement_holds(text, params):
    for e in derive.envs_for(params, big=True):
        v = eval(compile(ast.parse(text, mode='eval'), '', 'eval'), {}, dict(e))
        if v is not True:
            return False
    return True


def run_task(k, text, prover):
    t0 = time.time()
    base = prover.th
    pre = f't{k}_'
    out = dict(task=text, solved=False, tried=[])
    if is_statement(text):
        l, r, th, params = D.translate_statement(text, base, prefix=pre)
        goals = [(1, 0, l, r)]
    else:
        term, th, params = D.translate(text, base, prefix=pre)
        goals = I.closed_forms(th, term, params)[:CANDIDATES]
    p = prover.child(th, max_work=WORK)
    n0 = len(p.lemmas)
    k0 = len(p.record['kept']) if hasattr(p, 'record') else 0
    for c, d, lhs, rhs in goals:
        p.deadline = time.time()+SECONDS/len(goals)            # each candidate its own share
        p.max_work = p.work+WORK//len(goals)
        cert = p.prove(lhs, rhs)
        stmt = f'{D.show(lhs)} = {D.show(rhs)}'
        if cert is None:
            out['tried'].append(stmt)
            continue
        ok, why = K.check(p.th.signature(), p.th.definitions(), p.library(), ((lhs, rhs), cert))
        good = ok and (statement_holds(text, params) if is_statement(text)
                       else derive.agrees(text, p.th, lhs, rhs, c, d, params))
        out['tried'].append(stmt+('' if good else f' (rejected: {why})'))
        if good:
            out.update(solved=True, statement=stmt)
            break
    out['seconds'] = round(time.time()-t0, 2)
    out['work'] = p.work
    out['lemmas_made'] = len(p.lemmas)-n0
    if hasattr(p, 'record'):
        out['invented'] = [e for e in p.record['kept'][k0:]]
        out['obstructions'] = p.record['obstructions']
        out['proposed'] = len(p.record['proposed'])
        out['rejections'] = [dict(predicate=e['predicate'], why=e['rejected']) for e in p.record['rejected']]
    return out, p


def run_arm(arm, log, explored):
    lemmas, certs, inactive, th0 = explored
    t0 = time.time()

    def fresh():
        th = th0.copy()
        p = V.Inventor(th, lemmas, invent=arm != 'control', step_limit=20_000, max_work=WORK)
        p.certs, p.inactive = list(certs), set(inactive)
        return p
    prover = fresh()
    results = []
    for k, text in enumerate(TASKS):
        if arm == 'isolated':
            prover = fresh()
        r, p = run_task(k, text, prover)
        prover = p                                   # theory and library kept (reset next time if isolated)
        log(f'{arm:8s} {"ok " if r["solved"] else "-- "} {text:45s} {r.get("statement", "")}'
            f'{"  [invented: "+"; ".join(e["predicate"] for e in r.get("invented", []))+"]" if r.get("invented") else ""}')
        results.append(r)
    invented = {n: dict(definition=V.describe(prover.th, n), table=recognise(prover.th, n))
                for n in prover.th.order if V.invented(n)}
    return dict(arm=arm, results=results, seconds=round(time.time()-t0, 2), invented=invented,
                proposals=sum(r.get('proposed', 0) for r in results),
                kept=sum(len(r.get('invented', [])) for r in results),
                rejected=sum(len(r.get('rejections', [])) for r in results),
                obstructions=sum(r.get('obstructions', 0) for r in results))


FAMILIAR = {
    'x < y': lambda x, y: x < y, 'x <= y': lambda x, y: x <= y, 'x > y': lambda x, y: x > y,
    'x >= y': lambda x, y: x >= y, 'x != y': lambda x, y: x != y, 'x == y': lambda x, y: x == y,
}


def recognise(th, name):
    """After the run, for the write-up only: which familiar relation the invented predicate is, at small values."""
    t = V.table(th, name, top=8)
    keys = list(t)
    if isinstance(keys[0], tuple):
        for label, f in FAMILIAR.items():
            if all(t[k] == f(*k) for k in keys):
                return label
        return 'other'
    for k in range(1, 8):
        if all(t[i] == (i < k) for i in keys):
            return f'x < {k}'
    if all(t[i] == (i == 0) for i in keys):
        return 'x == 0'
    return 'other'


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--out', default=str(ROOT/'harness'/'bench'/'invent.json'))
    ap.add_argument('--arms', default=','.join(ARMS))
    a = ap.parse_args()
    t0 = time.time()
    th = D.Theory()
    ex = I.Prover(th, step_limit=20_000)
    rec = I.explore(ex)
    explored = (list(ex.lemmas), list(ex.certs), set(ex.inactive), th)
    out = dict(fingerprint=fingerprint(), tasks=TASKS, split=dict(old=len(OLD), dev=len(DEV), test=len(TEST)),
               exploration=dict(seconds=round(time.time()-t0, 2), lemmas=len(ex.lemmas), unproved=len(rec['unproved'])),
               arms=[])
    for arm in a.arms.split(','):
        out['arms'].append(run_arm(arm, lambda s: print(s, flush=True), explored))
        Path(a.out).write_text(json.dumps(out, indent=1, default=str))
    print()
    print(f'{"arm":9s} {"old":>6s} {"dev":>6s} {"test":>6s} {"kept":>6s} {"rejected":>9s} {"seconds":>8s}')
    for r in out['arms']:
        res = r['results']
        o = sum(x['solved'] for x in res[:len(OLD)])
        d = sum(x['solved'] for x in res[len(OLD):len(OLD)+len(DEV)])
        t = sum(x['solved'] for x in res[len(OLD)+len(DEV):])
        print(f'{r["arm"]:9s} {o:>3d}/{len(OLD)} {d:>3d}/{len(DEV)} {t:>3d}/{len(TEST)} {r["kept"]:>6d} '
              f'{r["rejected"]:>9d} {r["seconds"]:>8.1f}')
    for r in out['arms']:
        for n, info in r['invented'].items():
            print(f'  {r["arm"]}: {n}: {info["definition"]}   (afterwards recognised as: {info["table"]})')


if __name__ == '__main__':
    main()
