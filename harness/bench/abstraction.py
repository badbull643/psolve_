"""Abstraction across inventions, on the B nucleus. See PROTOCOL_ABSTRACT.md.

A curriculum (the 22 bound tasks of invent.py, in order) is followed by 10 held-out tasks written before any run.
The theory and lemma library are kept from task to task. A task is solved only when the boundary's checker replays
the whole proof and the statement agrees with Python's arithmetic.

Arms:
  nolearn    invention, strengthened induction and hypothesis-free steps; a solved statement is not kept
  invent     the same, and a statement that passed the checker joins the library
  abstract   the same, and after each task engine/genesis/abstract.py looks for one definition standing for
             several inventions; its lemmas are checked before they are kept

The library each arm ends with is saved as a B wire (engine/genesis/bwire.py).

    python3 harness/bench/abstraction.py --out harness/bench/abstraction.json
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
sys.path.insert(0, str(ROOT/'harness'/'bench'))
from genesis import defs as D, induct as I, invent as V, abstract as A, bwire as W   # noqa: E402
from boundary import induction as K                                                # noqa: E402
import derive                                                                      # noqa: E402
import invent as INV                                                               # noqa: E402

FILES = ['engine/genesis/defs.py', 'engine/genesis/induct.py', 'engine/genesis/invent.py',
         'engine/genesis/abstract.py', 'engine/genesis/bwire.py', 'boundary/induction.py',
         'harness/bench/abstraction.py']
CURRICULUM = INV.DEV+INV.TEST
HELD = [                               # written before any run, all checked true with Python
    '(n % 6) // 6 == 0',
    '(n % 7 + 7) // 7 == 1',
    '(n % 8) // 8 == 0',
    '(n % 5 + 5) // 5 == 1',
    '(n % (a + 2)) // (a + 2) == 0',
    '(n % 4 == 4) == False',
    '(n % 6 == 7) == False',
    '(n % 4 + n % 4) // 8 == 0',
    '(n % 3) * (n % 3) // 9 == 0',
    'count(x, integers(1, N), x % 4 == 0)',
]
TASKS = CURRICULUM+HELD
ARMS = ['nolearn', 'invent', 'abstract']
WORK, SECONDS, CANDIDATES = 300_000, 60, 4


def fingerprint():
    h = sha256()
    for f in FILES:
        h.update((ROOT/f).read_bytes())
    return h.hexdigest()[:16]


def run_task(k, text, prover, learn):
    t0 = time.time()
    pre = f't{k}_'
    out = dict(task=text, solved=False, tried=[])
    statement = INV.is_statement(text)
    if statement:
        l, r, th, params = D.translate_statement(text, prover.th, prefix=pre)
        goals = [(1, 0, l, r)]
    else:
        term, th, params = D.translate(text, prover.th, prefix=pre)
        goals = I.closed_forms(th, term, params)[:CANDIDATES]
    p = prover.child(th, max_work=WORK)
    n0 = len(p.lemmas)
    for c, d, lhs, rhs in goals:
        p.deadline = time.time()+SECONDS/len(goals)
        p.max_work = p.work+WORK//len(goals)
        cert = p.prove(lhs, rhs)
        stmt = f'{D.show(lhs)} = {D.show(rhs)}'
        if cert is None:
            out['tried'].append(stmt)
            continue
        ok, why = K.check(p.th.signature(), p.th.definitions(), p.library(), ((lhs, rhs), cert))
        good = ok and (INV.statement_holds(text, params) if statement
                       else derive.agrees(text, p.th, lhs, rhs, c, d, params))
        out['tried'].append(stmt+('' if good else f' (rejected: {why})'))
        if good:
            out.update(solved=True, statement=stmt)
            if learn and statement:
                p.add_lemma(lhs, rhs, cert)          # learned only after the boundary's check passed
                out['learned'] = stmt
            break
    out['seconds'] = round(time.time()-t0, 2)
    out['lemmas_made'] = len(p.lemmas)-n0
    out['invented'] = [e for e in p.record['kept']]
    out['rejections'] = [dict(predicate=e['predicate'], why=e['rejected']) for e in p.record['rejected']]
    return out, p


def run_arm(arm, log, explored):
    lemmas, certs, inactive, th0 = explored
    t0 = time.time()
    p = V.Inventor(th0.copy(), lemmas, invent=True, step_limit=20_000, max_work=WORK)
    p.certs, p.inactive = list(certs), set(inactive)
    p.strong = p.plain = True
    results, abstractions = [], []
    for k, text in enumerate(TASKS):
        r, p = run_task(k, text, p, learn=arm != 'nolearn')
        if arm == 'abstract':
            ta = time.time()
            n0 = (len(p.lemmas), len(p.certs), list(p.th.order), len(p.abstractions))
            p.deadline = time.time()+SECONDS
            p.max_work = p.work+WORK
            rec = A.abstract(p)
            if rec is not None:
                ok, why = K.check_lemmas(p.th.signature(), p.th.definitions(), p.library())
                if why:                              # the checker has the last word on what is kept
                    del p.lemmas[n0[0]:]
                    del p.certs[n0[1]:]
                    for nm in [nm for nm in p.th.order if nm not in n0[2]]:
                        p.th.undefine(nm)
                    del p.abstractions[n0[3]:]
                    p.refresh()
                    rec = dict(rec, rejected=why)
                abstractions.append(dict(after=k, seconds=round(time.time()-ta, 2), **rec))
                log(f'  abstraction after task {k}: {rec["definition"]}  members {rec["members"]}  '
                    f'family lemma: {rec["general"]}')
        log(f'{arm:8s} {"ok " if r["solved"] else "-- "} {"held" if k >= len(CURRICULUM) else "curr"} {text:42s} '
            f'{r.get("statement", "")[:60]}'
            f'{"  [invented: "+"; ".join(e["predicate"][:40] for e in r["invented"])+"]" if r["invented"] else ""}')
        results.append(r)
    path = ROOT/'harness'/'bench'/f'abstraction_{arm}.bwire.json'
    W.save(path, p.th, p.lemmas, p.certs, p.inactive)
    invented = {n: dict(definition=V.describe(p.th, n), table=INV.recognise(p.th, n))
                for n in p.th.order if V.invented(n)}
    return dict(arm=arm, results=results, abstractions=abstractions, invented=invented,
                seconds=round(time.time()-t0, 2), library=str(path.relative_to(ROOT)), lemmas=len(p.lemmas))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--out', default=str(ROOT/'harness'/'bench'/'abstraction.json'))
    ap.add_argument('--arms', default=','.join(ARMS))
    a = ap.parse_args()
    t0 = time.time()
    th = D.Theory()
    ex = I.Prover(th, step_limit=20_000)
    I.explore(ex)
    explored = (list(ex.lemmas), list(ex.certs), set(ex.inactive), th)
    out = dict(fingerprint=fingerprint(), tasks=TASKS, split=dict(curriculum=len(CURRICULUM), held=len(HELD)),
               exploration_seconds=round(time.time()-t0, 2), arms=[])
    for arm in a.arms.split(','):
        out['arms'].append(run_arm(arm, lambda s: print(s, flush=True), explored))
        Path(a.out).write_text(json.dumps(out, indent=1, default=str))
    print()
    nc = len(CURRICULUM)
    print(f'{"arm":9s} {"curriculum":>11s} {"held-out":>9s} {"abstractions":>13s} {"seconds":>8s}')
    for r in out['arms']:
        c = sum(x['solved'] for x in r['results'][:nc])
        h = sum(x['solved'] for x in r['results'][nc:])
        print(f'{r["arm"]:9s} {c:>7d}/{nc} {h:>6d}/{len(HELD)} {len(r["abstractions"]):>13d} {r["seconds"]:>8.1f}')


if __name__ == '__main__':
    main()
