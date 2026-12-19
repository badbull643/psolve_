"""Run Part B requests through CP103 arms and grade with CP86's independent interpreter."""
import json, sys, time
from pathlib import Path
REPO = Path(__import__('os').environ.get('PSOLVER_CP103', '../PSolver')).resolve(); HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(REPO))
from psolver import Workspace          # noqa: E402  (sets up engine import paths)
from full_engine import FullEngine     # noqa: E402
from panel import scalar               # CP86/integrated/panel.py, bottom-up interpreter, no engine calls

def grade_integer(p, t):
    if p is None:
        return 'miss'
    try:
        if t['type'] == 'recurrence':
            seq = t['seq']; out = seq[:3]
            for i in range(3, 41):
                out.append(scalar(p, (i, *reversed(out[-3:]))))
            return 'ok' if out == seq else 'wrong'
        return 'ok' if all(scalar(p, tuple(x)) == y for x, y in t['points']) else 'wrong'
    except OverflowError:
        return 'overflow'

def run(arm):
    reqs = json.load(open(HERE / 'partb_requests.json')); hidden = json.load(open(HERE / 'partb_hidden.json'))
    n = len(reqs)
    w = {'fifo': lambda: Workspace(numeric='fifo', learning='off'),
         'both': lambda: Workspace(numeric='both', learning='off'),
         'predictive': lambda: Workspace(learning='predictive', horizon=n),
         'full': lambda: FullEngine(horizon=n)}[arm]()
    rows = []; start = time.perf_counter()
    for b in range(0, n, 12):
        ids = {w.enqueue(reqs[i]): i for i in range(b, min(b + 12, n))}
        while w.queue:
            e = w.step()
            if e['parent'] is not None or e['status'] in ('waiting', 'continue'):
                continue
            i = ids[e['id']]; t = hidden[i]['target']; s = e['status']
            if e['kind'] == 'integer':
                prog = None if s == 'miss' else w.journal[-1].args[-1].args[-1]
                g = grade_integer(prog, t)
            elif e['kind'] == 'sequence':
                g = ('ok' if list(e['answer']) == t['next'] else 'wrong') if s == 'conjecture' else 'miss'
            rows.append(dict(i=i, family=hidden[i]['family'], name=hidden[i]['name'], status=s, grade=g,
                             work=e['metrics'].get('work', 0) + e['metrics'].get('reflection_work', 0)))
    rows.sort(key=lambda r: r['i'])
    res = dict(arm=arm, seconds=round(time.perf_counter() - start, 2), rows=rows)
    if arm == 'full':
        rep = w.report(); res['adopted'] = rep['adopted']; res['extra'] = rep['extra']; res['interventions'] = rep['interventions']
    (HERE / 'runs' / f'partb_{arm}.json').write_text(json.dumps(res, indent=1))
    from collections import Counter
    print(arm, res['seconds'], 's', dict(Counter(r['grade'] for r in rows)), flush=True)

if __name__ == '__main__':
    for a in sys.argv[1:]:
        run(a)
