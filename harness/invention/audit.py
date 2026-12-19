"""Check the published records, actual executable DAGs and independent answers."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import json

import run_trial as trial
from references import answers
import entry
import invention

HERE = Path(__file__).resolve().parent / 'results'
check = trial.check


def load(filename):
    return json.loads((HERE / (filename+'.json')).read_text())


def audit():
    trial.validate()
    receipts = load('receipts')
    check(receipts['runtime']==trial.fingerprint(), 'wrong runtime')
    for filename, expected in receipts['files'].items():
        check(sha256((HERE/filename).read_bytes()).hexdigest()==expected, filename)
    predictions, replay, transfers = load('predictions'), load('replay'), load('transfer')
    check((len(predictions), len(replay), len(transfers)) == (36, 41, 5), 'incomplete trial')
    scores = load('scores')
    refs = answers()
    refs['quadratic'] = sum((2*x+5)*(3*x-1) for x in range(-77,21038))
    refs['cubic'] = sum(x*x*x+x for x in range(-77,21038))
    cases = [(arm,k,k) for arm in trial.ARMS for k in trial.KEYS]
    cases += [('transfer',k.split('_')[0],k) for k in
              ['quadratic_cold','quadratic_warm','cubic_cold','cubic_warm','14_warm']]
    tasks = {}
    for (arm,k,label), r, g in zip(cases, predictions+transfers, replay):
        check(r['record']==g['record']==k and r['task_digest']==g['task_digest'], label)
        check(tasks.setdefault(k, r['task_digest'])==r['task_digest'], 'task changed')
        check(r['boundary']['submissions']==0, 'early submission')
        for row in (r,g):
            check(row['arm']=='strict' and row['budget']==trial.BUDGET and
                  row['state']['digest']==trial.state.load(trial.STATE).digest and
                  row['boundary']['paid']==0 and sum(row['ledger'].values())==row['paid']<=trial.BUDGET,
                  'budget or state')
            check(all(t['status']!='error' for t in row['routes']), 'route error')
        check(scores[arm][label]==trial.summary(r,g,refs[k]), 'score changed')
        if arm=='baseline':
            check('invention' not in r, 'baseline changed')
            continue
        t = r['routes'][0]
        e = t['evidence']
        observed = dict(g['routes'][0])
        if 'check' in t:
            observed['check'] = t['check']
        check(t['name']=='invention' and t==observed, 'operation changed')
        check(sum(e['ledger'].values())+e['probe_work']==t['paid'], 'route ledger')
        check(e['failure']['attempts'], 'missing probe')
        if arm=='withheld':
            check(t['status']!='candidate' and scores[arm][k]['operation']==scores['enabled'][k]['operation'],
                  'wrong withheld operation')
        if t['status']=='candidate':
            check(any(o['accepted'] for o in e['operations']), 'no invented program')
        for op in e['operations']:
            if op['accepted']:
                a = entry.O.Arena(entry.U.Meter(100000))
                tree = a.unpack(op['program'])
                check(invention.digest(a.pack(tree))==op['id'] and entry.O.show(tree)==op['expression'],
                      'DAG mismatch')
    for name, group in scores.items():
        print(name, dict(Counter(s['status'] for s in group.values())))


if __name__ == '__main__':
    audit()
