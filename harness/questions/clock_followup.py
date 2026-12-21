"""Exploratory replication after the original ranking learned an identity order."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import random
import subprocess
import sys
import time

sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from harness.questions import clock_compare as base
from questions import clock, graph
from psolve.universal_discovery import Meter, Exhausted

ARMS = (*clock.ARMS,'auto')
FIRST = 'd254bf158222a90e0a4bde833d405a6b739aeb11a83a46247373573461ad2249'


def fingerprint():
    names = [Path(__file__),Path(__file__).with_name('CLOCK_FOLLOWUP.md'),
             base.ROOT/'engine/questions/graph.py']
    return sha256(base.fingerprint().encode()+b''.join(p.read_bytes() for p in names)).hexdigest()


def train(arm,m):
    prior = dict(degrees={},direction=0)
    if arm not in ('fixed','auto'):
        for n,kind in [(3,'unit'),(3,'clear'),(4,'unit'),(4,'clear'),(4,'partial')]:
            s = base.make(random.Random(n+int(kind=='unit')),'clear' if kind=='partial' else kind,n)
            if kind=='partial':
                s['rules'].pop()
            m.pay('training_input',len(json.dumps(s)))
            ans = clock.search(s,'fixed',{},0,m)
            if not base.grade(s,ans,m):
                raise ValueError('bad training result')
            clock.learn(prior,s,ans,m)
        assert prior['direction']!=0
    return prior


def grade_coordinates(s,rows,m):
    # Direct per-state arithmetic, independent of the symbolic parity test.
    if len(rows)!=s['bits']:
        return False
    values = []
    for x in range(1<<s['bits']):
        m.pay('grade_coordinate',len(rows))
        values.append(sum(r['price']*((bin(r['mask']&x).count('1')+r['offset'])%2) for r in rows))
    for x,v in enumerate(values):
        for r in s['rules']:
            m.pay('grade_guard')
            if x&r['zeros'] or x&r['ones']!=r['ones']:
                continue
            if 'count' in r and bin(x&r['count'][0]).count('1')!=r['count'][1]:
                continue
            if v-values[x^r['flip']]!=r['price']:
                return False
    return True


def auto(s,m):
    ans = None
    status = 'abstain'
    try:
        m.pay('prepare',len(json.dumps(s)))
        g = graph.Graph(graph.initial(),{},'recursive')
        k = g.add(graph.ask_spec(dict(kind='clock',subject=s)),True)
        receipt = g.run(m.cap-m.paid)
        for key,cost in receipt['ledger'].items():
            m.pay(key,cost)
        node = g.nodes[k]
        if node['state']=='answered':
            ans = node['answer']
            ok = (grade_coordinates(s,ans['coordinates'],m) if 'coordinates' in ans
                  else base.grade(s,ans,m))
            status = 'verified' if ok else 'wrong'
        elif node['state']=='blocked':
            raise ValueError(node['reason'])
    except Exhausted:
        pass
    return dict(status=status,ledger=dict(m.count),answer=ans,attempts=m.count['propose/proposal'])


def run(arm,family,seed):
    rng = random.Random(seed)
    setup = Meter(base.CAP)
    setup.pay('initialise')
    prior = train(arm,setup)
    wire = json.dumps(prior,sort_keys=True)
    setup.pay('save',len(wire))
    rows = []
    left = base.CAP-setup.paid
    for i,n in enumerate(base.SIZES):
        cap = left//(len(base.SIZES)-i)
        m = Meter(cap)
        serial = json.dumps(base.make(rng,family,n),sort_keys=True)
        m.pay('generation',len(serial))
        m.pay('restart',len(wire))
        frozen = json.loads(wire)
        frozen['degrees'] = {int(k):v for k,v in frozen['degrees'].items()}
        s = json.loads(serial)
        row = auto(s,m) if arm=='auto' else base.attempt(s,arm,frozen,seed+i,m)
        row.update(id=i,bits=n,input=sha256(serial.encode()).hexdigest(),work=m.paid,cap=cap)
        assert sum(row['ledger'].values())==m.paid<=cap
        rows.append(row)
        left -= m.paid
    return dict(setup=setup.paid,setup_ledger=dict(setup.count),prior=prior,rows=rows,
                work=base.CAP-left,frozen=base.CAP-left-setup.paid,
                verified=sum(r['status']=='verified' for r in rows),
                wrong=sum(r['status']=='wrong' for r in rows))


def compare(seed,out):
    assert base.fingerprint()==FIRST
    out.parent.mkdir(parents=True,exist_ok=True)
    saved = dict(seed=seed,freeze=fingerprint(),cap=base.CAP,seconds=base.SECONDS,
                 sizes=base.SIZES,families={})
    with out.open('x') as stream:
        for index,family in enumerate(base.FAMILIES):
            runs = saved['families'][family] = {}
            order = list(ARMS)
            random.Random(seed+index).shuffle(order)
            for arm in order:
                started = time.monotonic()
                cmd = [sys.executable,__file__,'--seed',str(seed+index),'--child',arm,family]
                try:
                    row = json.loads(subprocess.check_output(cmd,timeout=base.SECONDS))
                except subprocess.TimeoutExpired:
                    row = dict(timeout=True,verified=0,wrong=0,work=base.CAP,rows=[])
                row['seconds'] = round(time.monotonic()-started,6)
                if row['seconds']>base.SECONDS:
                    row.update(timeout=True,verified=0)
                runs[arm] = row
                print(family,arm,row['verified'],row['wrong'],row['work'],row['seconds'],flush=True)
            assert len({tuple(r['input'] for r in v['rows']) for v in runs.values() if v['rows']})<=1
            for v in runs.values():
                v['vs_ranking'] = (v['verified']-runs['ranking']['verified'])/len(base.SIZES)
        saved['mean'] = {a:sum(f[a]['verified'] for f in saved['families'].values())/
                         (len(base.SIZES)*len(base.FAMILIES)) for a in ARMS}
        assert saved['freeze']==fingerprint()
        json.dump(saved,stream,sort_keys=True,indent=2)
        stream.write('\n')


if __name__=='__main__':
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument('--seed',type=int,required=True)
    args.add_argument('--out',type=Path)
    args.add_argument('--child',nargs=2)
    a = args.parse_args()
    if a.child:
        print(json.dumps(run(*a.child,a.seed)))
    elif a.out:
        compare(a.seed,a.out)
    else:
        args.error('--out required')
