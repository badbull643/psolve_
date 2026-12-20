"""Paired acquisition, adaptation and frozen transfer through the public worker."""
import argparse
from collections import Counter
import json
from pathlib import Path
import random
import sys
from hashlib import sha256

from demo import demo, job
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from rc_worker import Session, VERSION
from shape import learn, programs
from psolve.universal_discovery import Meter
from unittest.mock import patch

ARMS = ('full','fixed','memory','direct','off')
SOLVE = 100000
STUDY = 20000


def cases(seed):
    r = random.Random(seed)
    for phase, count in [('adapt',1), ('transfer',3)]:
        for j in range(count):
            n = r.randrange(70000,120000)
            k = r.choice([47,53,59,61,67,71])
            d = r.choice([5,7,11,13])
            e = r.choice([3,5,7,11])
            b = r.randrange(10,44)
            for name,template,fn in [
                ('nested',f'(({k}*i)//{k*d})%{e}',lambda i:(i//d)%e),
                ('square',f'({k}*i*i)%{k*d}',lambda i:k*((i*i)%d)),
                ('window',f'if_(i*i<{b}*{b}*{b}*{b},({k}*i)%{k*d},0)',
                    lambda i:k*(i%d) if i<b*b else 0),
                ('weighted',f'i*(({k}*i)//{k*d})',lambda i:i*(i//d)),
                ('band',f'if_((i-{b*b})*(i-{b*b})<25,7,1)',
                    lambda i:7 if abs(i-b*b)<5 else 1)]:
                term = f'total(i,integers(1,{n}),{template})'
                yield phase,job(f'{phase}-{name}-{j}',term,sum(map(fn,range(1,n+1))))
            term = f'count(i,integers(1,{n}),({k}*i)%{k*d}=={k})'
            yield phase,job(f'{phase}-count-{j}',term,(n-1)//d+1)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out',required=True,type=Path)
    p.add_argument('--seed',required=True,type=int)
    p.add_argument('--challenge',action='store_true',
                   help='include a supplied priority control and a larger fixed study allowance')
    args=p.parse_args()
    args.out.mkdir(parents=True)
    lessons=list(demo())[:2]
    tasks=[('practice',x) for x in lessons]+list(cases(args.seed))
    public=[x['mission']['term'] for _,x in tasks]
    assert len(set(public)) == len(tasks)
    inputs=json.dumps(tasks,sort_keys=True)
    (args.out/'cases.json').write_text(inputs)
    summary=dict(release=VERSION,seed=args.seed,inputs=sha256(inputs.encode()).hexdigest(),
                 solve=SOLVE,adapt=STUDY,arms={})
    arms = ARMS+('priority','wide') if args.challenge else ARMS
    # Give a stationary researcher the specific preference the release
    # learned in the first comparison. No practice charge for writing it.
    prior = programs.rewrite(programs.SEED,'mod',['list','stride',programs.recurrence()],Meter(50000))
    for arm in arms:
        stats=summary['arms'][arm]={}
        db=args.out/(arm+'.db')
        path=args.out/'mission.json'
        for phase,x in tasks:
            path.write_text(json.dumps(x['mission']))
            mode = 'fixed' if arm in ('priority','wide') else arm
            if phase=='transfer' and mode in ('memory','fixed','full'):
                mode='frozen'
            allowance = dict(practice=240000,adapt=120000 if arm=='wide' else STUDY,transfer=0)[phase]
            generator = prior if arm=='priority' else programs.SEED
            with patch.object(learn,'SEED',generator), Session(db) as s:
                before=s.status()['digest']
                row=s.process(path,SOLVE,reference=x['reference'],record=x['id'],details=True,
                              mode=mode,research=allowance,remaining=64)
                status=s.status()
            with (args.out/(arm+'.jsonl')).open('a') as f:
                print(json.dumps(row,sort_keys=True),file=f)
            assert row['solve'] == sum(row['report']['ledger'].values()) <= SOLVE
            assert row['research']['work'] <= allowance and row['boundary']['submissions']<=1
            assert row['paid'] == row['solve']+row['research']['work']
            if phase=='transfer':
                assert status['digest']==before
            if row['status']=='solved':
                assert row['answer']==x['reference'] and type(row['answer']) is type(x['reference'])
            totals=stats.setdefault(phase,Counter())
            totals['jobs']+=1
            totals[row['status']]+=1
            totals['paid']+=row['paid']
            totals['research']+=row['research']['work']
            receipt=row['research'].get('shape',{})
            totals['certified']+=int(receipt.get('decision')=='certified')
            totals['adopted']+=int('adopt' in receipt)
            ev=row['report']['routes'][0].get('evidence',{})
            totals['checked_transfer']+=int(bool(row['route']=='shape' and ev.get('novel')))
            stats[x['id']]=[row['status'],row['route'],row['solve'],row['research']['work']]
        assert status['paid']==sum(stats[k]['paid'] for k in ('practice','adapt','transfer'))
        stats['state']=status['digest']
        stats['generation']=status['inventory']['shape']['generation']
        print(arm,stats['transfer'],flush=True)
    (args.out/'summary.json').write_text(json.dumps(summary,indent=2,sort_keys=True)+'\n')


if __name__=='__main__':
    main()
