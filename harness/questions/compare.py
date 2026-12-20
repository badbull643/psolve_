"""Paired, fresh related structures. See PROTOCOL.md before drawing."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import random
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
import questions_worker
import rc_worker

ARMS=('rc10','memory','fixed-questions','recursive','adaptive','no-elementary','full','wide10')
SOLVE=20000
STUDY=18000
WIDE=240000


def cases(seed):
    rng=random.Random(seed)
    for phase in ('learn','frozen'):
        for family in ('square','cube','roots','floor','nested','control'):
            count=4 if phase=='frozen' else 3 if family in ('square','cube','roots') else 1
            for j in range(count):
                scale=rng.randrange(33,90)
                p=rng.choice([7,13,19,31]) if family=='cube' else rng.choice([7,11,13,17,19,23])
                d=scale*p
                n=rng.randrange(70000,120000)
                origin=dict(square=-1,cube=-2,roots=0,floor=0,nested=1,control=1)[family]
                if phase=='frozen' and j==3:
                    origin+=2
                expr,fn={
                    'square':(f'({scale}*i*i)%{d}',lambda i:scale*(i*i%p)),
                    'cube':(f'({scale}*i*i*i)%{d}',lambda i:scale*(i**3%p)),
                    'roots':(f'({scale}*i*(i-1)*(i-2)*(i-3))%{d}',
                             lambda i:scale*((i*(i-1)*(i-2)*(i-3))%p)),
                    'floor':(f'({scale}*i*(i-1)*(i-2))//{d}',lambda i:i*(i-1)*(i-2)//p),
                    'nested':(f'(({scale}*i)//{d})%5',lambda i:(i//p)%5),
                    'control':(f'if_(i*i<{n},i,0)',lambda i:i if i*i<n else 0)
                }[family]
                term=f'total(i,integers({origin},{n}),{expr})'
                yield dict(phase=phase,id=f'{phase}-{family}-{j}',
                           mission=dict(schema='psolver-v185',kind='evaluate',term=term,parameters={}),
                           reference=sum(map(fn,range(origin,n+1))))


def run(args):
    out=args.out
    out.mkdir(parents=True)
    tasks=list(cases(args.seed))
    assert len(set(x['mission']['term'] for x in tasks))==len(tasks)
    inputs=json.dumps(tasks,sort_keys=True)
    (out/'cases.json').write_text(inputs)
    summary=dict(release=questions_worker.VERSION,freeze=args.freeze,seed=args.seed,
                 inputs=sha256(inputs.encode()).hexdigest(),solve=SOLVE,research=STUDY,wide_research=WIDE,
                 columns=['id','status','route','solve','research','verified_method_generation'],arms={})
    for arm in ARMS:
        previous=arm in ('rc10','wide10')
        cls=rc_worker.Session if previous else questions_worker.Session
        stats=summary['arms'][arm]=dict(learn=Counter(),frozen=Counter(),rows=[])
        for x in tasks:
            path=out/'mission.json'
            path.write_text(json.dumps(x['mission']))
            phase=x['phase']
            mode='frozen' if phase=='frozen' else 'full' if previous else arm
            allowance=(WIDE if arm=='wide10' else STUDY) if phase=='learn' else 0
            with cls(out/(arm+'.db')) as s:
                before=s.status()['digest']
                r=s.process(path,SOLVE,reference=x['reference'],record=x['id'],details=True,
                            mode=mode,research=allowance,remaining=64)
                status=s.status()
            with (out/(arm+'.jsonl')).open('a') as f:
                print(json.dumps(r,sort_keys=True),file=f)
            assert r['solve']==sum(r['report']['ledger'].values())<=SOLVE
            assert r['research']['work']<=allowance and r['boundary']['submissions']<=1
            assert r['paid']==r['solve']+r['research']['work']
            if phase=='frozen':
                assert before==status['digest']
            if r['status']=='solved':
                assert r['answer']==x['reference'] and type(r['answer']) is int
            ev=r['report']['routes'][0]['evidence']
            used=r['route']=='shape' and ev.get('novel')
            inventory=status['inventory']
            generation=None
            if used:
                method=inventory['shape']['methods'][ev['method']]
                generation=method.get('question_generation',0)
            totals=stats[phase]
            totals[r['status']]+=1
            totals['paid']+=r['paid']
            totals['research']+=r['research']['work']
            totals['verified_method']+=int(bool(used))
            totals['from_changed_controller']+=int(bool(generation))
            stats['rows'].append([x['id'],r['status'],r['route'],r['solve'],r['research']['work'],generation])
        q=inventory.get('questions',{})
        stats.update(digest=status['digest'],history=q.get('history',[]),uses=q.get('uses',0),
                     states=q.get('states',{}),paid=status['paid'])
        assert status['paid']==stats['learn']['paid']+stats['frozen']['paid']
        print(arm,stats['learn'],stats['frozen'],stats['paid'],flush=True)
        (out/'summary.json').write_text(json.dumps(summary,sort_keys=True,indent=2)+'\n')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,required=True)
    parser.add_argument('--seed',type=int,required=True)
    parser.add_argument('--freeze',required=True)
    run(parser.parse_args())
