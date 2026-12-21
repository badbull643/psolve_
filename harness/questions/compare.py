"""Paired, fresh related structures. See PROTOCOL.md before drawing."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import random
import sys
from time import perf_counter_ns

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


def transfer_cases(seed):
    """Ordinary missions. The grader independently enumerates every assignment."""
    rng = random.Random(seed)
    families = ('square','cube','parity','packing','mixed','nonlinear')
    for phase in ('learn','frozen'):
        for family in families[:4] if phase=='learn' else families:
            for j in range(2 if phase=='learn' else 4):
                if family in ('square','cube'):
                    degree = 2 if family=='square' else 3
                    origin = rng.randrange(-8,1)
                    scale = rng.randrange(61,121)
                    p = rng.choice([7,11,13]) if phase=='learn' else rng.choice([17,19,23,29])
                    upper = rng.randrange(60001,70001) if phase=='learn' else rng.randrange(85001,130001)
                    term = f'total(i,integers({origin},{upper}),({scale}*i**{degree})%{p*scale})'
                    ref = sum(scale*(i**degree%p) for i in range(origin,upper+1))
                else:
                    n = 8+j if phase=='learn' else 11+j
                    order = list(range(n))
                    rng.shuffle(order)
                    domain = f'sequences(integers(0,1),{n})'
                    if family in ('packing','mixed'):
                        weights = [rng.randrange(1,21) for _ in range(n)]
                        objective = '+'.join(f'{w}*x[{i}]' for i,w in enumerate(weights))
                        pairs = [(x,y,int(family=='mixed' and i%3==0)) for i,(x,y)
                                 in enumerate(zip(order,order[1:]))]
                        guard = ' and '.join(f'x[{x}]+(1-x[{y}])<=1' if flip else f'x[{x}]+x[{y}]<=1'
                                             for x,y,flip in pairs)
                        term = f'maximum(x,{domain},{objective},{guard})'
                        ref = max(sum(w for i,w in enumerate(weights) if b>>i&1)
                                  for b in range(1<<n) if all(not ((b>>x&1) and ((b>>y&1)^f))
                                                               for x,y,f in pairs))
                    elif family=='parity':
                        triples = [(order[i],order[i+1],order[i+2],rng.randrange(2)) for i in range(n-2)]
                        guard = ' and '.join(f'(x[{a}]+x[{b}]+x[{c}])%2=={d}' for a,b,c,d in triples)
                        term = f'count(x,{domain},{guard})'
                        ref = sum(all(((v>>a)^(v>>b)^(v>>c))&1==d for a,b,c,d in triples)
                                  for v in range(1<<n))
                    else:
                        pairs = list(zip(order[::2],order[1::2]))
                        guard = ' and '.join(f'x[{x}]+x[{y}]<=1' for x,y in pairs)
                        term = f'count(x,{domain},{guard})'
                        ref = sum(all(not ((v>>a&1) and (v>>b&1)) for a,b in pairs) for v in range(1<<n))
                yield dict(phase=phase,id=f'{phase}-{family}-{j}',reference=ref,
                           mission=dict(schema='psolver-v185',kind='evaluate',term=term,parameters={}))


def run(args):
    out=args.out
    out.mkdir(parents=True)
    transfer = getattr(args,'transfer',False)
    abstraction = getattr(args,'abstraction',False)
    draw = transfer_cases if transfer else cases
    solve_cap = SOLVE
    if abstraction:
        from harness.questions.abstraction import cases as draw
        solve_cap = 200000
    tasks=list(draw(args.seed))
    assert len(set(x['mission']['term'] for x in tasks))==len(tasks)
    inputs=json.dumps(tasks,sort_keys=True)
    (out/'cases.json').write_text(inputs)
    summary=dict(release=questions_worker.VERSION,freeze=args.freeze,seed=args.seed,
                 inputs=sha256(inputs.encode()).hexdigest(),solve=solve_cap,research=STUDY,wide_research=WIDE,
                 columns=['id','status','route','solve','research','verified_method_generation'],arms={})
    arms = ARMS + ('hub',) if getattr(args, 'include_hub', False) else ARMS
    if transfer or abstraction:
        arms = ('memory','recursive','hub-cold','hub')
        summary['columns'] += (['discovery','label_uses','conflicts','proof','elapsed_ns']
                               if abstraction else ['discovery','relation_uses'])
    for arm in arms:
        previous=arm in ('rc10','wide10')
        cls=rc_worker.Session if previous else questions_worker.Session
        stats=summary['arms'][arm]=dict(learn=Counter(),frozen=Counter(),rows=[])
        for x in tasks:
            if abstraction:
                start = perf_counter_ns()
            path=out/'mission.json'
            path.write_text(json.dumps(x['mission']))
            phase=x['phase']
            frozen = 'hub-frozen' if arm=='hub' else 'frozen'
            mode=frozen if phase=='frozen' else 'full' if previous else arm
            if arm=='hub-cold':
                mode='hub-frozen'
            allowance=(WIDE if arm=='wide10' else STUDY) if phase=='learn' else 0
            with cls(out/(arm+'.db')) as s:
                before=s.status()['digest']
                r=s.process(path,solve_cap,reference=x['reference'],record=x['id'],details=True,
                            mode=mode,research=allowance,remaining=64)
                status=s.status()
            if abstraction:
                elapsed = perf_counter_ns()-start
            with (out/(arm+'.jsonl')).open('a') as f:
                print(json.dumps(r,sort_keys=True),file=f)
            assert r['solve']==sum(r['report']['ledger'].values())<=solve_cap
            assert r['research']['work']<=allowance and r['boundary']['submissions']<=1
            assert r['paid']==r['solve']+r['research']['work']
            if phase=='frozen' or arm=='hub-cold':
                assert before==status['digest']
            if transfer or abstraction:
                assert not any(t['status']=='error' for t in r['report']['routes'])
            if r['status']=='solved':
                assert r['answer']==x['reference'] and type(r['answer']) is int
            ev=next((x.get('evidence',{}) for x in r['report']['routes'] if x['name']=='shape'), {})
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
            if abstraction:
                discovery = r['research'].get('discovery',{}).get('work',0)
                events = [e for g in r.get('hub',{}).get('goals',[]) for e in g['events']]
                hits = sum(e['phase']=='verified_label' for e in events)
                conflicts = sum(e['phase']=='counterexample' for e in events)
                proof = next((e['proof'] for e in events if e['phase']=='checked'),None)
                totals['label_uses'] += hits
                totals['conflicts'] += conflicts
                totals['elapsed_ns'] += elapsed
                stats['rows'][-1].extend([discovery,hits,conflicts,proof,elapsed])
            if transfer:
                discovered = r['research'].get('discovery',{}).get('work',0)
                uses = sum(e['reused'] for g in r.get('hub',{}).get('goals',[])
                           for e in g['events'] if e['phase']=='relations')
                stats['rows'][-1].extend([discovered,uses])
        q=inventory.get('questions',{})
        stats.update(digest=status['digest'],history=q.get('history',[]),uses=q.get('uses',0),
                     states=q.get('states',{}),paid=status['paid'])
        assert status['paid']==stats['learn']['paid']+stats['frozen']['paid']
        print(arm,stats['learn'],stats['frozen'],stats['paid'],flush=True)
        (out/'summary.json').write_text(json.dumps(summary,sort_keys=True,indent=2)+'\n')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    experiment = parser.add_mutually_exclusive_group()
    experiment.add_argument('--abstraction',action='store_true',help='finite alphabet and subset comparison')
    experiment.add_argument('--transfer',action='store_true',help='run the joint representation and transfer comparison')
    parser.add_argument('--include-hub', action='store_true', help='also run coordinated learning and frozen reuse')
    parser.add_argument('--out',type=Path,required=True)
    parser.add_argument('--seed',type=int,required=True)
    parser.add_argument('--freeze',required=True)
    run(parser.parse_args())
