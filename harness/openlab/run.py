"""Train on just one family, take immutable snapshots, restart and evaluate paired arms."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import random
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
TRAIN = {'control': ('meta','full'), 'learn': ('open','full'),
         'memory': ('open','memory')}
TEST = {'control': ('control','meta','frozen'), 'learn': ('learn','open','frozen'),
        'fixed': ('learn','open','fixed'), 'off': ('learn','open','off'),
        'memory': ('memory','open','frozen'), 'plain': ('learn','open','plain'),
        'fresh': ('learn','open','fresh')}
CAP = 1_000_000


def dump(path, data):
    path.write_text(json.dumps(data,sort_keys=True,indent=2)+'\n')


def load(path):
    return json.loads(path.read_text())


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def lessons(seed):
    rng = random.Random(seed)
    data = []
    # One training family, sums of a rounded linear function.
    for j in range(8):
        n = rng.randrange(70000,130000)
        slope = rng.randint(1,4)
        step = rng.choice([2,3,4])
        term = 'total(i,integers(1,n),a*(i//d))'
        data.append(dict(id=f'practice-{j}',family='rounded',
                    mission=dict(schema='psolver-v185',kind='evaluate',term=term,
                                 parameters=dict(n=n,a=slope,d=step)),
                    reference=slope*sum(i//step for i in range(1,n+1))))
    return data


def arm(args):
    label, training, folder, control, practice, jobs, cap = args
    out = folder/label
    out.mkdir()
    if training:
        command,mode = TRAIN[label]
    else:
        parent,command,mode = TEST[label]
        assert digest(practice/parent/'db') == load(practice/'seal.json')['databases'][parent]
        shutil.copyfile(practice/parent/'db',out/'db')
    root = control if command=='meta' else ROOT
    cmd = [sys.executable,str(root/'solve.py'),command,'--db',str(out/'db')]

    def status():
        return json.loads(subprocess.check_output(cmd+['--status'],cwd=root,text=True))

    before = dict(events=0,paid=0,research=0) if training else status()
    rows = []
    start = time.monotonic()
    block_size = 1 if training else 5
    for k in range(0,len(jobs),block_size):
        block = jobs[k:k+block_size]
        queue = out/'jobs.jsonl'
        # Do not send family names or reference material in the mission.
        queue.write_text(''.join(json.dumps(dict(id=str(i),mission=r['mission'],reference=r['reference']))+'\n'
                                 for i,r in enumerate(block,k)))
        allowance = len(block)*1_800_000 if training else 0
        total = cap*len(block)+allowance
        result = subprocess.run(cmd+['--queue',str(queue),'--mode',mode,'--per-task',str(cap),
              '--research-budget',str(allowance),'--budget',str(total),'--details','--horizon','64'],
              cwd=root,capture_output=True,text=True,timeout=900)
        if result.returncode:
            (out/'error.txt').write_text(result.stderr)
            raise RuntimeError(label+result.stderr[-600:])
        batch = list(map(json.loads,result.stdout.splitlines()))
        assert sum(r['paid'] for r in batch)==total-batch[-1]['remaining_budget']
        for i,(q,r) in enumerate(zip(block,batch,strict=True),k):
            assert r['record']==str(i) and r['mode']==mode and r['task']
            assert r['paid']==r['solve']+r['research']['work'] and r['solve']<=cap
            assert sum(r['report']['ledger'].values())==r['solve']
            assert r['boundary']['submissions'] <= 1
            if r['status']=='solved':
                assert r['answer']==q['reference'] and type(r['answer']) is type(q['reference'])
            if not training:
                assert r['research']['work']==0
        rows.extend(batch)
        with (out/'rows.jsonl').open('a') as stream:
            for r in batch:
                print(json.dumps(r,sort_keys=True),file=stream)
    elapsed = time.monotonic()-start
    final = status()
    assert final['events']-before['events']==len(rows)
    assert final['paid']-before['paid']==sum(r['paid'] for r in rows)
    assert final['research']-before['research']==sum(r['research']['work'] for r in rows)
    if not training:
        assert before['digest']==final['digest']
    dump(out/'state.json',final)
    return label,dict(solved=sum(r['status']=='solved' for r in rows),
          wrong=sum(r['status']=='wrong' for r in rows), rejected=sum(r['rejected'] for r in rows),
          paid=sum(r['paid'] for r in rows), research=sum(r['research']['work'] for r in rows),
          open_hits=sum(r['route']=='open' for r in rows), seconds=round(elapsed,3),
          final=final['digest'])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--control',type=Path,required=True)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--workers',type=int,default=6)
    phase = p.add_mutually_exclusive_group(required=True)
    phase.add_argument('--train',type=int,metavar='SEED')
    phase.add_argument('--test',type=Path,metavar='FROZEN_JSON')
    p.add_argument('--practice',type=Path)
    p.add_argument('--cap',type=int,default=CAP)
    args = p.parse_args()
    training = args.train is not None
    practice = None if training else args.practice.resolve()
    out = args.out.resolve()
    out.mkdir(parents=True)
    jobs = lessons(args.train) if training else load(args.test)
    dump(out/'inputs.json',jobs)
    arms = TRAIN if training else TEST
    with ProcessPoolExecutor(args.workers) as pool:
        results = {}
        for label,stats in pool.map(arm,[(k,training,out,args.control.resolve(),practice,jobs,args.cap)
                                        for k in arms]):
            print(label,stats,flush=True)
            results[label]=stats
    dump(out/'summary.json',results)
    dump(out/'seal.json',dict(seed=args.train,cap=args.cap, inputs=digest(out/'inputs.json'),
         databases={k:digest(out/k/'db') for k in arms},
         receipts={k:digest(out/k/'rows.jsonl') for k in arms}))


if __name__=='__main__':
    main()
