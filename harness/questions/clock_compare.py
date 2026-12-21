"""Fresh guarded-process comparison. Freeze CLOCK_PROTOCOL.md before a draw."""
import argparse
from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import random
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT))
import questions_worker  # configure engine imports
from questions import clock
from psolve.universal_discovery import Meter, Exhausted

FAMILIES = ('blocks','prices','forest','swaps','incompatible')
SIZES = (5,5,6,6,7,7,8,8)
CAP = 520000
SECONDS = 20


def make(rng,family,n):
    """Only the harness sees generation parameters. Bit positions and rule order vary."""
    b = [1<<i for i in range(n)]
    rng.shuffle(b)
    rules = []
    def rule(flip,ones,zeros,cost,group=None):
        r = dict(flip=flip,ones=ones,zeros=zeros,price=cost)
        if group is not None:
            r['count'] = group
        rules.append(r)
    def coins(bits,prices):
        for i,k in enumerate(bits):
            for value in (0,1):
                count = i+1-value
                if count<len(bits):
                    rule(k,k*value,k*(1-value),prices[i],[sum(bits)-k,count])
    if family=='unit':
        coins(b,[1]*n)
    elif family=='clear':
        for k in b:
            rule(k,k,0,rng.randint(1,4))
    elif family=='blocks':
        j = n//2
        for part in (b[:j],b[j:]):
            coins(part,[rng.randint(1,5)]*len(part))
    elif family=='prices':
        offset = rng.randint(1,4)
        scale = rng.randint(1,3)
        coins(b,[offset+scale*i for i in range(n)])
    elif family=='forest':
        parent = [-1]+[rng.randrange(i) for i in range(1,n)]
        for i,k in enumerate(b):
            mask = k+sum(b[j] for j,p in enumerate(parent) if p==i)
            a,zeros = parent[i],0
            while a>=0:
                zeros |= b[a]
                a = parent[a]
            rule(mask,k,zeros,rng.randint(1,4))
    elif family=='swaps':
        for a,k in zip(b,b[1:]):
            rule(a+k,a,k,rng.randint(1,9))
    elif family=='incompatible':
        # Two paths from 11 to 00 have different prices.
        a,k = b[:2]
        price = rng.randint(1,6)
        rule(a,a+k,0,price)
        rule(a,a,k,price+1)
        for t in b[1:]:
            rule(t,t,0,rng.randint(1,6))
    else:
        raise ValueError(family)
    rng.shuffle(rules)
    return dict(bits=n,rules=rules)


def grade(s,ans,m):
    """Replay by testing every state against guards, independently of engine enumeration."""
    edges = set()
    for x in range(2**s['bits']):
        for r in s['rules']:
            m.pay('grade_guard')
            if x & r['zeros'] or x & r['ones']!=r['ones']:
                continue
            if 'count' in r:
                mask,k = r['count']
                if bin(mask & x).count('1')!=k:
                    continue
            edges.add((x,r['flip']^x,r['price']))
    if ans.get('value') is False:
        mass = defaultdict(int)
        cost = 0
        for x,y,c,a,b in ans['contradiction']:
            m.pay('grade_contradiction')
            if (x,y,c) not in edges or b<=0:
                return False
            v = Fraction(a,b)
            mass[x] += v
            mass[y] -= v
            cost += c*v
        return bool(cost) and not any(mass.values())
    if ans.get('value') is not True:
        return False
    values = {}
    for x in range(2**s['bits']):
        v = 0
        for mask,a,b in ans['terms']:
            m.pay('grade_term')
            if not 0<mask<2**s['bits'] or b<=0:
                return False
            if mask | x == x:
                v += Fraction(a,b)
        values[x] = v
    for x,y,c in sorted(edges):
        m.pay('grade_edge')
        if values[x]-values[y]!=c:
            return False
    return True


def attempt(s,arm,prior,seed,m):
    start = m.paid
    status, ans = 'abstain',None
    try:
        # Receipt covers preparation, proposals, failed pivots and complete replay.
        m.pay('prepare',len(json.dumps(s)))
        ans = clock.search(s,arm,prior,seed,m)
        status = 'verified' if grade(s,ans,m) else 'wrong'
    except Exhausted:
        pass
    return dict(status=status,work=m.paid-start,ledger=dict(m.count),
                attempts=m.count['propose/proposal'],answer=ans)


def run(arm,family,seed):
    # Rebuild the learner for each family and arm. Fixed keeps the saved setup work.
    rng = random.Random(seed)
    setup = Meter(CAP)
    setup.pay('initialise',1)
    prior = dict(degrees={},direction=0)
    if arm!='fixed':
        for n in (3,4):
            for kind in ('unit','clear'):
                s = make(random.Random(n+int(kind=='unit')),kind,n)
                setup.pay('training_input',len(json.dumps(s)))
                answer = clock.search(s,'fixed',{},0,setup)
                if not grade(s,answer,setup):
                    raise ValueError('bad training answer')
                clock.learn(prior,s,answer,setup)
    wire = json.dumps(prior,sort_keys=True)
    setup.pay('save',len(wire))
    rows = []
    left = CAP-setup.paid
    for i,n in enumerate(SIZES):
        cap = left//(len(SIZES)-i)
        m = Meter(cap)
        task = make(rng,family,n)
        serial = json.dumps(task,sort_keys=True)
        m.pay('generation',len(serial))
        m.pay('restart',len(wire))
        frozen = json.loads(wire)
        frozen['degrees'] = {int(k):v for k,v in frozen['degrees'].items()}
        row = attempt(json.loads(serial),arm,frozen,seed+i,m)
        row.update(id=i,bits=n,input=sha256(serial.encode()).hexdigest(),work=m.paid,cap=cap)
        assert sum(row['ledger'].values())==row['work']<=cap
        rows.append(row)
        left -= m.paid
    return dict(setup=setup.paid,setup_ledger=dict(setup.count),prior=prior,rows=rows,
                work=CAP-left,frozen=CAP-left-setup.paid,
                verified=sum(r['status']=='verified' for r in rows),
                wrong=sum(r['status']=='wrong' for r in rows))


def fingerprint():
    names = ['harness/questions/clock_compare.py','harness/questions/CLOCK_PROTOCOL.md',
             'engine/hub.py','engine/psolve/universal_discovery.py',
             'engine/questions/clock.py','engine/questions/linear.py','engine/questions/coordinates.py']
    return sha256(b''.join((ROOT/p).read_bytes() for p in names)).hexdigest()


def compare(seed,out):
    saved = dict(seed=seed,freeze=fingerprint(),cap=CAP,seconds=SECONDS,sizes=SIZES,families={})
    out.parent.mkdir(parents=True,exist_ok=True)
    with out.open('x') as stream:
        for index,family in enumerate(FAMILIES):
            runs = saved['families'][family] = {}
            order = list(clock.ARMS)
            random.Random(seed+index).shuffle(order)
            for arm in order:
                started = time.monotonic()
                cmd = [sys.executable,__file__,'--seed',str(seed+index),'--child',arm,family]
                try:
                    run = json.loads(subprocess.check_output(cmd,timeout=SECONDS))
                except subprocess.TimeoutExpired:
                    run = dict(timeout=True,verified=0,wrong=0,work=CAP,rows=[])
                run['seconds'] = round(time.monotonic()-started,6)
                if run['seconds']>SECONDS:
                    run.update(timeout=True,verified=0)
                runs[arm] = run
                print(family,arm,run['verified'],run['wrong'],run['work'],run['seconds'],flush=True)
            assert len({tuple(r['input'] for r in v['rows']) for v in runs.values() if v['rows']})<=1
            base = runs['ranking']['verified']
            for v in runs.values():
                v['vs_ranking'] = (v['verified']-base)/len(SIZES)
        saved['mean'] = {a:sum(f[a]['verified'] for f in saved['families'].values())/
                         (len(SIZES)*len(FAMILIES)) for a in clock.ARMS}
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
