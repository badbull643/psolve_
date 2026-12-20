"""New test families. Build only after the worker and training snapshots have been sealed.

Reference calculations are independent of PSolver. The PSolver parser is used
only to check the identity of the generated mission against the exclusion set.
"""
import argparse
import json


from pathlib import Path
import random
import secrets
import sys


from run import ROOT, digest, dump, load

sys.path.insert(0,str(ROOT/'engine'))
from inquiry import lab


def mission(term):
    return dict(schema='psolver-v185',kind='evaluate',parameters={},term=term)


def mirror(r,j):
    n = r.randrange(80000,170000)
    a = r.randint(2,13)
    return (f'total(i,integers(1,{n}),abs({a}*(2*i-{n})))',
            a*((n*n+1)//2))


def moments(r,j):
    n = r.randrange(85000,170000)
    k,b = r.randint(2,5),r.randint(1,6)
    m = n//k
    ans = k*k*m*(m+1)*(2*m+1)//6+b*k*m*(m+1)//2
    return f'total(i,integers(1,{n}),i*(i+{b}),i%{k}==0)',ans


def wedge(r,j):
    n = r.randrange(3200,6200)
    # Unordered nonnegative pairs with sum at most n.
    diagonal = n//2+1
    ans = ((n+1)*(n+2)//2+diagonal)//2
    return f'total(u,integers(0,{n}),count(v,integers(0,u),u+v<={n}))',ans


def peak(r,j):
    n,b = r.randrange(97000,149000),r.randint(1,7)
    return f'maximum(j,integers(0,{n}),({n}-j)*(j+{b}))',(n+b)**2//4


def alternating(r,j):
    n,k = r.randrange(87000,148000),r.randint(1,11)
    a = n//2
    ans = 2*a*a+a+k*a-(n*(n+k) if n%2 else 0)
    return f'total(x,integers(1,{n}),if_(x%2==0,x*(x+{k}),-x*(x+{k})))',ans


def squarefront(r,j):
    from math import isqrt
    n,a = r.randrange(80000,180000),r.randint(2,13)
    return f'count(i,integers(0,{n}),i*i<={a}*{n})',isqrt(a*n)+1


def delayed(r,j):
    n,k = r.randrange(95000,188000),r.randrange(80,1000)
    return f'total(i,integers(1,{n}),if_(i>{k},i-{k},0))',(n-k)*(n-k+1)//2


def intercepts(r,j):
    n = r.randrange(1700,3100)
    a,b = r.randint(2,8),r.randint(3,9)
    return (f'count(x,tuples(integers(0,{n}),integers(0,{n})),{a}*x[0]+{b}*x[1]<={n})',
            sum((n-b*v)//a+1 for v in range(n//b+1)))


def clocks(r,j):
    n = r.randrange(87000,135000)
    a,b = r.randint(2,5),r.randint(2,5)
    return f'count(i,integers(1,{n}),i%{a}==0 and (i//{a})%{b}==0)',n//(a*b)


def walks(r,j):
    n,k = r.randrange(12,18),r.randint(3,6)
    guard = ' and '.join(f'abs(w[{i}]-w[{i+1}])==1' for i in range(n-1))
    row = [1]*k
    for _ in range(1,n):
        row = [x+y for x,y in zip([0]+row,row[1:]+[0])]
    return f'count(w,sequences(integers(0,{k-1}),{n}),{guard})',sum(row)


FAMILIES = (mirror,moments,wedge,peak,alternating,squarefront,delayed,intercepts,clocks,walks)


def build(seed, prior):
    rng = random.Random(seed)
    seen, excluded = set(prior), []
    groups = []
    for family in FAMILIES:
        sub = random.Random(rng.getrandbits(64))
        group = []
        for i in range(100):
            term,answer = family(sub,i)
            task = mission(term)
            a = lab.B.Arena()
            key = lab.identity(a,lab.statement(a,task))
            if key in seen:
                excluded.append([family.__name__,i,key])
                continue
            seen.add(key)
            group.append(dict(id=f'{family.__name__}-{i}',family=family.__name__,
                              mission=task,reference=answer,digest=key))
            if len(group)==8:
                break
        assert len(group)==8
        groups.append(group)
    cases = [q for batch in zip(*groups) for q in rng.sample(batch,len(batch))]
    return cases,excluded


if __name__=='__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--out',type=Path,required=True)
    parser.add_argument('--seed',type=int)
    parser.add_argument('--practice',type=Path,required=True)
    parser.add_argument('--prior',type=Path,required=True)
    args = parser.parse_args()
    seed = args.seed if args.seed is not None else secrets.randbits(64)
    args.out.mkdir(parents=True)
    prior = set(args.prior.read_text().splitlines())
    practice = args.practice
    seal = load(practice/'seal.json')
    for arm,key in seal['databases'].items():
        assert digest(practice/arm/'db')==key
    prior.update(row['task'] for row in map(json.loads,(practice/'learn/rows.jsonl').read_text().splitlines()))
    cases,excluded = build(seed, prior)
    dump(args.out/'cases.json',cases)
    dump(args.out/'manifest.json',dict(seed=seed,exclusions=excluded,prior=len(prior),
         inputs=digest(args.out/'cases.json'), practice=digest(practice/'seal.json'),
         script=digest(Path(__file__))))
