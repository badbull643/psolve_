"""Prospective confirmation, distinct questions after the second code freeze."""
from math import comb, isqrt
from pathlib import Path
import secrets
import argparse
import draw
from run import dump, digest, load


def intervals(r,j):
    n,k = r.randint(60000,130000),r.randint(2,9)
    # Weight each interval by the number of ordered pairs of distinct sites.
    return (f'total(l,integers(1,{n}),{k}*({n}+1-l)*l*(l-1))',
            2*k*comb(n+2,4))


def ripple(r,j):
    n,d = r.randint(75000,150000),r.randint(3,8)
    a,b = divmod(n+1,d)
    squares = lambda k:k*(k-1)*(2*k-1)//6
    return f'total(i,integers(0,{n}),(i%{d})*(i%{d}))',a*squares(d)+squares(b)


def packages(r,j):
    n,d = r.randint(72000,130000),r.randint(2,7)
    # Minimum excess capacity buying whole packs.
    return f'minimum(i,integers(0,{n}),{d}*i-{n},{d}*i>={n})',(-n)%d


def divisors(r,j):
    n = r.randint(90000,190000)
    h = isqrt(n)
    return (f'total(i,integers(1,{n}),{n}//i)',
            2*sum(n//i for i in range(1,h+1))-h*h)


def saturation(r,j):
    n,d = r.randint(79000,140000),r.randint(9,19)
    # The transition is a computed quantity, not the size of a literal.
    return (f'total(i,integers(1,{n}),if_(i*i<{d}*{d}*{d}*{d},1,2))',
            2*n-d*d+1)


def middle(r,j):
    n = r.randint(2300,4100)
    # Count by the second coordinate instead.
    return (f'total(i,integers(1,{n}),count(j,integers(0,i),2*j>i and 4*j<=3*i))',
            sum(max(0,min(n,2*v-1)-(4*v+2)//3+1) for v in range(n+1)))


if __name__=='__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--practice',type=Path,required=True)
    p.add_argument('--prior',type=Path,required=True)
    p.add_argument('--first',type=Path,required=True)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--seed',type=int,default=secrets.randbits(64))
    a = p.parse_args()
    a.out.mkdir(parents=True)
    seal = load(a.practice/'seal.json')
    for arm,key in seal['databases'].items():
        assert digest(a.practice/arm/'db')==key
    prior = set(a.prior.read_text().splitlines())
    prior.update(q['digest'] for q in load(a.first))
    prior.update(draw.json.loads(x)['task'] for x in
                 (a.practice/'learn/rows.jsonl').read_text().splitlines())
    draw.FAMILIES = (intervals,ripple,packages,divisors,saturation,middle)
    cases,excluded = draw.build(a.seed,prior)
    dump(a.out/'cases.json',cases)
    dump(a.out/'manifest.json',dict(seed=a.seed,prior=len(prior),exclusions=excluded,
         inputs=digest(a.out/'cases.json'),practice=digest(a.practice/'seal.json'),
         script=digest(Path(__file__))))
