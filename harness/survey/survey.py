"""Where does the whole engine fail? Run the default solver on a broad set and keep every route's record.

    python3 harness/survey/survey.py --out harness/survey/results.json

Three parts: the mixed probe of 32 problems used during the claims work, 6 tasks from each stage 1 family
(tasks/generator.py), and 30 problems written for this survey in areas the engine was not tuned on. Every reference is
computed here by plain Python, independently of the engine. Budget 1,000,000 units and one submission per problem.
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
from itertools import permutations, product
import json
import math
from pathlib import Path
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT/'tasks'))
sys.path.insert(0, '/home/claude/probe')

BUDGET = 1_000_000


def prime(n):
    return n > 1 and all(n % d for d in range(2, math.isqrt(n)+1))


def new_problems():
    P = []

    def add(area, name, term, ref, **par):
        P.append(dict(part='new', area=area, name=name, term=term, params=par, reference=ref))
    n = 10
    add('colourings', 'proper 3-colourings of a 10-cycle',
        'count(s,sequences(integers(0,2),n),forall(i,integers(0,n-1),s[i]!=s[(i+1)%n]))', 2**n+2*(-1)**n, n=n)
    add('colourings', 'proper 4-colourings of a 6-cycle',
        'count(s,sequences(integers(0,3),n),forall(i,integers(0,n-1),s[i]!=s[(i+1)%n]))', 3**6+3, n=6)
    add('tilings', 'subsets of 1..20 with no two consecutive',
        'count(S,subsets(integers(1,n)),forall(a,S,not member(a+1,S)))', 17711, n=20)
    add('tilings', 'binary strings of length 18 with no 00',
        'count(s,sequences(integers(0,1),n),forall(i,integers(0,n-2),s[i]+s[i+1]>0))', 6765, n=18)
    add('digits', 'numbers 1..9999 with digit sum 20',
        'count(i,integers(1,n),total(k,integers(0,3),(i//10**k)%10)==20)',
        sum(sum(map(int, str(i))) == 20 for i in range(1, 10000)), n=9999)
    add('digits', 'sum of digit sums of 1..5000',
        'total(i,integers(1,n),total(k,integers(0,3),(i//10**k)%10))',
        sum(sum(map(int, str(i))) for i in range(1, 5001)), n=5000)
    add('digits', '5-digit strings with strictly increasing digits',
        'count(t,tuples(integers(0,9),integers(0,9),integers(0,9),integers(0,9),integers(0,9)),'
        '(t[0]<t[1]) and (t[1]<t[2]) and (t[2]<t[3]) and (t[3]<t[4]))', math.comb(10, 5))
    add('divisors', 'number of divisors of 5040', 'count(d,integers(1,N),N%d==0)',
        sum(5040 % d == 0 for d in range(1, 5041)), N=5040)
    add('divisors', 'sum of divisors of 720', 'total(d,integers(1,N),if_(N%d==0,d,0))',
        sum(d for d in range(1, 721) if 720 % d == 0), N=720)
    add('divisors', 'largest prime factor of 13195',
        'maximum(p,integers(2,N),p,(N%p==0) and forall(d,integers(2,p-1),p%d!=0))', 29, N=13195)
    add('primes', 'primes up to 1000', 'count(p,integers(2,N),forall(d,integers(2,p-1),p%d!=0))',
        sum(prime(p) for p in range(2, 1001)), N=1000)
    add('primes', 'twin prime pairs below 500',
        'count(p,integers(2,N),forall(d,integers(2,p-1),p%d!=0) and forall(d,integers(2,p+1),(p+2)%d!=0))',
        sum(prime(p) and prime(p+2) for p in range(2, 501)), N=500)
    add('modular', 'order of 2 modulo 101', 'minimum(n,integers(1,None),n,(2**n)%101==1)', 100)
    add('modular', 'smallest x with x=2 mod 3, 3 mod 5, 2 mod 7',
        'minimum(x,integers(0,None),x,(x%3==2) and (x%5==3) and (x%7==2))', 23)
    add('modular', 'last two digits of 3^2026', '(3**e)%100', pow(3, 2026, 100), e=2026)
    add('diophantine', 'solutions of 3x+5y=200 in positive integers',
        'count(t,tuples(integers(1,n),integers(1,n)),3*t[0]+5*t[1]==200)',
        sum(3*x+5*y == 200 for x in range(1, 101) for y in range(1, 101)), n=100)
    add('diophantine', 'ways to make 100 from coins 5, 10, 25',
        'count(t,tuples(integers(0,20),integers(0,10),integers(0,4)),5*t[0]+10*t[1]+25*t[2]==100)',
        sum(5*a+10*b+25*c == 100 for a in range(21) for b in range(11) for c in range(5)))
    add('diophantine', 'x^2-2y^2=7 has a solution with y<=100',
        'exists(x,integers(1,1000),exists(y,integers(1,100),x*x-2*y*y==7))',
        any(x*x-2*y*y == 7 for x in range(1, 1001) for y in range(1, 101)))
    add('permutations', 'derangements of 8',
        'count(p,permutations(integers(1,n)),forall(i,integers(0,n-1),p[i]!=i+1))',
        sum(all(p[i] != i+1 for i in range(8)) for p in permutations(range(1, 9))), n=8)
    add('permutations', 'permutations of 7 with exactly one fixed point',
        'count(p,permutations(integers(1,n)),count(i,integers(0,n-1),p[i]==i+1)==1)',
        sum(sum(p[i] == i+1 for i in range(7)) == 1 for p in permutations(range(1, 8))), n=7)
    add('lattice', 'lattice points in a disc of radius 30',
        'count(t,tuples(integers(-r,r),integers(-r,r)),t[0]*t[0]+t[1]*t[1]<=r*r)',
        sum(x*x+y*y <= 900 for x in range(-30, 31) for y in range(-30, 31)), r=30)
    add('optimisation', 'minimum of a quadratic over a grid',
        'minimum(t,tuples(integers(-20,20),integers(-20,20)),t[0]*t[0]+t[0]*t[1]+t[1]*t[1]-7*t[0]-11*t[1])',
        min(x*x+x*y+y*y-7*x-11*y for x in range(-20, 21) for y in range(-20, 21)))
    add('optimisation', 'largest product of three parts summing to 31',
        'maximum(t,tuples(integers(1,s),integers(1,s),integers(1,s)),t[0]*t[1]*t[2],t[0]+t[1]+t[2]==s)',
        max(a*b*(31-a-b) for a in range(1, 31) for b in range(1, 31) if 31-a-b >= 1), s=31)
    add('universal claims', 'n^5-n divisible by 30 for all n', 'forall(n,integers(None,None),(n**5-n)%30==0)', True)
    add('universal claims', 'a^4+b^4 >= a^3 b + a b^3 for all nonnegative',
        'forall(a,integers(0,None),forall(b,integers(0,None),a**4+b**4>=a**3*b+a*b**3))', True)
    add('universal claims', '3^n >= 2n+1 for n up to 60', 'forall(n,integers(0,N),3**n>=2*n+1)', True, N=60)
    add('false claims', 'n^2+n+41 prime for all n<=100',
        'forall(n,integers(0,N),forall(d,integers(2,n*n+n+40),(n*n+n+41)%d!=0))', False, N=100)
    add('false claims', 'every odd n<=200 is prime or a sum of a prime and twice a square',
        'forall(n,integers(1,N),(n%2==0) or exists(p,integers(2,n),forall(d,integers(2,p-1),p%d!=0) and '
        'exists(k,integers(0,n),p+2*k*k==n)) or (n==1))',
        all(n % 2 == 0 or n == 1 or any(prime(p) and any(p+2*k*k == n for k in range(n+1)) for p in range(2, n+1))
            for n in range(1, 201)), N=200)
    add('set answers', 'all n<=60 with n^2+1 divisible by 5', 'setof(n,integers(1,N),(n*n+1)%5==0)',
        [n for n in range(1, 61) if (n*n+1) % 5 == 0], N=60)
    add('set answers', 'distinct values of x^3 mod 19', 'card(image(x,integers(0,18),(x**3)%19))',
        len({pow(x, 3, 19) for x in range(19)}))
    return P


def probe_problems():
    import probe
    return [dict(part='probe', area=area, name=name, term=term, params=par, reference=ref)
            for area, name, term, par, ref in probe.P]


def stage1_problems():
    import generator
    out = []
    for t in generator.generate(20261222, 6, generator.FAMILIES):
        m = t['mission']
        out.append(dict(part='stage 1', area=t['family'], name=t['id'], term=m['term'], params=m['parameters'],
                        reference=t['reference']))
    return out


def solve_one(p):
    import solve
    with tempfile.TemporaryDirectory() as d:
        f = Path(d)/'m.json'
        f.write_text(json.dumps(dict(schema='psolver-v185', kind='evaluate', parameters=p['params'], term=p['term'])))
        t = time.time()
        try:
            r = solve.run(f, BUDGET, reference=p['reference'], max_submissions=1)
        except Exception as e:
            return dict(p, status='crash', reason=f'{type(e).__name__}: {str(e)[:200]}', seconds=time.time()-t)
    routes = [{k: x.get(k) for k in ('name', 'status', 'reason', 'paid', 'check')} for x in r.get('routes', [])]
    right = r['status'] == 'solved'
    return dict(p, status=r['status'], solved_by=r.get('solved_by'), answer=r.get('answer'), paid=r['paid'],
                reason=r.get('reason'), routes=routes, right=right, seconds=time.time()-t)


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--out', type=Path, required=True)
    a = ap.parse_args()
    problems = probe_problems()+stage1_problems()+new_problems()
    with ProcessPoolExecutor(2) as pool:
        rows = list(pool.map(solve_one, problems))
    a.out.write_text(json.dumps(rows, indent=1, default=str))
    for part in ('probe', 'stage 1', 'new'):
        rs = [r for r in rows if r['part'] == part]
        print(part, sum(r['status'] == 'solved' for r in rs), '/', len(rs))
