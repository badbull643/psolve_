"""New test families. Build only after the worker and training snapshots have been sealed.

Reference calculations are independent of PSolver. The PSolver parser is used
only to check the identity of the generated mission against the exclusion set.
"""
import argparse
import json
from functools import lru_cache
from itertools import product
from pathlib import Path
import random
import secrets
import sys

import numpy as np
from run import ROOT, digest, dump, load

sys.path.insert(0,str(ROOT/'engine'))
from inquiry import lab


def mission(term):
    return dict(schema='psolver-v185',kind='evaluate',parameters={},term=term)


def axes(sizes):
    return 'tuples('+','.join(f'integers(0,{s-1})' for s in sizes)+')'


def grid(sizes):
    assert np.prod(sizes) <= 2_200_000
    return np.indices(sizes, dtype=np.int64).reshape(len(sizes),-1)


def weighted_tree(rng, j):
    n = 14+j%5
    cells = grid([2]*n)
    weight = np.ones(cells.shape[1],dtype=np.int64)
    root = rng.randrange(n)
    order = [i for i in range(n) if i!=root]
    rng.shuffle(order)
    rules = []
    for k,u in enumerate(order):
        v = root if k<7 else rng.choice([root]+order[:k])
        a,b = rng.sample([1,2,3],2)
        rules.append(f'if_(x[{u}]==x[{v}],{a},{b})')
        weight *= np.where(cells[u]-cells[v],b,a)
    # Both values are positive. The maximum total is at most 2^18 * 3^17.
    return f"total(x,sequences(integers(0,1),{n}),{'*'.join(rules)})",int(weight.sum())


def terrace(rng, j):
    width = 5+j%2
    n = 2*width
    h = grid([3]*n)
    ids = rng.sample(range(n),n)
    cost = np.zeros(h.shape[1],dtype=np.int64)
    terms = []
    for k,i in enumerate(ids):
        target = rng.randrange(3)
        terms.append(f'abs(x[{i}]-{target})')
        cost += np.abs(h[i]-target)
        for t in ([k-1] if k%width else [])+([k-width] if k>=width else []):
            a = ids[t]
            c = rng.randrange(1,4)
            terms.append(f'{c}*abs(x[{a}]-x[{i}])')
            cost += c*np.abs(h[a]-h[i])
    return f"minimum(x,sequences(integers(0,2),{n}),{'+'.join(terms)})",int(cost.min())


def voting(rng, j):
    n = 14+j%5
    x = grid([2]*n)
    scores = np.zeros(x.shape[1],dtype=np.int64)
    terms = []
    for _ in range(n+5):
        ids = rng.sample(range(n),3)
        pattern = [rng.randrange(2) for _ in ids]
        c = rng.randint(1,9)
        test = '+'.join(f'if_(x[{i}]=={v},1,0)' for i,v in zip(ids,pattern))
        terms.append(f'if_({test}>=2,{c},0)')
        wrong = sum(np.abs(x[i]-v) for i,v in zip(ids,pattern))
        scores += c*(wrong<=1)
    return f"maximum(x,sequences(integers(0,1),{n}),{'+'.join(terms)})",int(scores.max())


def curvature(rng, j):
    n = 12+j%3
    sizes = [rng.choice([2,3]) for _ in range(n)]
    sizes[0:3] = [2,3,2]
    x = grid(sizes)
    ids = rng.sample(range(n),n)
    allowed = np.ones(x.shape[1],dtype=bool)
    constraints = []
    for k,i in enumerate(ids):
        u,v = ids[k-1],ids[k-2]
        b = rng.randint(1,3)
        constraints.append(f'abs(x[{v}]+x[{i}]-2*x[{u}])<={b}')
        allowed &= np.abs((x[i]-x[u])-(x[u]-x[v]))<=b
    return f"count(x,{axes(sizes)},{' and '.join(constraints)})",int(allowed.sum())


def signed_cycle(rng, j):
    # Reference uses the trace of a product of rectangular transfer matrices.
    n = 14+j%6
    sizes = [rng.randint(2,5) for _ in range(n)]
    ids = rng.sample(range(n),n)
    transfer = np.eye(sizes[ids[0]],dtype=object)
    terms = []
    for i,u in enumerate(ids):
        v = ids[(i+1)%n]
        a,b = rng.sample(range(1,6),2)
        terms.append(f'(((x[{u}]+{a})*(x[{v}]+{b}))%5-2)')
        matrix = np.array([[(p+a)*(q+b)%5-2 for q in range(sizes[v])]
                           for p in range(sizes[u])],dtype=object)
        transfer = transfer@matrix
    return f"total(x,{axes(sizes)},{'*'.join(terms)})",int(np.trace(transfer))


def windows(rng, j):
    width = 4+j%3
    n = 3*width
    x = grid([2]*n)
    ids = rng.sample(range(n),n)
    masks = []
    accepted = np.ones(x.shape[1],dtype=bool)
    for k in range(2*width):
        if k%width==width-1:
            continue
        window = [ids[t] for t in (k,k+1,k+width,k+width+1)]
        target = rng.randrange(2)
        s = '+'.join(f'x[{i}]' for i in window)
        masks.append(f'({s})%2=={target}')
        a,b,c,d = x[window]
        accepted &= (a^b^c^d)==target
    target = rng.randrange(4)
    masks.append('('+'+'.join(f'x[{i}]' for i in ids[:width])+f')%4=={target}')
    accepted &= (x[ids[:width]].sum(axis=0)%4)==target
    return f"exists(x,sequences(integers(0,1),{n}),{' and '.join(masks)})",bool(accepted.any())


def assignment(rng, j):
    n = 8+j%3
    prefs = [(rng.randrange(n),rng.randint(1,8)) for _ in range(n)]
    terms = [f'{w}*(p[{i}]-{c})**2' for i,(c,w) in enumerate(prefs)]

    @lru_cache(None)
    def opt(k,left):
        if k==n:
            return 0
        c,w = prefs[k]
        return min(w*(u-c)*(u-c)+opt(k+1,left-{u}) for u in left)

    return f"minimum(p,permutations(integers(0,{n-1})),{'+'.join(terms)})",opt(0,frozenset(range(n)))


def annulus(rng, j):
    r = rng.randrange(110,240)
    k = rng.randint(2,6)
    low = rng.randrange(r*r//4,r*r//2)
    mid = f'(u+v)*(u+v)+{k}*(u-v)*(u-v)'
    term = f'total(u,integers(-{r},{r}),count(v,integers(-{r},{r}),{low}<={mid}<={r*r}))'
    count = sum(low <= (k+1)*(i*i+t*t)+2*(1-k)*i*t <= r*r
                for i,t in product(range(-r,r+1),repeat=2))
    return term,count


FAMILIES = (weighted_tree,terrace,voting,curvature,signed_cycle,windows,assignment,annulus)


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
            if len(group)==10:
                break
        assert len(group)==10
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
