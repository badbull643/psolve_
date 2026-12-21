"""Finite two-phase comparison. The worker receives only raw missions."""
from collections import Counter
from math import prod
import random


def product_case(rng,n,width,k,division):
    # Every pair agrees after the indicated local observation. The reference
    # counts choices conditioned on their common observed value.
    order = list(range(n))
    rng.shuffle(order)
    op = '//' if division else '%'
    offset = [rng.randrange(k) for _ in range(n)] if not division else [0]*n
    def term(i):
        return f'(x[{i}]+{offset[i]}){op}{k}'
    pairs = [(i,j) for a,i in enumerate(order) for j in order[:a]]
    rng.shuffle(pairs)
    guard = ' and '.join(f'{term(i)}=={term(j)}' for i,j in pairs)
    text = f'count(x,sequences(integers(0,{width-1}),{n}),{guard})'
    counts = [Counter((v+b)//k if division else (v+b)%k for v in range(width)) for b in offset]
    answer = sum(prod(c[y] for c in counts) for y in counts[0])
    return text,answer


def subset_case(rng,n,cycle):
    gap = rng.choice((2,3))
    if cycle:
        rule = f'(a-b)%{n}!=1'
    else:
        rule = f'a==b or abs(a-b)>={gap}'
    text = f'maximum(S,subsets(integers(1,{n})),card(S),forall(a,S,forall(b,S,{rule})))'
    # Enumerate original subsets directly, with no graph service or solver.
    best = 0
    for mask in range(1<<n):
        if mask.bit_count()<=best:
            continue
        xs = [i+1 for i in range(n) if mask>>i & 1]
        if all(((a-b)%n!=1 if cycle else a==b or abs(a-b)>=gap) for a in xs for b in xs):
            best = len(xs)
    return text,best


def cases(seed):
    rng = random.Random(seed)
    for phase in ('learn','frozen'):
        groups = ([('pairs',w) for w in (5,6,7,8)]+[('spacing',n) for n in (10,12)]
                  if phase=='learn' else
                  [('pairs',w) for w in (9,10,11,12,13,14)]+
                  [('thirds',w) for w in (6,7,8,9)]+[('blocks',w) for w in (7,8,9,10)]+
                  [('cycle',n) for n in (11,13,15,17)])
        rng.shuffle(groups)
        for family,w in groups:
            if family in ('cycle','spacing'):
                term,ref = subset_case(rng,w,family=='cycle')
            else:
                n = 6 if phase=='frozen' and family=='pairs' else 5
                k = 2 if family=='pairs' else 3
                term,ref = product_case(rng,n,w,k,family=='blocks')
            yield dict(phase=phase,id=f'{phase}-{family}-{w}',
                       mission=dict(schema='psolver-v185',kind='evaluate',term=term,parameters={}),
                       reference=ref)
