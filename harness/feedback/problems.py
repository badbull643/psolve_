"""Disclosed generators. No answer or family label is sent to the learner."""
from itertools import combinations, product
import random

from harness.representations.draw import mission, order, blocks
from harness.representations.reference import reference


def summation(rng, degree):
    body = '*'.join(['(x+a)']*degree)
    return mission(f'total(x,integers(lo,hi),{body})',
                   lo=-rng.randint(2, 30), hi=rng.randint(100, 500), a=rng.randint(1, 13))


def inverse(rng, degree):
    def power(i):
        return '*'.join([f't[{i}]']*degree)
    return mission('minimum(n,integers(1,None),n,count(t,tuples(integers(1,n),integers(1,n)),'
                   f't[0]<t[1] and t[0]+t[1]>=s and a*{power(0)}+b*{power(1)}==n)==1)',
                   a=rng.randint(1, 4), b=rng.randint(1, 4), s=rng.randint(4, 8))


def source(seed, validation=False):
    rng = random.Random(str(('source', seed, validation)))
    sums, images = ((3, 4), (3, 5, 7)) if validation else ((2, 3), (2, 4, 6))
    return [*(summation(rng, d) for d in sums), *(inverse(rng, d) for d in images)]


def mixed(seed):
    rng = random.Random(str(('test', seed)))
    for i in range(8):
        d = rng.randint(2, 4)
        yield 'sum', d, summation(rng, d)
        d = rng.randint(2, 6)
        yield 'inverse', d, inverse(rng, d)
        if i % 2:
            n = rng.randint(4, 6)
            yield 'parking', 0, mission('count(s,sequences(integers(1,n),n),'
                'total(i,integers(0,n-1),s[i])==t and forall(j,integers(1,n),'
                'count(k,integers(0,n-1),s[k]<=j)>=j))', n=n, t=rng.randint(n+1, n*(n+1)//2))
        else:
            gap = rng.randint(1, 2)
            n = rng.randint(3, 5)
            yield 'gap', 0, mission('count(s,sequences(integers(1,t),n),'
                'total(i,integers(0,n-1),s[i])==t and forall(j,integers(1,n-1),s[j]-s[j-1]>=d))',
                t=n+gap*n*(n-1)//2+rng.randint(3, 10), n=n, d=gap)
        if i % 2:
            n = rng.randint(8, 13)
            yield 'blocks', 0, blocks(n, rng.randint(1, n//4), rng.randint(0, 3),
                                      rng.choice(('words', 'colours', 'maps')))
        else:
            n = rng.randint(7, 13)
            strict = i >= 4
            selector = order('(r-@ if r>=n else r+@)%n', strict, '2*n-1')
            yield 'strict' if strict else 'weak', 0, mission(
                'count(x,sequences(integers(0,1),n),total(i,integers(0,n-1),x[i])==k and '
                f'{selector})', n=n, k=rng.randint(2, n//2))


def grade(kind, degree, mission):
    p = mission['parameters']
    if kind == 'sum':
        return sum((x+p['a'])**degree for x in range(p['lo'], p['hi']+1))
    if kind == 'inverse':
        # Enumerate unordered pairs. Any unseen pair has second coordinate
        # above width, so it cannot affect counts strictly below bound.
        from collections import Counter
        for width in (12, 32, 128):
            counts = Counter(p['a']*x**degree+p['b']*y**degree
                             for x, y in combinations(range(1, width+1), 2) if x+y >= p['s'])
            bound = p['a']+p['b']*(width+1)**degree
            candidates = [v for v, c in counts.items() if c == 1 and v < bound]
            if candidates:
                return min(candidates)
        raise ValueError('reference range exhausted')
    if kind == 'gap':
        return sum(sum(s) == p['t'] and all(y-x >= p['d'] for x, y in zip(s, s[1:]))
                   for s in combinations(range(1, p['t']+1), p['n']))
    if kind == 'parking':
        return sum(sum(s) == p['t'] and all(v <= i for i,v in enumerate(sorted(s), 1))
                   for s in product(range(1, p['n']+1), repeat=p['n']))
    return reference(kind, mission)
