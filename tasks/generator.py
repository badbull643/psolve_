"""Stage 1 task generator. Frozen before any stage 1 engine run (see PROTOCOL.md).

Each task is a literal psolver-v185 mission plus a hidden reference answer. References are computed here by
independent methods (dynamic programming, closed forms, direct scans), never by the boundary's evaluator.

    python3 tasks/generator.py --seed S --per-family K [--families ...] [--out tasks.json]

Families (training): subsets, smallest, strings, arithmetic. Held back for the final test: permutations.
The generator is deterministic in its seed. Seeds are derived at run time (PROTOCOL.md), so nobody sees a
batch before the engine does.
"""
import argparse
import hashlib
import json
import random
from math import gcd

TRAINING = ('subsets', 'smallest', 'strings', 'arithmetic')
HELD_OUT = ('permutations',)
FAMILIES = TRAINING + HELD_OUT


def mission(term, params):
    return dict(schema='psolver-v185', kind='evaluate', parameters=params, term=term)


# ----------------------------------------------------------------------------------------- subsets of {1..n}

def subsets_task(rng, n=None):
    n = n if n is not None else rng.randint(16, 30)
    kinds = rng.choice([('gap',), ('summod',), ('gap', 'summod'), ('gap', 'card'), ('balanced',), ('gap', 'balanced')])
    params, conds, spec = dict(n=n), [], {}
    if 'gap' in kinds:
        d = rng.randint(1, 3); params['d'] = d; spec['gap'] = d
        conds.append('forall(a, S, not member(a + d, S))')
    if 'summod' in kinds:
        m = rng.randint(2, 5); r = rng.randrange(m); params.update(m=m, r=r); spec['summod'] = (m, r)
        conds.append('total(a, S, a) % m == r')
    if 'card' in kinds:
        k = rng.randint(2, 5); params['k'] = k; spec['card'] = k
        conds.append('card(S) == k')
    if 'balanced' in kinds:
        params['two'] = 2; spec['balanced'] = True
        conds.append('count(a, S, a % two == 0) == count(a, S, a % two == 1)')
    term = 'count(S, subsets(integers(1, n)), ' + ' and '.join(f'({c})' for c in conds) + ')'
    return mission(term, params), subsets_reference(n, spec), dict(kinds=list(kinds))


def subsets_reference(n, spec):
    d = spec.get('gap', 0); m, r = spec.get('summod', (1, 0)); k = spec.get('card'); bal = spec.get('balanced')
    # state: (bits of the last d choices, sum mod m, size or 0, evens minus odds or 0)
    dp = {(0, 0, 0, 0): 1}
    mask = (1 << d) - 1 if d else 0
    for x in range(1, n + 1):
        new = {}
        for (w, s, c, b), ways in dp.items():
            key = ((w << 1) & mask, s, c, b)                                    # leave x out
            new[key] = new.get(key, 0) + ways
            if d and (w >> (d - 1)) & 1:                                        # x - d is in: x can't join
                continue
            c2 = c + 1 if k is not None else 0
            if k is not None and c2 > k:
                continue
            b2 = b + (1 if x % 2 == 0 else -1) if bal else 0
            key = (((w << 1) | 1) & mask, (s + x) % m, c2, b2)
            new[key] = new.get(key, 0) + ways
        dp = new
    return sum(ways for (w, s, c, b), ways in dp.items()
               if s == r % m and (k is None or c == k) and (not bal or b == 0))


# ----------------------------------------------------------------------------------------- smallest n

def smallest_task(rng, scale=None):
    kind = rng.choice(['poly', 'divisors', 'triangular', 'order'])
    if kind == 'poly':
        while True:
            m = scale or rng.randint(50, 500); a = rng.randint(0, 9); b = rng.randint(1, 50)
            ref = next((x for x in range(1, m + 1) if (x * x + a * x + b) % m == 0), None)
            if ref:
                break
        return mission('minimum(n, integers(1, None), n, (n * n + a * n + b) % m == 0)', dict(a=a, b=b, m=m)), ref, dict(kinds=[kind])
    if kind == 'divisors':
        k = scale or rng.choice([6, 8, 9, 10, 12, 14, 15, 16, 18, 20, 24])
        ref = next(x for x in range(1, 10 ** 6) if ndiv(x) == k)
        return mission('minimum(n, integers(1, None), n, count(d, integers(1, n), n % d == 0) == k)', dict(k=k)), ref, dict(kinds=[kind])
    if kind == 'triangular':
        m = scale or rng.randint(20, 400)
        ref = next(x for x in range(1, 2 * m + 1) if (x * (x + 1) // 2) % m == 0)
        return mission('minimum(n, integers(1, None), n, (n * (n + 1) // two) % m == 0)', dict(m=m, two=2)), ref, dict(kinds=[kind])
    while True:
        m = scale or rng.randint(20, 300); b = rng.randint(2, 12)
        if gcd(b, m) == 1:
            break
    ref = next(x for x in range(1, m + 1) if pow(b, x, m) == 1)
    return mission('minimum(n, integers(1, None), n, (b ** n) % m == 1)', dict(b=b, m=m)), ref, dict(kinds=[kind])


def ndiv(x):
    c, i = 0, 1
    while i * i <= x:
        if x % i == 0:
            c += 1 if i * i == x else 2
        i += 1
    return c


# ----------------------------------------------------------------------------------------- strings

def strings_task(rng, n=None):
    q = rng.randint(2, 3); n = n if n is not None else rng.randint(14, 30)
    if rng.random() < 0.5:
        rr = rng.randint(2, 3)
        term = ('count(s, sequences(integers(0, q - 1), n), '
                'forall(i, integers(0, n - r), exists(j, integers(1, r - 1), s[i + j] != s[i])))')
        return mission(term, dict(q=q, n=n, r=rr)), runs_reference(q, n, rr), dict(kinds=['runs'])
    L = rng.randint(2, 3); w = [rng.randrange(q) for _ in range(L)]
    params = dict(q=q, n=n, L=L, **{f'w{i}': w[i] for i in range(L)})
    match = ' and '.join(f's[i + {i}] == w{i}' if i else 's[i] == w0' for i in range(L))
    term = f'count(s, sequences(integers(0, q - 1), n), forall(i, integers(0, n - L), not ({match})))'
    return mission(term, params), pattern_reference(q, n, w), dict(kinds=['pattern'])


def runs_reference(q, n, r):
    # strings with no run of r equal symbols
    dp = {(c, 1): 1 for c in range(q)}
    for _ in range(n - 1):
        new = {}
        for (c, run), ways in dp.items():
            for c2 in range(q):
                run2 = run + 1 if c2 == c else 1
                if run2 < r:
                    new[(c2, run2)] = new.get((c2, run2), 0) + ways
        dp = new
    return sum(dp.values()) if n >= 1 else 1


def pattern_reference(q, n, w):
    L = len(w)
    dp = {(): 1}
    for _ in range(n):
        new = {}
        for tail, ways in dp.items():
            for c in range(q):
                t = tail + (c,)
                if len(t) == L and list(t) == w:
                    continue
                t = t[-(L - 1):] if L > 1 else ()
                new[t] = new.get(t, 0) + ways
        dp = new
    return sum(dp.values())


# ----------------------------------------------------------------------------------------- arithmetic

def arithmetic_task(rng, N=None):
    N = N if N is not None else rng.randint(20_000, 200_000)
    kind = rng.choice(['summod', 'squares', 'floor', 'either'])
    if kind == 'summod':
        m = rng.randint(3, 50)
        return mission('total(x, integers(1, N), x % m)', dict(N=N, m=m)), sum(x % m for x in range(1, N + 1)), dict(kinds=[kind])
    if kind == 'squares':
        m = rng.randint(5, 60); r = (rng.randrange(m) ** 2) % m
        return (mission('count(x, integers(1, N), (x * x) % m == r)', dict(N=N, m=m, r=r)),
                sum(1 for x in range(1, N + 1) if (x * x) % m == r), dict(kinds=[kind]))
    if kind == 'floor':
        k = rng.randint(2, 40)
        return mission('total(x, integers(1, N), x // k)', dict(N=N, k=k)), sum(x // k for x in range(1, N + 1)), dict(kinds=[kind])
    a, b = rng.sample(range(2, 30), 2)
    return (mission('count(x, integers(1, N), (x % a == 0) or (x % b == 0))', dict(N=N, a=a, b=b)),
            sum(1 for x in range(1, N + 1) if x % a == 0 or x % b == 0), dict(kinds=[kind]))


# ----------------------------------------------------------------------------------------- permutations (held out)

def permutations_task(rng, n=None):
    n = n if n is not None else rng.randint(8, 12)
    if rng.random() < 0.5:
        term = 'count(p, permutations(integers(1, n)), forall(i, integers(0, n - 2), abs(p[i] - p[i + 1]) != 1))'
        return mission(term, dict(n=n)), adjacent_reference(n), dict(kinds=['adjacent'])
    d = rng.randint(1, 3)
    term = 'count(p, permutations(integers(1, n)), forall(i, integers(1, n), (p[i - 1] != i) and (p[i - 1] != i + d)))'
    return mission(term, dict(n=n, d=d)), displacement_reference(n, d), dict(kinds=['displacement'])


def adjacent_reference(n):
    dp = {(1 << v, v): 1 for v in range(n)}
    for _ in range(n - 1):
        new = {}
        for (mask, last), ways in dp.items():
            for v in range(n):
                if not mask >> v & 1 and abs(v - last) != 1:
                    key = (mask | 1 << v, v)
                    new[key] = new.get(key, 0) + ways
        dp = new
    return sum(dp.values())


def displacement_reference(n, d):
    dp = {0: 1}
    for i in range(1, n + 1):                       # position i takes a value not equal to i or i + d
        new = {}
        for mask, ways in dp.items():
            for v in range(1, n + 1):
                if not mask >> (v - 1) & 1 and v != i and v != i + d:
                    key = mask | 1 << (v - 1)
                    new[key] = new.get(key, 0) + ways
        dp = new
    return dp.get((1 << n) - 1, 0)


MAKERS = dict(subsets=subsets_task, smallest=smallest_task, strings=strings_task,
              arithmetic=arithmetic_task, permutations=permutations_task)


def generate(seed, per_family, families=TRAINING):
    rng = random.Random(seed)
    out = []
    for fam in families:
        for i in range(per_family):
            m, ref, meta = MAKERS[fam](rng)
            out.append(dict(id=f'{fam}-{i:02d}', family=fam, mission=m, reference=ref, **meta))
    return out


def seed_for(salt, generation, batch, held_out=False):
    """Seeds are derived from a salt chosen at run time and recorded in the run log (PROTOCOL.md)."""
    text = f'{salt}|gen{generation}|batch{batch}|{"held" if held_out else "train"}'
    return int(hashlib.sha256(text.encode()).hexdigest()[:16], 16)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--seed', type=int, required=True)
    ap.add_argument('--per-family', type=int, default=5)
    ap.add_argument('--families', nargs='*', default=list(TRAINING), choices=FAMILIES)
    ap.add_argument('--out')
    a = ap.parse_args()
    tasks = generate(a.seed, a.per_family, a.families)
    text = json.dumps(tasks, indent=1)
    if a.out:
        open(a.out, 'w').write(text + '\n')
    else:
        print(text)


if __name__ == '__main__':
    main()
