"""Part B: fresh tasks in CP103's own request kinds, built the same way as CP86/integrated/panel.py datasets().

integer tasks: training rows are domain points with index % 3 != 1; grading uses every domain point.
recurrence tasks (integer kind): inputs (i, s[i-1], s[i-2], s[i-3]) for i in 3..11; graded by extending to 41 terms.
sequence tasks: 12-term prefix, forecast 5; graded on terms 12..16.
"""
from itertools import product
import json, sys

numbers = list(product(range(-3, 4), repeat=2))
bits = list(product(range(2), repeat=4))
edges = list(product(range(2), repeat=6))   # K4 edges 01,02,03,12,13,23

ARITH = [
    ('xy+y^2', lambda x, y: x * y + y * y),
    ('x^2+x+y', lambda x, y: x * x + x + y),
    ('xy^2', lambda x, y: x * y * y),
    ('2xy-x', lambda x, y: 2 * x * y - x),
    ('(x+y+1)^2', lambda x, y: (x + y + 1) ** 2),
    ('x^3-y', lambda x, y: x ** 3 - y),
    ('(x-2)(y+2)', lambda x, y: (x - 2) * (y + 2)),
    ('x^2y-y', lambda x, y: x * x * y - y),
]
LOGIC = [
    ('a==c', lambda a, b, c, d: int(a == c)),
    ('exactly one', lambda a, b, c, d: int(a + b + c + d == 1)),
    ('ad or bc', lambda a, b, c, d: int(a * d + b * c >= 1)),
    ('at least three', lambda a, b, c, d: int(a + b + c + d >= 3)),
    ('neither a nor d', lambda a, b, c, d: (1 - a) * (1 - d)),
    ('odd parity', lambda a, b, c, d: (a + b + c + d) % 2),
]
GRAPH = [
    ('degree2', lambda a, b, c, d, e, f: b + d + f),
    ('triangle013', lambda a, b, c, d, e, f: a * c * e),
    ('triangle count', lambda a, b, c, d, e, f: a * b * d + a * c * e + b * c * f + d * e * f),
    ('vertex0 isolated', lambda a, b, c, d, e, f: (1 - a) * (1 - b) * (1 - c)),
    ('has perfect matching', lambda a, b, c, d, e, f: int(a * f + b * e + c * d >= 1)),
]
CONSTRAINT = [
    ('x<y', lambda x, y: int(x < y)),
    ('x^2+y<2', lambda x, y: int(x * x + y < 2)),
    ('xy>=2', lambda x, y: int(x * y >= 2)),
    ('y<x^2-1', lambda x, y: int(y < x * x - 1)),
    ('x+2y<1', lambda x, y: int(x + 2 * y < 1)),
    ('x^2+y^2>4', lambda x, y: int(x * x + y * y > 4)),
]


def padovan(n):
    s = [1, 1, 1]
    while len(s) <= n:
        s.append(s[-2] + s[-3])
    return s[n]


def perrin(n):
    s = [3, 0, 2]
    while len(s) <= n:
        s.append(s[-2] + s[-3])
    return s[n]


def jacobsthal(n):
    s = [0, 1]
    while len(s) <= n:
        s.append(s[-1] + 2 * s[-2])
    return s[n]


def motzkin(n):
    m = [1, 1]
    while len(m) <= n:
        k = len(m)
        m.append(((2 * k + 1) * m[-1] + 3 * (k - 1) * m[-2]) // (k + 2))
    return m[n]


def nth_prime(n):
    ps, k = [], 2
    while len(ps) <= n:
        if all(k % p for p in ps if p * p <= k):
            ps.append(k)
        k += 1
    return ps[n]


SEQUENCES = [
    ('lazy caterer', lambda n: n * (n + 1) // 2 + 1),
    ('Jacobsthal', jacobsthal),
    ('Padovan', padovan),
    ('pentagonal', lambda n: n * (3 * n - 1) // 2),
    ('3^n-2^n', lambda n: 3 ** n - 2 ** n),
    ('n*2^n', lambda n: n * 2 ** n),
    ('2a+n', lambda n: 2 ** (n + 1) - n - 2),
    ('signed squares', lambda n: (-1) ** n * n * n),
    ('Motzkin', motzkin),
    ('primes', nth_prime),
    ('Perrin', perrin),
    ('n^3-n', lambda n: n ** 3 - n),
]


def build():
    rows = []   # (request, hidden target, meta)
    def add(family, name, domain, fn):
        xs = [list(x) for i, x in enumerate(domain) if i % 3 != 1]
        rows.append((dict(kind='integer', inputs=xs, outputs=[fn(*x) for x in xs]),
                     dict(type='table', points=[[list(x), fn(*x)] for x in domain]),
                     dict(family=family, name=name)))
    for fam, lst, dom in [('arithmetic', ARITH, numbers), ('logic', LOGIC, bits),
                          ('graph', GRAPH, edges), ('constraint', CONSTRAINT, numbers)]:
        for name, fn in lst:
            add(fam, name, dom, fn)
    for name, f in SEQUENCES:
        seq = [f(i) for i in range(41)]
        xs = [[i, *reversed(seq[i - 3:i])] for i in range(3, 12)]
        rows.append((dict(kind='integer', inputs=xs, outputs=seq[3:12]),
                     dict(type='recurrence', seq=seq), dict(family='recurrence', name=name)))
    for name, f in SEQUENCES:
        rows.append((dict(kind='sequence', prefix=[f(i) for i in range(12)], forecast=5, cap=3000),
                     dict(type='forecast', next=[f(i) for i in range(12, 17)]), dict(family='sequence', name=name)))
    return rows


if __name__ == '__main__':
    rows = build()
    json.dump([r[0] for r in rows], open('partb_requests.json', 'w'))
    json.dump([dict(target=r[1], **r[2]) for r in rows], open('partb_hidden.json', 'w'))
    print(len(rows), 'tasks')
