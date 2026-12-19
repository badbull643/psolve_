"""Independent reference answers for Part A. Exact methods (DP, brute force or direct count), no engine code."""
from itertools import permutations, product, combinations
from math import comb, isqrt
import json, sys


def a01(n=40):
    # DP over elements, remembering whether k-1 and k-2 are chosen.
    dp = {(0, 0): 1}  # (chose k-1, chose k-2)
    for _ in range(n):
        new = {}
        for (p1, p2), c in dp.items():
            new[(0, p1)] = new.get((0, p1), 0) + c          # skip k
            if not p2:
                new[(1, p1)] = new.get((1, p1), 0) + c      # take k
        dp = new
    return sum(dp.values())


def a02(n=12):
    d = [1, 0]
    for k in range(2, n + 1):
        d.append((k - 1) * (d[-1] + d[-2]))
    return d[n]


def a03(n=12):
    # count paths staying on or below y = x
    f = {(0, 0): 1}
    for x in range(n + 1):
        for y in range(n + 1):
            if (x, y) == (0, 0) or y > x:
                continue
            f[(x, y)] = f.get((x - 1, y), 0) + f.get((x, y - 1), 0)
    return f[(n, n)]


def isprime(m):
    return m > 1 and all(m % d for d in range(2, isqrt(m) + 1))


def a04():
    n = 1
    while isprime(n * n + n + 41):
        n += 1
    return n


def a05():
    return sum(d for d in range(1, 2025) if 2024 % d == 0)


def a06():
    return sum(1 for k in range(1, 1001) if k % 2 and k % 3 and k % 5)


def a07(n=30):
    # exact: maximum antichain via brute force over chains is heavy; use bitmask branch and bound
    nums = list(range(1, n + 1))
    conflict = {a: {b for b in nums if b != a and (a % b == 0 or b % a == 0)} for a in nums}
    best = 0

    def go(i, chosen, banned, size):
        nonlocal best
        if size + (n - i) <= best:
            return
        if i == n:
            best = max(best, size)
            return
        a = nums[i]
        if a not in banned:
            go(i + 1, chosen | {a}, banned | conflict[a], size + 1)
        go(i + 1, chosen, banned, size)

    go(0, frozenset(), frozenset(), 0)
    return best


def a08():
    n = 1
    while sum(1 for d in range(1, n + 1) if n % d == 0) != 24:
        n += 1
    return n


def a09():
    return sum(1 for a in range(1, 10) for b in range(1, 10) for c in range(1, 10) if a + b + c == 20)


def a10():
    return sum(1 for s in combinations(range(1, 21), 5) if all(s[i + 1] - s[i] > 1 for i in range(4)))


def a11():
    # n + 10 | n^3 + 100 iff n + 10 | 900 (since n^3 + 100 = (n+10)(...) - 900); check a generous range directly
    return max(n for n in range(1, 5000) if (n ** 3 + 100) % (n + 10) == 0)


def a12():
    return sum(1 for n in range(1, 2027) if (n * n + 1) % 5 == 0)


def a13():
    return sum(1 for f in product(range(5), repeat=5) if all(f[f[x]] == x for x in range(5)))


def a14():
    return sum(1 for c in product(range(3), repeat=10) if all(c[i] != c[(i + 1) % 10] for i in range(10)))


def a15():
    n = 2
    while isqrt(s := n * (n + 1) * (2 * n + 1) // 6) ** 2 != s:
        n += 1
    return n


def a16(n=30):
    dp = [1, 0, 0]
    for k in range(1, n + 1):
        dp = [dp[r] + dp[(r - k) % 3] for r in range(3)]
    return dp[0]


if __name__ == '__main__':
    out = {f'A{i:02d}': globals()[f'a{i:02d}']() for i in range(1, 17)}
    # cross-checks of the large DPs against brute force at small sizes
    from itertools import chain
    for n in range(1, 13):
        brute = sum(1 for m in range(1 << n) if not any((m >> i) & 1 and (m >> (i + 2)) & 1 for i in range(n)))
        assert brute == a01(n), n
        assert sum(1 for p in permutations(range(n)) if all(p[i] != i for i in range(n))) == a02(n) if n <= 8 else True
        s = 0
        for m in range(1 << (2 * n)) if n <= 8 else []:
            pass
    for n in range(1, 8):
        brute = sum(1 for steps in product('RU', repeat=2 * n)
                    if steps.count('R') == n and all(steps[:i].count('U') <= steps[:i].count('R') for i in range(2 * n + 1)))
        assert brute == a03(n), n
    for n in range(1, 16):
        assert sum(1 for m in range(1 << n) if sum(i + 1 for i in range(n) if m >> i & 1) % 3 == 0) == a16(n)
    assert a07(12) == 6 and a07(10) == 5
    json.dump(out, sys.stdout, indent=1)
