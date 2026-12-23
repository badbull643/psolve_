"""Claim families with mixed quantifiers, for the step prover and the whole engine. Each family draws a claim with
random parameters and returns (term, expected answer); every expected answer is worked out here by hand-checked
mathematics, independently of the engine.
"""
import random


def above(rng):
    """for every a there is b with b*b > c*a + d."""
    c, d = rng.randint(1, 5), rng.randint(-5, 5)
    return f'forall(a,integers(None,None),exists(b,integers(None,None),b*b>{c}*a+{d}))', True


PRODUCTS = [('n*(n+1)', 2), ('n*(n+1)*(n+2)', 6), ('n**3-n', 6), ('n**2*(n**2-1)', 12), ('n*(n+1)*(2*n+1)', 6),
            ('n**5-n', 30), ('(n**2+n)*(n+2)', 3)]


def divisible(rng):
    """for every n there is k with P(n) = m*k, for a product that m always divides."""
    p, m = rng.choice(PRODUCTS)
    return f'forall(n,integers(None,None),exists(k,integers(None,None),{p}=={m}*k))', True


NOT_DIVISIBLE = [('n*n', 2), ('n*(n+1)', 3), ('n**3', 4), ('n**2+1', 2), ('n*(n+2)', 4)]


def indivisible(rng):
    """The same shape where m does not always divide: false."""
    p, m = rng.choice(NOT_DIVISIBLE)
    return f'forall(n,integers(None,None),exists(k,integers(None,None),{p}=={m}*k))', False


def square_floor(rng):
    """there is x such that for every y, y*y - 2*c*y + x >= 0 (x = c*c completes the square)."""
    c = rng.randint(-6, 6)
    return f'exists(x,integers(None,None),forall(y,integers(None,None),y*y-{2*c}*y+x>=0))', True


def bigger(rng):
    """for every n there is m > n with m % 2 == r."""
    r = rng.randint(0, 1)
    return f'forall(n,integers(None,None),exists(m,integers(None,None),m>n and m%2=={r}))', True


def dominate(rng):
    """for every a and b there is c at least a + s and at least b + t."""
    s, t = rng.randint(0, 3), rng.randint(0, 3)
    return (f'forall(a,integers(None,None),forall(b,integers(None,None),exists(c,integers(None,None),'
            f'c>=a+{s} and c>=b+{t})))'), True


def cancel(rng):
    """for every x and y there is z with c*x + d*y + z == e."""
    c, d, e = rng.randint(-4, 4), rng.randint(-4, 4), rng.randint(-9, 9)
    return (f'forall(x,integers(None,None),forall(y,integers(None,None),exists(z,integers(None,None),'
            f'{c}*x+{d}*y+z=={e})))'), True


def difference(rng):
    """every n is a difference of two squares: false (n = 2 is not)."""
    return 'forall(n,integers(None,None),exists(a,integers(None,None),exists(b,integers(None,None),a*a-b*b==n)))', False


def halves(rng):
    """for every n there is k with n == 2*k or n == 2*k + 1."""
    return 'forall(n,integers(None,None),exists(k,integers(None,None),n==2*k or n==2*k+1))', True


def no_root(rng):
    """there is no integer x with x*x == c for a non-square c > 1: the negation as a claim."""
    c = rng.choice([2, 3, 5, 6, 7, 8, 10, 11, 12])
    return f'forall(x,integers(None,None),exists(y,integers(None,None),x*x!={c}+0*y))', True


FAMILIES = dict(above=above, divisible=divisible, indivisible=indivisible, square_floor=square_floor, bigger=bigger,
                dominate=dominate, cancel=cancel, difference=difference, halves=halves, no_root=no_root)


def draw(seed, per_family):
    rng = random.Random(seed)
    out = []
    for name, make in FAMILIES.items():
        seen = set()
        tries = 0
        while sum(t['family'] == name for t in out) < per_family and tries < 50:
            tries += 1
            term, expected = make(rng)
            if term in seen:
                continue
            seen.add(term)
            out.append(dict(family=name, term=term, expected=expected))
    return out
