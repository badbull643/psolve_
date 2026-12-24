"""Numbers from scratch on B objects: every construction in docs/NUMBERS.md as a B3 program, run on the reference
interpreter (engine/genesis/b3.py) and compared with ordinary arithmetic.

No program here uses a number operation (add, sub, mul, div, lt, le) or a number constant as a quantity. A natural
is a tuple of marks, and a mark is the empty tuple. The only numerals in the programs are positions: child and drop
take 0 or 1 to mean "the first" or "the second" child, the selectors of a pair. Python's own arithmetic appears
only on the checking side, as the reference the programs are compared with.

    python3 harness/theory/number_tower.py          # a few seconds
"""
from fractions import Fraction
import math
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT/'engine'))
from genesis import b3                                  # noqa: E402

I0, I1, X, ACC = ('in', 0), ('in', 1), ('x',), ('acc',)
FIRST, SECOND = ('k', 0), ('k', 1)                      # positions, not quantities
NO = ('k', False)


def call(name, *args):
    return ('call', name)+args


def first(t):
    return ('child', t, FIRST)


def second(t):
    return ('child', t, SECOND)


# ---------------------------------------------------------------- the programs, with no numbers
EMPTY = ('restrict', NO, I0)                            # keep none of in0's children: ()
LIB = {}


def define(name, arity, body):
    LIB[name] = (arity, body)
    return body


# Naturals: a natural is a tuple of marks; a mark is ().
define('empty', 1, ('restrict', NO, I0))
define('mark', 1, call('empty', I0))                     # the empty tuple, used as a mark
define('nonempty', 1, ('not', ('same', I0, call('empty', I0))))
define('succ', 1, ('push', I0, call('mark', I0)))                                        # combine
define('add', 2, ('join', I0, I1))                                                     # combine
define('rest', 1, ('drop', I0, FIRST))                                                 # separate: one mark less
# drain: remove a mark from both sides while both have one (repeat, separate, compare)
define('drain', 2, ('until', ('and', call('nonempty', first(X)), call('nonempty', second(X))),
                    ('pair', call('rest', first(X)), call('rest', second(X))), ('pair', I0, I1)))
define('le', 2, ('not', call('nonempty', first(call('drain', I0, I1)))))                 # a runs out first
define('sub', 2, first(call('drain', I0, I1)))                                          # a - b, for b <= a
define('mul', 2, ('fold', ('join', ACC, I1), call('empty', I0), I0))                    # a copy of b per mark of a
define('one', 1, call('succ', call('empty', I0)))
define('pow', 2, ('fold', call('mul', ACC, I0), call('one', I0), I1))                   # multiply by a, b times
# remainder and quotient: take b away while at least b is left
define('mod', 2, ('until', call('le', I1, X), call('sub', X, I1), I0))
define('divmod', 2, ('until', call('le', I1, first(X)),
                     ('pair', call('sub', first(X), I1), call('succ', second(X))),
                     ('pair', I0, call('empty', I0))))
define('quot', 2, second(call('divmod', I0, I1)))
define('gcd', 2, first(('until', call('nonempty', second(X)), ('pair', second(X), call('mod', first(X), second(X))),
                        ('pair', I0, I1))))

# Integers: a pair (a, b) of naturals, read a - b. The class of a pair is found by cancelling: drain both sides.
define('norm', 1, call('drain', first(I0), second(I0)))                                  # abstract: cancel
define('zadd', 2, ('pair', call('add', first(I0), first(I1)), call('add', second(I0), second(I1))))
define('zneg', 1, ('reverse', I0))                                                       # permute: swap the pair
define('zmul', 2, ('pair', call('add', call('mul', first(I0), first(I1)), call('mul', second(I0), second(I1))),
                   call('add', call('mul', first(I0), second(I1)), call('mul', second(I0), first(I1)))))
define('zeq', 2, ('same', call('norm', I0), call('norm', I1)))
define('zabs', 1, call('add', first(call('norm', I0)), second(call('norm', I0))))
# an integer times a natural, and an integer divided exactly by a natural
define('zscale', 2, ('pair', call('mul', first(I0), I1), call('mul', second(I0), I1)))
define('zquot', 2, ('pair', call('quot', first(call('norm', I0)), I1), call('quot', second(call('norm', I0)), I1)))

# Rationals: a pair (p, q), p an integer and q a nonempty natural; cancelled by their common divisor.
define('qnorm', 1, ('pair', call('zquot', first(I0), call('gcd', call('zabs', first(I0)), second(I0))),
                    call('quot', second(I0), call('gcd', call('zabs', first(I0)), second(I0)))))
define('qadd', 2, ('pair', call('zadd', call('zscale', first(I0), second(I1)), call('zscale', first(I1), second(I0))),
                   call('mul', second(I0), second(I1))))
define('qmul', 2, ('pair', call('zmul', first(I0), first(I1)), call('mul', second(I0), second(I1))))
define('qeq', 2, ('same', call('qnorm', I0), call('qnorm', I1)))
# the reciprocal swaps numerator and denominator (permute), carrying the sign to the new numerator
define('qinv', 1, ('pair', ('pair', ('choose', call('nonempty', first(call('norm', first(I0)))), second(I0),
                                    call('empty', I0)),
                            ('choose', call('nonempty', first(call('norm', first(I0)))), call('empty', I0),
                                       second(I0))),
                   call('zabs', first(I0))))

# A real, as a rule: n marks |-> a rational within 1/n. The square root of 2: the largest a with a*a <= 2*n*n.
define('sqrt2', 1, ('pair', ('pair', ('until', call('le', call('mul', call('succ', X), call('succ', X)),
                                                    call('add', call('mul', I0, I0), call('mul', I0, I0))),
                                      call('succ', X), call('empty', I0)),
                             call('empty', I0)),
                    I0))
# adding two reals given as rules: at n, add their approximations at 2n (each within 1/(2n))
define('radd_sqrt2', 1, call('qadd', call('sqrt2', call('add', I0, I0)), call('sqrt2', call('add', I0, I0))))

# Binary: the remainders mod 2, a change of coordinates built from divmod (transform family)
define('two', 1, call('succ', call('one', I0)))
define('bits', 1, second(('until', call('nonempty', first(X)),
                          ('pair', call('quot', first(X), call('two', I0)),
                           ('push', second(X), call('mod', first(X), call('two', I0)))),
                          ('pair', I0, call('empty', I0)))))


# ---------------------------------------------------------------- the checking side: ordinary arithmetic
def nat(n):
    return ((),)*n


def num(t):
    return len(t)


def zint(z):
    return (nat(z), ()) if z >= 0 else ((), nat(-z))


def zval(p):
    return len(p[0])-len(p[1])


def qval(r):
    return Fraction(zval(r[0]), len(r[1]))


def qrat(f):
    return (zint(f.numerator), nat(f.denominator))


def run(name, *args):
    return b3.run(call(name, *[('in', i) for i in range(len(args))]), tuple(args), b3.Meter(10**8), lib=LIB)


def no_quantities():
    """The programs use no number operation, and number constants only as positions of child and drop."""
    bad = []

    def go(p, name, pos_ok=False):
        h = p[0]
        if h == 'k':
            if type(p[1]) is int and not pos_ok:
                bad.append((name, p))
            return
        if h in ('in', 'x', 'acc'):
            return
        if h in ('add', 'sub', 'mul', 'div', 'lt', 'le', 'eq', 'ne', 'range', 'iterate'):
            bad.append((name, h))
        args = p[2:] if h == 'call' else p[1:]
        for i, a in enumerate(args):
            go(a, name, pos_ok=h in ('child', 'drop') and i == 1)
    for name, (_, body) in LIB.items():
        go(body, name)
    return bad


def main():
    t0 = time.time()
    rows = []

    def check(label, cases, f, want):
        ok = sum(f(*c) == want(*c) for c in cases)
        rows.append((label, ok, len(cases)))
    N = range(0, 9)
    pairs = [(a, b) for a in N for b in N]
    check('naturals: a + b', pairs, lambda a, b: num(run('add', nat(a), nat(b))), lambda a, b: a+b)
    check('naturals: a <= b', pairs, lambda a, b: run('le', nat(a), nat(b)), lambda a, b: a <= b)
    check('naturals: a - b (b <= a)', [(a, b) for a, b in pairs if b <= a],
          lambda a, b: num(run('sub', nat(a), nat(b))), lambda a, b: a-b)
    check('naturals: a * b', pairs, lambda a, b: num(run('mul', nat(a), nat(b))), lambda a, b: a*b)
    check('naturals: a ** b', [(a, b) for a in range(0, 5) for b in range(0, 5)],
          lambda a, b: num(run('pow', nat(a), nat(b))), lambda a, b: a**b)
    check('naturals: a % b, a // b', [(a, b) for a in range(0, 25) for b in range(1, 7)],
          lambda a, b: (num(run('mod', nat(a), nat(b))), num(run('quot', nat(a), nat(b)))),
          lambda a, b: (a % b, a//b))
    check('naturals: gcd(a, b)', [(a, b) for a in range(0, 16) for b in range(0, 16) if a or b],
          lambda a, b: num(run('gcd', nat(a), nat(b))), math.gcd)
    Z = range(-5, 6)
    zz = [(a, b) for a in Z for b in Z]
    check('integers: a + b', zz, lambda a, b: zval(run('zadd', zint(a), zint(b))), lambda a, b: a+b)
    check('integers: a * b', zz, lambda a, b: zval(run('zmul', zint(a), zint(b))), lambda a, b: a*b)
    check('integers: -a is the swapped pair', [(a,) for a in Z], lambda a: zval(run('zneg', zint(a))), lambda a: -a)
    # the quotient: every pair (m, n) lands in the class of m - n, and equal classes are equal integers
    pz = [(m, n) for m in range(0, 7) for n in range(0, 7)]
    check('integers: (m, n) ~ (m2, n2) iff m - n = m2 - n2', [(p, q) for p in pz[::5] for q in pz[::3]],
          lambda p, q: run('zeq', (nat(p[0]), nat(p[1])), (nat(q[0]), nat(q[1]))),
          lambda p, q: p[0]-p[1] == q[0]-q[1])
    check('integers: one class per value, by group then cancel', [(0,)],
          lambda _: len(b3.run(('group', call('norm', X), I0), (tuple((nat(m), nat(n)) for m, n in pz),),
                               b3.Meter(10**8), lib=LIB)),
          lambda _: len({m-n for m, n in pz}))
    Q = [Fraction(p, q) for p in range(-4, 5) for q in range(1, 5)]
    qq = [(x, y) for x in Q[::2] for y in Q[::3]]
    check('rationals: x + y', qq, lambda x, y: qval(run('qadd', qrat(x), qrat(y))), lambda x, y: x+y)
    check('rationals: x * y', qq, lambda x, y: qval(run('qmul', qrat(x), qrat(y))), lambda x, y: x*y)
    check('rationals: lowest terms', [(x,) for x in Q], lambda x: run('qnorm', (zint(2*x.numerator), nat(2*x.denominator))),
          lambda x: qrat(x))
    check('rationals: 1/x is the swapped pair', [(x,) for x in Q if x], lambda x: qval(run('qinv', qrat(x))),
          lambda x: 1/x)
    ns = range(1, 9)
    check('reals: the rule for sqrt 2 is within 1/n', [(n,) for n in ns],
          lambda n: abs(qval(run('sqrt2', nat(n)))-Fraction(math.isqrt(2*n*n*10**12), 10**6*n)) <= Fraction(1, n),
          lambda n: True)
    check('reals: sqrt2 + sqrt2 against 2 * sqrt2, within 2/n at every n tried', [(n,) for n in ns],
          lambda n: abs(qval(run('radd_sqrt2', nat(n)))-2*qval(run('sqrt2', nat(n)))) <= Fraction(2, n),
          lambda n: True)
    check('binary: the remainders mod 2, read back', [(n,) for n in range(0, 40)],
          lambda n: sum(len(b) << i for i, b in enumerate(run('bits', nat(n)))), lambda n: n)
    bad = no_quantities()
    print(f'{"construction":64s} agree')
    for label, ok, n in rows:
        print(f'{label:64s} {ok}/{n}')
    print(f'\nnumber operations or quantities in the programs: {bad or "none"}')
    print(f'{len(LIB)} programs, {sum(n for _, _, n in rows)} checks, {time.time()-t0:.1f} s')
    return all(ok == n for _, ok, n in rows) and not bad


if __name__ == '__main__':
    sys.exit(0 if main() else 1)
