"""Audited single-step restriction of V206 exact_op (via V210 scalar source).

No recursion or binder handling. Every operand must already be an explicit
literal of the declared type. No native whole-term evaluator.
"""
import operator
from fractions import Fraction as F
from .program_kernel import Invalid

# Daniel approved these elementary arithmetic operations plus truth/comparison.
# N is exact int/rational; B is the distinct Boolean type.
SIGNATURES = {
    'add': ('NN','N'), 'sub': ('NN','N'), 'mul': ('NN','N'),
    'div': ('NN','N'), 'eq': ('NN','B'), 'ne': ('NN','B'),
    'lt': ('NN','B'), 'le': ('NN','B'), 'and': ('BB','B'),
    'or': ('BB','B'), 'not': ('B','B')
}
OPS = {'add':operator.add, 'sub':operator.sub, 'mul':operator.mul,
       'eq':operator.eq, 'ne':operator.ne, 'lt':operator.lt, 'le':operator.le,
       'and':operator.and_, 'or':operator.or_, 'not':operator.not_}

def sort(v):
    if type(v) is bool:return 'B'
    if type(v) in (int,F):return 'N'
    raise Invalid('not an elementary scalar')

def step(op, v, meter):
    """Exactly one approved primitive and exact operand/result type check."""
    if op not in SIGNATURES:
        raise Invalid('unapproved elementary operation')
    ins, out = SIGNATURES[op]
    if ''.join(map(sort,v)) != ins:
        raise Invalid('primitive arity or operand type')
    meter.pay('elementary_step')
    # Fraction is the archived representation of exact arithmetic, not a
    # source of solver-visible gcd, numerator or denominator operations.
    if op == 'div':
        if v[1] == 0:raise Invalid('division by zero')
        r = F(v[0])/F(v[1])
    else:
        r = OPS[op](*v)
    if sort(r) != out:raise Invalid('foreign result type')
    if type(r) is F and r.denominator == 1:r = int(r)
    return r

def integer_literal(v):
    # Exact number representation type test; no divisibility calculation.
    return type(v) is int or type(v) is F and v.denominator == 1
