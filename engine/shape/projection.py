"""Eliminate an inner integer variable constrained by affine inequalities.

The outer polynomial coordinate can still require partitioning. All branches
return to the same cover checker, including rounding and empty intersections.
"""
from inquiry.spaces import require
from .kernel import Question, bounds, combine, expression, number, poly


def project(node, var, x, n, m):
    inner, domain, guard = node.args
    require(inner is not var and domain.op=='term/dom_integers', 'inner interval')

    def value(t):
        return number(expression(t,var,x,n,m))

    def linear(t):
        """Represent t as a*j+b(t_outer), with a an integer constant."""
        m.pay('shape_project')
        if t is inner:
            return 1,(0,)
        if t.op == 'term/neg':
            a,b = linear(t.args[0])
            return -a,tuple(-v for v in b)
        if t.op not in ('term/add','term/sub','term/mul'):
            return 0,value(t)
        a,b = linear(t.args[0])
        c,d = linear(t.args[1])
        op = t.op[5:]
        if op == 'mul':
            require(not (a and c) and (not a or len(d)==1)
                    and (not c or len(b)==1), 'nonconstant inner slope')
            slope = a*d[0]+c*b[0]
        else:
            slope = a+c if op=='add' else a-c
        require(slope.bit_length()<=512, 'slope limit')
        return slope,combine(b,d,op,m)

    def nonnegative(p):
        low,high = bounds(p,n)
        if low < 0 <= high:
            raise Question('lt',p)
        return low >= 0

    def floor(p, d):
        if any(v%d for v in p[1:]):
            raise Question('floordiv',p,d)
        return poly([v//d for v in p])

    def constraints(t):
        m.pay('shape_constraint')
        if t.op=='term/and':
            for arg in t.args:
                yield from constraints(arg)
        elif t.op=='term/const' and type(t.args[0].atom) is bool:
            if not t.args[0].atom:
                yield 0,(1,)
        else:
            require(t.op in ('term/le','term/lt'), 'need conjunction of inequalities')
            a,b = linear(t.args[0])
            c,d = linear(t.args[1])
            diff = combine(b,d,'sub',m)
            if t.op=='term/lt':
                diff = combine(diff,(1,),'add',m)
            yield a-c,diff

    lo,hi = map(value,domain.args)
    for a,b in constraints(guard):
        # a*j+b <= 0. Flip and round explicitly for lower bounds.
        if a > 0:
            limit = floor(tuple(-v for v in b),a)
            if nonnegative(combine(hi,limit,'sub',m)):
                hi = limit
        elif a < 0:
            limit = tuple(-v for v in floor(tuple(-v for v in b),-a))
            if nonnegative(combine(limit,lo,'sub',m)):
                lo = limit
        elif not nonnegative(tuple(-v for v in b)):
            return (0,)
    width = combine(combine(hi,lo,'sub',m),(1,),'add',m)
    return width if nonnegative(width) else (0,)
