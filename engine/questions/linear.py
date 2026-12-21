"""Small rational systems. Each rejected fit carries a left-null vector."""
from fractions import Fraction


def pack(q):
    return [q.numerator, q.denominator]


def add_scaled(dst, src, q, m):
    if not q:
        return
    m.pay('linear_axpy', 1+len(src))
    for k,v in src.items():
        t = dst.get(k,0) + v*q
        if max(t.numerator.bit_length(),t.denominator.bit_length()) > 2048:
            raise ValueError('rational size limit')
        if t:
            dst[k] = t
        else:
            dst.pop(k,None)


def fit(columns, target, m):
    """Return a sparse solution or a separating combination of equations."""
    pivots = {}
    for i,b in enumerate(target):
        m.pay('linear_read', 1+len(columns))
        row = {j:Fraction(c[i]) for j,c in enumerate(columns) if c[i]}
        dual = {i:Fraction(1)}
        b = Fraction(b)
        while row:
            j = min(row)
            v = row[j]
            if j not in pivots:
                m.pay('linear_pivot', len(row)+len(dual)+1)
                pivots[j] = ({k:x/v for k,x in row.items()},b/v,{k:x/v for k,x in dual.items()})
                break
            prev,rhs,weights = pivots[j]
            add_scaled(row,prev,-v,m)
            add_scaled(dual,weights,-v,m)
            b -= v*rhs
        else:
            if b:
                return None,dual
    result = {}
    for j in sorted(pivots,reverse=True):
        row,b,_ = pivots[j]
        m.pay('linear_back',len(row))
        result[j] = b-sum(v*result[k] for k,v in row.items() if k!=j)
    return result,None


def dot(vector, column, m):
    m.pay('linear_pairing',1+len(vector))
    return sum(v*column[i] for i,v in vector.items())
