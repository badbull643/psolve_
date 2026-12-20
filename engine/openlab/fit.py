"""One optional research instrument. Ask if the output is in the span of
some generated signals. Emit ordinary VM code. No extrapolation privilege.
"""
from fractions import Fraction
from math import lcm
from .machine import need, size, Fault


def reduce_row(v, basis, m):
    for i, row in basis:
        if not v[i]:
            continue
        x = v[i]
        m.pay('open_eliminate', 2*len(row))
        for j,y in enumerate(row):
            v[j] -= x*y
            need(v[j].numerator.bit_length() + v[j].denominator.bit_length() <= 384)
    return v


def fit(signals, target, m):
    n, k = len(target), len(signals)
    need(2 <= n <= 64 and 0 < k <= 96)
    basis = []
    for j,(p,ys) in enumerate(signals):
        m.pay('open_row', n+k)
        v = list(map(Fraction,ys))+[Fraction(0)]*k
        v[n+j] = Fraction(1)
        reduce_row(v,basis,m)
        i = next((i for i in range(n) if v[i]),None)
        if i is None:
            continue
        if len(basis)+1 >= n:
            break
        m.pay('open_normalise', len(v))
        basis.append((i,[a/v[i] for a in v]))
        residual = reduce_row(list(map(Fraction,target))+[Fraction(0)]*k,basis,m)
        if not any(residual[:n]):
            weights = [-a for a in residual[n:]]
            scale = lcm(*(a.denominator for a in weights))
            need(scale.bit_length()<=256)
            terms = []
            used = []
            for (p,_),w in zip(signals,weights):
                if w:
                    c = int(w*scale)
                    terms.append(p if c==1 else c if p==1 else ['*',c,p])
                    used.append(p)
            if not terms:
                return 0,[]
            code = terms[0]
            for t in terms[1:]:
                code = ['+',code,t]
            if scale!=1:
                code = ['//',code,scale]
            m.pay('open_compile',size(code))
            return code,used
    raise Fault()
