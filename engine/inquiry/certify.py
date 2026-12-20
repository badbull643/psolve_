"""Untrusted learned programs. Check completeness or replay a certificate on every use."""
from fractions import Fraction

import own_cases as C
from psolve import b_laboratory as L
from .spaces import Join, Placement, require


def affine_code(p, values, m):
    """Interpret a CP84 program symbolically in its second port q as u*q+v."""
    m.pay('symbolic_instruction')
    if p.op == 'lab/constant':
        return 0, p.args[0].atom
    if p.op == 'lab/read':
        i = p.args[0].atom
        return int(i == 1), values[i]
    u, v = affine_code(p.args[0], values, m)
    s, t = affine_code(p.args[1], values, m)
    m.pay('coefficient', 4)
    if p.op == 'add':
        return u+s, v+t
    if p.op == 'sub':
        return u-s, v-t
    if p.op == 'mul':
        require(not (u and s), 'nonlinear hypothesis')
        return u*t+s*v, v*t
    require(p.op == 'div' and not s and t, 'unproved denominator')
    return Fraction(u, t), Fraction(v, t)


def row(space, program, y):
    """Prove the learned graph is both sound and exhaustive, even outside probes."""
    values = space.fields(y)
    _, _, r, b, scale, d = values
    space.m.pay('specialize', 9)
    if space.mod and not 0 <= r < d:
        return None  # impossible remainder
    slope, base = affine_code(program, values, space.m)
    # sx+b = d*q+r, or sx+b = 0 for equality. Unique x for each q.
    require(scale*slope == d and scale*base+b == r, 'column identity failed')
    require(int(slope) == slope and int(base) == base and slope >= 0, 'nonintegral or descending')
    return int(slope), int(base)


def aggregate(space, program, direction):
    a, m = space.a, space.m
    lo, hi = space.lo, space.hi
    m.pay('buffer', hi-lo+1)
    values = [0]*(hi-lo+1)
    start, stop = space.start, space.stop
    emitted = 0
    low, high = space.low, space.high
    for y in range(start, stop+1):
        pair = row(space, program, y)
        if pair is None:
            continue
        step, base = pair
        if step:
            # Clip a proved affine image to both endpoints, including negative q.
            m.pay('clip', 4)
            xs = range(lo+(base-lo) % step, hi+1, step)
        else:
            xs = (base,) if lo <= base <= hi else ()
        for x in xs:
            m.pay('membership', 6)
            if low[0]*x+low[1] <= y <= high[0]*x+high[1]:
                w = 1
                if space.weight:
                    m.pay('payload', 4)
                    u, v, c = space.weight
                    w = u*x+v*y+c
                m.pay('accumulate')
                values[x-lo] += w
                emitted += 1

    target = C.plan(a, space.inner)
    key = space.x.args[0].atom

    class Replay(C.Run):
        def fold(self, t, env):
            if t is target:
                self.m.pay('lookup')
                return values[env[key]-lo]
            return super().fold(t, env)

    result = Replay(m).value(C.plan(a, space.tree), {})
    return result, dict(proof='affine image', rows=max(0, stop-start+1), emitted=emitted)


def obstruction(space, residual, direction):
    """A nonempty subset must have an extreme. Exhibit a refutation for every choice."""
    blocked = {}
    for pos, (k, i, j) in enumerate(space.edges):
        space.m.pay('refutation', 2)
        if i in residual and j in residual:
            for v in (i, j):
                x = direction if i == v else 1-direction
                y = direction if j == v else 1-direction
                if not space.holds(k, x, y):
                    blocked[v] = pos
    require(residual and set(blocked) == residual, 'incomplete obstruction')
    return dict(proof='no extreme', direction=direction, blockers=sorted(blocked.items()))


def assign(space, program, direction):
    """Use scores only for suggesting a witness or a subset to refute."""
    m, n = space.m, space.n
    m.pay('initialise', n)
    residual = set(range(n))
    data = [None]*n
    for rank in range(n):
        # Per-position vectors are regenerated on the surviving subproblem.
        m.pay('observations', len(residual)*2*len(space.ops))
        features = {v: [0]*(2*len(space.ops)) for v in residual}
        for k, i, j in space.edges:
            m.pay('incidence', 4)
            if i in residual and j in residual:
                features[i][2*k] += 1
                features[j][2*k+1] += 1
        choice = next((v for v in sorted(residual) if L.run(m, program, features[v]) == 0), None)
        if choice is None:
            return False, obstruction(space, residual, direction)
        data[choice] = space.lo + (n-1-rank if direction else rank)
        residual.remove(choice)
    m.pay('permutation_check', n)
    require(set(data) == set(range(space.lo, space.lo+n)), 'invalid witness')
    x, _, pred = space.tree.args
    ok = C.Run(m).value(C.plan(space.a, pred), {x.args[0].atom: tuple(data)})
    require(ok is True, 'witness rejected')
    return True, dict(proof='witness', assignment=data)


EXECUTE = {Join: aggregate, Placement: assign}
