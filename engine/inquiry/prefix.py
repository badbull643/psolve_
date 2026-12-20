"""Search for an executable invariant. Certify a polynomial identity by degree."""
import own_cases as C
from psolve import b_laboratory as L
from .spaces import require


def degree(t, variable, meter):
    meter.pay('degree')
    if t is variable:
        return 1
    if t.op == 'term/const':
        v = t.args[0].atom
        require(type(v) is int and v.bit_length() <= 32, 'noninteger literal')
        return 0
    if t.op == 'lab/read':
        require(t.args[0].atom == 0, 'non-unary')
        return 1
    if t.op == 'lab/constant':
        return 0
    if t.op == 'term/neg':
        return degree(t.args[0], variable, meter)
    op = t.op.removeprefix('term/')
    require(op in L.OPS, 'non-polynomial')
    u, v = (degree(c, variable, meter) for c in t.args)
    require(op != 'div' or v == 0, 'nonconstant denominator')
    d = u+v if op == 'mul' else max(u, v)
    require(d <= 16, 'degree limit')
    return d


class Prefix:
    name = 'prefix'
    directions = (0,)

    def __init__(self, a, tree, target):
        self.a, self.m, self.tree = a, a.m, tree
        self.target = target
        self.x, dom, self.body, guard = target.args
        require(dom.op == 'term/dom_integers' and guard.op == 'term/const'
                and guard.args[0].atom is True, 'need unfiltered interval')
        self.degree = degree(self.body, self.x, self.m)
        self.scope = [self.name, self.degree]

    def at(self, x):
        return C.Run(self.m).value(self.body, {self.x.args[0].atom: x})

    def probes(self, direction, challenge=False):
        acc = 0
        if challenge:
            # Integrate backwards, away from all training sites.
            for x in range(0, -6, -1):
                acc -= self.at(x)
                self.m.pay('backward')
                yield x-1, acc
        else:
            for x in range(1, 9):
                acc += self.at(x)
                self.m.pay('forward')
                yield x, acc


def verify(space, p):
    m = space.m
    d = max(space.degree, degree(p, None, m))
    prev = L.run(m, p, (-1,))
    for x in range(d+1):
        v = L.run(m, p, (x,))
        m.pay('identity', 2)
        require(v-prev == space.at(x), 'difference identity failed')
        prev = v
    return d


def telescope(space, p, direction):
    d = verify(space, p)
    m = space.m
    target = C.plan(space.a, space.target)
    calls = 0
    endpoints = {}

    def evaluate(x):
        m.pay('prefix_cache')
        if x not in endpoints:
            endpoints[x] = L.run(m, p, (x,), {})
        return endpoints[x]

    class Reuse(C.Run):
        def fold(self, t, env):
            nonlocal calls
            if t is not target:
                return super().fold(t, env)
            m.pay('endpoints')
            calls += 1
            low, high = [self.value(r, env) for r in t.args[2].args[0].args]
            require(type(low) is type(high) is int, 'finite endpoints required')
            if high < low:
                return 0
            return evaluate(high)-evaluate(low-1)

    result = Reuse(m).value(C.plan(space.a, space.tree), {})
    require(calls, 'no invocation')
    return result, dict(proof='difference polynomial', degree_bound=d, distinct_sites=d+1, calls=calls)
