"""Construct local experiments from failed B terms. No dependency on task IDs or references."""

import obligations
import own_cases as C
from psolve import base_engine, base_objects as B
from psolve.program_kernel import Invalid


class Decline(Exception):
    """An unsupported hypothesis or unproved application."""


def require(ok, why):
    if not ok:
        raise Decline(why)


def statement(a, mission):
    q = base_engine.mission_task(a, mission)
    return base_engine.freeze_params(a, q.args[0], a.value(q.args[1]))


def integer(t, m):
    v = C.Run(m).value(t, {})
    require(type(v) is int and v.bit_length() <= 48, 'bounded integer needed')
    return v


def interval(d, m):
    lo, hi = B.need(d, 'term/dom_integers', 2)
    return integer(lo, m), integer(hi, m)


def linear(t, axes, m):
    b, row = obligations.affine(t, axes, m)
    coeffs = tuple(row.get(i, 0) for i in range(len(axes))) + (b,)
    require(all(abs(v) < 2**40 for v in coeffs), 'oversized coefficient')
    return coeffs


def folds(node, m):
    m.pay('inspect')
    if node.op in C.BINDERS:
        yield node
    else:
        for c in node.args:
            yield from folds(c, m)


class Join:
    """Learn how to generate one column of a relation from other observed columns.

    Rows read (inner index, latent quotient, target, offset, scale, modulus).
    The generated column is the outer variable. The parent aggregate is opaque.
    """
    name = 'column'
    roots = {'term/count', 'term/total', 'term/exists', 'term/forall'}
    directions = (0,)

    def __init__(self, a, tree):
        m = self.m = a.m
        self.a, self.tree = a, tree
        x, dom, *parts = tree.args
        self.x = x
        self.lo, self.hi = interval(dom, m)
        require(self.lo <= self.hi, 'empty outer domain')
        nested = [t for part in parts for t in folds(part, m)]
        require(len(nested) == 1, 'need a single embedded fold')
        inner = self.inner = nested[0]
        require(inner.op in ('term/count', 'term/total'), 'non-additive fold')
        y, domain, *body = inner.args
        require(x is not y, 'shadowed variable')
        low, high = B.need(domain, 'term/dom_integers', 2)
        self.low, self.high = [linear(t, {x: 0}, m) for t in (low, high)]
        self.y = y
        self.weight = None
        if inner.op == 'term/total':
            self.weight = linear(body[0], {x: 0, y: 1}, m)
        left, right = B.need(body[-1], 'term/eq', 2)
        if right.op == 'term/mod':
            left, right = right, left
        self.mod = left.op == 'term/mod'
        if self.mod:
            left, den = left.args
            self.den = linear(den, {y: 0}, m)
            self.rhs = linear(right, {y: 0}, m)
        else:
            self.den = self.rhs = (0, 0)
            left = a.call('term/sub', left, right)
        self.scale, self.shift, self.bias = linear(left, {x: 0, y: 1}, m)
        require(self.scale != 0, 'column is not identifiable')
        self.start = min(self.bound(self.low, x0) for x0 in (self.lo, self.hi))
        self.stop = max(self.bound(self.high, x0) for x0 in (self.lo, self.hi))
        if self.mod:
            require(min(self.bound(self.den, z) for z in (self.start, self.stop)) > 0,
                    'need a positive modulus throughout')
        self.scope = [self.name, self.mod, list(self.den), list(self.rhs),
                      self.scale, self.shift, self.bias]

    @staticmethod
    def bound(line, x):
        return line[0]*x + line[1]

    def fields(self, y):
        return (y, 0, self.bound(self.rhs, y), self.shift*y+self.bias,
                self.scale, self.bound(self.den, y))

    def probes(self, direction, challenge=False):
        # Vary both coordinates on a small grid. Observe only rows satisfying
        # the original relation. No inverse function is used to make examples.
        rows = []
        for y in (range(9, 14) if challenge else range(1, 9)):
            _, _, r, b, s, d = self.fields(y)
            if self.mod and d <= 0:
                continue
            for x in range(-12, 22) if challenge else range(1, 19):
                self.m.pay('grid_experiment', 4)
                v = s*x+b
                if (v % d if self.mod else v) == r:
                    rows.append((y, v//d if self.mod else 0, r, b, s, d, x))
        require(len(rows) >= 4, 'insufficient local observations')
        return rows[::2] + rows[1::2]


class Placement:
    """Probe constraints under small interventions on a distinguished coordinate.

    For each operator, expose how often the coordinate occurs in each argument.
    Ask for the number of conflicts with its neighbours at a trial extreme.
    """
    name = 'placement'
    roots = {'term/exists'}
    directions = (0, 1)

    def __init__(self, a, tree):
        m = self.m = a.m
        self.a, self.tree = a, tree
        x, domain, pred = tree.args
        d, = B.need(domain, 'term/dom_permutations', 1)
        self.lo, hi = interval(d, m)
        self.n = hi-self.lo+1
        require(1 <= self.n <= 512, 'unsupported size')
        pairs = []
        for rel in obligations.clauses(pred):
            m.pay('constraint')
            negate = rel.op == 'term/not'
            node = rel.args[0] if negate else rel
            require(node.op in ('term/lt', 'term/le', 'term/ne', 'term/eq'), 'non-comparison')
            indices = []
            for t in node.args:
                var, idx = B.need(t, 'term/index', 2)
                require(var is x, 'foreign variable')
                i = integer(idx, m)
                require(0 <= i < self.n, 'out of range')
                indices.append(i)
            pairs.append(((node.op, negate), *indices))
        self.ops = sorted(set(k for k, _, _ in pairs))
        self.edges = [(self.ops.index(k), i, j) for k, i, j in pairs]
        self.scope = [self.name, [list(k) for k in self.ops]]

    def holds(self, k, x, y):
        op, negate = self.ops[k]
        return C.E.step(op[5:], (x, y), self.m) != negate

    def probes(self, direction, challenge=False):
        n = len(self.ops)*2
        rows = []
        # Isolated ports for training, mixed stars and higher multiplicities
        # for falsification. Evaluate each intervention with the elementary VM.
        for i in range(n):
            for j in range(n) if challenge else (i,):
                for weight in ((3, 4) if challenge else (0, 1, 2)):
                    features = [0]*n
                    bad = 0
                    for port in [i]*weight + ([j] if challenge else []):
                        self.m.pay('incident_experiment')
                        features[port] += 1
                        p = direction ^ (port % 2)
                        bad += not self.holds(port//2, p, 1-p)
                    rows.append((*features, bad))
        return rows


SPACES = (Join, Placement)
UNSUPPORTED = (Decline, C.Unsupported, Invalid, ValueError, ArithmeticError, IndexError, RecursionError)


def questions(a, tree):
    from .prefix import Prefix
    for cls in SPACES:
        if tree.op in cls.roots:
            try:
                yield cls(a, tree)
            except UNSUPPORTED:
                continue

    def visit(t):
        a.m.pay('subtask_site')
        if t.op == 'term/total':
            try:
                yield Prefix(a, tree, t)
            except UNSUPPORTED:
                pass
        for child in t.args:
            yield from visit(child)
    yield from visit(tree)
