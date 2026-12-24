"""The starting search order (docs/BASELINE.md, B6): compositions of the elementary operations, cheapest first.

Programs are built bottom-up by cost. A program is kept only if it is defined everywhere it is tried and behaves
differently from every cheaper program on the same inputs (observational equivalence); nothing else is rejected.
The functions that higher-order operations apply (map's, restrict's, until's, ...) are built the same way, in their
own context, where they are tried on sample arguments.

The order is data: `ORDER` gives each operation's cost (1 by default) and is a B object the engine may replace
(`order_b`). Named library operations (lib) join the operations, each call costing what the order says for it.

A task gives inputs and targets. The search returns the cheapest program matching every example; a `judge` may then
check it further (more examples, or the defining relation), and a counterexample it returns is added to the
examples before the search starts again.
"""
from fractions import Fraction
from itertools import product

from . import b3

ORDER = {op: 1 for op in b3.OPS}
LEAF = 1


def order_b(arena, order):
    return arena.datum(tuple(sorted(order.items())))


class Undefined(Exception):
    pass


def kind(vals):
    ts = {('B' if type(v) is bool else 'N' if type(v) in (int, Fraction) else 'T') for v in vals}
    return ts.pop() if len(ts) == 1 else 'A'


def key(vals):
    return tuple((type(v).__name__, v) for v in vals)


class Bank:
    """Programs of one context, by cost, with their values on the context's grid of trial points."""

    def __init__(self, points, uses_x, uses_acc):
        self.points = points                 # [(inputs, x, acc)]
        self.by_cost = {}
        self.seen = set()
        self.uses_x, self.uses_acc = uses_x, uses_acc

    def add(self, cost, prog, vals, keep_seen=True):
        k = key(vals)
        if k in self.seen:
            return False
        self.seen.add(k)
        self.by_cost.setdefault(cost, []).append((prog, vals, kind(vals)))
        return True


def evaluate(prog, points, lib, step_limit):
    out = []
    for inputs, x, acc in points:
        m = b3.Meter(step_limit)
        out.append(b3.run(prog, inputs, m, x, acc, lib))
    return out


def mentions(prog, leaf):
    """Whether leaf occurs free: the function arguments of higher-order operations bind x and acc."""
    if prog[0] == leaf:
        return True
    if prog[0] in ('in', 'k', 'x', 'acc'):
        return False
    if prog[0] == 'call':
        return any(mentions(a, leaf) for a in prog[2:])
    sig = b3.OPS[prog[0]][1]
    return any(mentions(a, leaf) for s, a in zip(sig, prog[1:]) if s not in 'FPG')


class Search:
    def __init__(self, examples, lib=None, order=None, max_cost=9, step_limit=4000, budget=2_000_000,
                 ops=None, constants=b3.CONSTANTS):
        self.examples = list(examples)            # [(inputs tuple, target)]
        self.lib = dict(lib or {})
        self.order = dict(order or ORDER)
        self.max_cost = max_cost
        self.step_limit = step_limit
        self.budget = budget
        self.spent = 0
        self.tried = 0
        self.ops = [o for o in (ops or b3.OPS) if o in self.order]
        self.constants = constants

    # -- the trial points of each context
    def samples(self):
        xs = set(range(-1, 6))
        for inputs, _ in self.examples:
            for v in inputs:
                if type(v) is tuple:
                    xs.update(c for c in v if type(c) is not tuple)
                elif type(v) is not bool:
                    xs.add(v)
        xs = sorted(xs, key=lambda v: (abs(v), v))[:8]
        return xs

    def contexts(self):
        ins = [e[0] for e in self.examples]
        xs = self.samples()
        top = [(i, None, None) for i in ins]
        fx = [(i, x, None) for i in ins for x in xs]
        fxacc = [(i, x, a) for i in ins for x in xs[:6] for a in xs[:6]]
        tuple_xs = [(i, c, None) for i in ins for v in i if type(v) is tuple for c in v]
        return dict(top=top, fx=fx, fxacc=fxacc)

    def leaves(self, ctx):
        n = len(self.examples[0][0])
        out = [('in', i) for i in range(n)]+[('k', c) for c in self.constants]
        if ctx in ('fx', 'fxacc'):
            out.append(('x',))
        if ctx == 'fxacc':
            out.append(('acc',))
        return out

    def run(self, target=None):
        """Bottom-up by cost; returns (program, cost) matching the targets, or None. One bank holds the programs
        of the x context (inputs and x, tried at every example and sample x); a program without x that matches
        the targets at every point is a solution. Fold bodies (with acc) have their own small bank."""
        pts = self.contexts()
        banks = dict(fx=Bank(pts['fx'], True, False), fxacc=Bank(pts['fxacc'], True, True))
        self.nx = len(self.samples())
        targets = [t for t, _ in [(t, None) for _, t in self.examples] for _ in range(self.nx)]
        tkey = key(targets)
        for cost in range(1, self.max_cost+1):
            for ctx in ('fxacc', 'fx'):
                bank = banks[ctx]
                for prog, parts in self.candidates(ctx, cost, banks):
                    self.tried += 1
                    self.spent += 1
                    if self.spent > self.budget:
                        return None
                    try:
                        vals = self.values(prog, parts, bank.points)
                    except b3.Undefined:
                        continue
                    if ctx == 'fx' and key(vals) == tkey and not mentions(prog, 'x'):
                        return prog, cost
                    bank.add(cost, prog, vals)
        return None

    def values(self, prog, parts, points):
        """Values at the points: from the parts' stored values for a first-order operation, else by running."""
        if parts is not None:
            h = prog[0]
            m = b3.Meter(self.step_limit*len(points))
            return [b3.apply(h, [pv[i] for pv in parts], m) for i in range(len(points))]
        return evaluate(prog, points, self.lib, self.step_limit)

    def candidates(self, ctx, cost, banks):
        """(program, parts) of exactly this cost in this context, built from cheaper kept ones. parts holds the
        arguments' values when the operation is first-order, so the program's own values follow directly."""
        if cost == LEAF:
            for leaf in self.leaves(ctx):
                yield leaf, None
            return
        ops = [(o, b3.OPS[o][1], self.order[o]) for o in self.ops]
        ops += [(('call', n), 'A'*a, self.order.get(('call', n), 1)) for n, (a, _) in self.lib.items()]
        for op, sig, oc in ops:
            rest = cost-oc
            if rest < len(sig):
                continue
            first = not isinstance(op, tuple) and op not in b3.HIGHER
            for split in compositions(rest, len(sig)):
                pools = []
                for s, c in zip(sig, split):
                    pools.append(self.pool(s, c, ctx, banks))
                    if not pools[-1]:
                        break
                else:
                    for args in product(*pools):
                        if isinstance(op, tuple):
                            yield ('call', op[1])+tuple(p for p, _ in args), None
                        else:
                            yield (op,)+tuple(p for p, _ in args), ([v for _, v in args] if first else None)

    def pool(self, sig, cost, ctx, banks):
        """Kept programs of this cost for an argument of this kind; F/P/G are functions built in fx / fxacc."""
        if sig in 'FP':
            items = banks['fx'].by_cost.get(cost, [])
            return [(p, v) for p, v, k in items if mentions(p, 'x') and (sig == 'F' or k == 'B')]
        if sig == 'G':
            items = banks['fxacc'].by_cost.get(cost, [])
            return [(p, v) for p, v, k in items if mentions(p, 'x') and mentions(p, 'acc')]
        items = banks[ctx].by_cost.get(cost, [])
        if sig == 'A':
            return [(p, v) for p, v, k in items]
        return [(p, v) for p, v, k in items if k == sig]


def compositions(n, k):
    """Ways to write n as an ordered sum of k positive parts."""
    if k == 1:
        if n >= 1:
            yield (n,)
        return
    for first in range(1, n-k+2):
        for rest in compositions(n-first, k-1):
            yield (first,)+rest


def synthesise(examples, pool, lib=None, order=None, max_cost=9, budget=2_000_000, rounds=6, judge=None, **kw):
    """Counterexample-guided: search on the examples, check on the pool (and the judge); add the first failing
    example and search again. Returns dict(program, cost, tried, examples) or dict(program=None, ...)."""
    ex = list(examples)
    tried = 0
    for _ in range(rounds):
        s = Search(ex, lib, order, max_cost, budget=budget-tried, **kw)
        got = s.run()
        tried += s.spent
        if got is None:
            return dict(program=None, tried=tried, examples=len(ex))
        prog, cost = got
        bad = None
        for inputs, want in pool:
            try:
                v = b3.run(prog, inputs, b3.Meter(kw.get('step_limit', 4000)*4), lib=lib)
            except b3.Undefined:
                v = None
            if v != want or type(v) is not type(want):
                bad = (inputs, want)
                break
        if bad is None and judge is not None:
            bad = judge(prog)
        if bad is None:
            return dict(program=prog, cost=cost, tried=tried, examples=len(ex))
        ex.append(bad)
    return dict(program=None, tried=tried, examples=len(ex))
