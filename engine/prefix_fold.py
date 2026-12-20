"""Compile prefix constraints to a finite-state count over projected histories.

A state contains precisely the counters mentioned by the input predicates.
There is no sequence extrapolation. Retain multiplicity when histories merge.
"""
from collections import Counter, defaultdict

from own_cases import Run, Unsupported


def require(test):
    if not test:
        raise Unsupported('outside prefix grammar')


def independent(t, var, meter):
    meter.pay('prefix_scope')
    return t is not var and all(independent(x, var, meter) for x in t.args)


def count(program, meter):
    kind, seq, enum, _, condition = program.args
    domain = enum.args[0]
    require(kind.atom == 'count' and domain.op == 'term/dom_sequences')
    alphabet, length = domain.args
    require(alphabet.op == 'term/dom_integers')
    run = Run(meter)
    n = run.value(length, {})
    require(type(n) is int and n >= 0)
    meter.pay('prefix_space', n+1)
    symbols = run.finite(alphabet, {})
    checks = defaultdict(list)
    summaries = {}
    slots = {}

    def local(t, index):
        # Each update may read just the symbol at the current index, plus the
        # index and constants. No free variables, nested binders or whole reads.
        meter.pay('prefix_local')
        if t.op == 'term/index':
            require(t.args == (seq, index))
        elif t.op == 'term/var':
            require(t is index)
        else:
            require(t.op != 'prog/fold')
            for child in t.args:
                local(child, index)

    def extract(t, env, ends):
        meter.pay('prefix_compile')
        if t.op == 'prog/fold':
            op, index, source, body, pred = t.args
            require(op.atom in ('count', 'total') and index is not seq)
            d = source.args[0]
            require(d.op == 'term/dom_integers' and independent(d, seq, meter))
            lo, hi = [run.value(x, env) for x in d.args]
            require(type(lo) is type(hi) is int and lo == 0 and -1 <= hi < n)
            local(pred, index)
            local(body, index)
            key = op.atom, index, body, pred
            slots[t] = summaries.setdefault(key, len(summaries))
            ends.add(hi+1)
            return
        require(t is not seq)
        for child in t.args:
            extract(child, env, ends)

    def schedule(t, env):
        meter.pay('prefix_schedule')
        if t.op == 'term/and':
            for part in t.args:
                schedule(part, env)
        elif t.op == 'prog/fold' and t.args[0].atom == 'forall':
            _, var, source, _, pred = t.args
            require(var is not seq and source.args[0].op == 'term/dom_integers')
            for i in run.finite(source.args[0], env):
                schedule(pred, {**env, var.args[0].atom: i})
        else:
            ends = set()
            extract(t, env, ends)
            require(len(ends) <= 1)
            checks[next(iter(ends), 0)].append((t, env))

    schedule(condition, {})
    require(summaries)

    class Test(Run):
        def fold(self, t, env):
            return self.state[slots[t]]

    class Read:
        def __getitem__(self, j):
            require(j == i)
            return symbol

    test = Test(meter)

    def valid(state, step):
        test.state = state
        for t, env in checks.get(step, []):
            value = test.value(t, env)
            require(type(value) is bool)
            if not value:
                return False
        return True

    zero = (0,)*len(summaries)
    states = {zero: 1} if valid(zero, 0) else {}
    peak = len(states)
    for i in range(n):
        after = Counter()
        for symbol in symbols:
            delta = []
            for op, index, body, pred in summaries:
                env = {seq.args[0].atom: Read(), index.args[0].atom: i}
                ok = run.value(pred, env)
                if op == 'total' and ok is None:
                    ok = True
                require(type(ok) is bool)
                change = (1 if op == 'count' else run.value(body, env)) if ok else 0
                require(type(change) is int)
                delta.append(change)
            for state, ways in states.items():
                meter.pay('prefix_merge', 1+len(delta)+ways.bit_length()//64)
                key = tuple(x+y for x, y in zip(state, delta, strict=True))
                if valid(key, i+1):
                    after[key] += ways
        peak = max(peak, len(after))
        states = after
    meter.pay('prefix_result', len(states)+1)
    return sum(states.values()), dict(counters=len(summaries), peak=peak, length=n)
