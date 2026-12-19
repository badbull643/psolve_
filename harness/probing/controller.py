"""An experimental B policy for deciding whether and how to test an observation.

Policy code sees only first-fit diagnostics and candidate edits. The script
that measures transfer is separate. Each continuation is charged as if run
on its own. Shared fragments are computed once during policy training.
"""
from itertools import combinations, islice, permutations, product
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from harness.observations.trial import CAP, Meter, O, Exhausted
from observe_search import discover, fit
from own_cases import Unsupported
import portfolio as P

WIDTH = 8
DIAGNOSTICS = ('rows', 'shared', 'unused', 'collisions', 'probes', 'screened')
EDIT = ('old', 'new', 'frequency', 'span', 'distance')
LIMITS = (1, 2, 4, 8)


def gates():
    yield 1
    yield 0
    # Compare the syntax of two nodes without naming a winning operator.
    for op in ('eq', 'ne'):
        yield [op, 'outer', 'inner']
    for a, b in combinations(DIAGNOSTICS, 2):
        for op in ('lt', 'le'):
            yield [op, a, b]
            yield [op, b, a]
    for name in DIAGNOSTICS:
        for op in ('eq', 'ne'):
            yield [op, name, 0]


def ranks():
    yield 0  # preserve the input order
    yield 'disagreement'
    for field in EDIT:
        yield field
        yield ['sub', 0, field]
    for x, y in permutations(EDIT, 2):
        yield ['sub', x, y]


def policy(gate, rank, limit, pool='prefix'):
    return dict(gate=gate, rank=rank, limit=limit, pool=pool)


def actions():
    for rank, limit in product(ranks(), LIMITS):
        yield rank, limit, 'prefix'
        if rank != 0:
            yield rank, limit, 'full'


NEVER = policy(0, 0, 1)
FIXED = policy(1, 0, WIDTH)
RIVALS = policy(1, 'disagreement', WIDTH)


def alternatives():
    yield NEVER
    for (rank, limit, pool), gate in product(actions(), gates()):
        if gate != 0:
            yield policy(gate, rank, limit, pool)


def encode(p):
    return json.dumps(p, sort_keys=True, separators=(',', ':'))


def saveable(p):
    return dict(format='psolve/probe-1', policy=p, id=O.digest(p), parent=O.digest(FIXED))


def load(path):
    if path.stat().st_size > 2048:
        raise ValueError('oversized policy')
    data = json.loads(path.read_text())
    if type(data) is dict and 'policy' in data and data == saveable(data['policy']):
        key = encode(data['policy'])
        if any(key == encode(p) for p in alternatives()):
            return data['policy']
    raise ValueError('unknown policy or altered program')


def mutations(m, n, rows, previous, pool):
    """One-coordinate edits, optionally limited to the old prefix."""
    count = 0
    for i, row in enumerate(rows):
        for j, old in enumerate(row):
            for new in range(n):
                m.pay('try_edit', 1+len(row))
                if new in row:
                    continue
                updated = tuple(sorted((*row[:j], new, *row[j+1:])))
                changed = (*rows[:i], updated, *rows[i+1:])
                m.pay('mutate', 2*len(rows)+len(row))
                if changed != previous:
                    yield changed, old, new, updated
                    count += 1
                    if pool == 'prefix' and count == WIDTH:
                        return


def decisions(m, rule, n, rows):
    """Predictions only. Never call the read critic when ranking probes."""
    vm = O.Programs(m)
    feature, op = vm.feature(rule['feature']), vm.decision(rule['decision'])
    rows, freq = O.prepare(m, n, rows)
    values = [vm.observe(feature, rows, p, freq[p]) for p in range(n)]
    return [vm.decide(op, k, p, freq[p], values[p]) for k in range(n) for p in range(k+1)]


def rivals(m, rule, n, examples):
    """Find local alternatives consistent with every observed decision."""
    targets = [decisions(m, rule, n, rows) for rows in examples]
    found = []
    for form in O.features():
        m.pay('rival_syntax', 4)
        if sum(a != b for a, b in zip(form, rule['feature'])) != 1:
            continue
        alt = O.record(form, rule['decision'])
        if all(decisions(m, alt, n, rows) == y for rows, y in zip(examples, targets)):
            found.append(alt)
    return found


def score_edits(m, n, rows, previous, rule, edits, rank):
    if rank == 'disagreement':
        others = rivals(m, rule, n, [rows, previous])
        for changed, *_ in edits:
            pred = decisions(m, rule, n, changed)
            score = 0
            for other in others:
                trial = decisions(m, other, n, changed)
                m.pay('compare_predictions', len(pred))
                score += sum(x != y for x, y in zip(pred, trial))
            yield score
        return
    vm = O.Programs(m)
    program = P.formula(vm.a, rank)
    _, freq = O.prepare(m, n, rows)
    for _, old, new, updated in edits:
        m.pay('edit_attributes', 4+len(updated))
        yield vm.run.value(program, dict(old=old, new=new, frequency=freq[new],
                                        span=updated[-1]-updated[0], distance=abs(old-new)))


def trigger(m, gate, n, rows, rule, log):
    if gate in (0, 1):
        return bool(gate)
    vm = O.Programs(m)
    _, freq = O.prepare(m, n, rows)
    m.pay('gate_attributes', n+4)
    # Only equality comparisons use these two categorical identifiers.
    names = sorted({*rule['feature'][2:]})
    outer, inner = [names.index(x) for x in rule['feature'][2:]]
    env = dict(rows=len(rows), shared=sum(v > 1 for v in freq.values()), unused=n-len(freq),
               collisions=log['collisions'], probes=log['probe']['probes'],
               screened=log['screened'], outer=outer, inner=inner)
    return vm.run.value(P.formula(vm.a, gate), env) is True


class Episode:
    """Memoize identical subcomputations for paired comparisons on one input."""
    def __init__(self, n, rows):
        self.n = n
        self.rows = tuple(tuple(r) for r in rows)
        meter = Meter(CAP)
        self.rule, self.log = discover(meter, (n, self.rows))
        self.initial = self.spent = meter.paid
        self.previous = self.log.get('changed')
        self.cache = {}

    def fragment(self, key, method, *args):
        if key not in self.cache:
            m = Meter(CAP)
            result = method(m, *args)
            self.spent += m.paid
            self.cache[key] = result, m.paid
        return self.cache[key]

    def order(self, m, rank, pool):
        edits = list(mutations(m, self.n, self.rows, self.previous, pool))
        scores = list(score_edits(m, self.n, self.rows, self.previous, self.rule, edits, rank))
        m.pay('order_edits', len(edits)*max(1, len(edits).bit_length()))
        return [edits[i][0] for i in sorted(range(len(edits)), key=lambda i: -scores[i])]

    def check_one(self, m, changed):
        try:
            O.plan(m, self.n, changed, self.rule, {})
        except Unsupported:
            return False
        return True

    def refit(self, m, changed):
        return fit(m, [(self.n, r) for r in (self.rows, self.previous, changed)])[0]

    def gate(self, gate):
        if not self.rule:
            return False, 0
        return self.fragment(('gate', str(gate)), trigger, gate, self.n, self.rows, self.rule, self.log)

    def apply(self, program):
        gate, rank, limit = (program[k] for k in ('gate', 'rank', 'limit'))
        active, cost = self.gate(gate)
        used, rule, probes = self.initial+cost, self.rule, 0
        chosen = None
        if active:
            pool = program['pool']
            if rank == 0:
                generation = Meter(CAP)
                order = (e[0] for e in mutations(generation, self.n, self.rows, self.previous, pool))
            else:
                order, cost = self.fragment(('order', pool, str(rank)), self.order, rank, pool)
                used += cost
            for changed in islice(order, limit):
                ok, cost = self.fragment(('check', changed), self.check_one, changed)
                used += cost
                probes += 1
                if not ok:
                    chosen = changed
                    rule, cost = self.fragment(('refit', changed), self.refit, changed)
                    used += cost
                    break
            if rank == 0:
                used += generation.paid
                self.spent += generation.paid
        if used > CAP:
            raise Exhausted
        return dict(rule=rule, probes=probes, refit=chosen is not None, work=used)
