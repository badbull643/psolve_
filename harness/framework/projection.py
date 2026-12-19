"""Interventions on the existing finite fold. No changes to the solving policy."""
from itertools import permutations
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
import solve  # configure the same module paths as the solver
import entry
import interfaces as I
import own_cases as C
from psolve.universal_discovery import Exhausted, Meter

CAP = 1_000_000
MODES = ('retain', 'direct', 'book', 'cold', 'hidden', 'safe', 'relations', 'transfer')


def forms(relations):
    names = ('step', 'position', 'frequency')
    # The production scalar grammar with the last-read input withheld.
    yield ('lt', 'step', 'step')
    for op in ('eq', 'lt', 'le'):
        for x, y in permutations(names, 2):
            yield (op, x, y)
    if relations:
        for quantifier in ('forall', 'exists'):
            for op in ('eq', 'lt', 'le'):
                for x in names:
                    yield (quantifier, op, x, 'j')
                    yield (quantifier, op, 'j', x)


def compile_rule(arena, form):
    def var(x):
        return arena.call('term/var', arena.datum(x))
    op, x, y = form[-3:]
    tree = arena.call('term/'+op, var(x), var(y))
    if len(form) == 4:
        tree = arena.call('term/'+form[0], var('j'), var('peers'), tree)
    return C.plan(arena, tree)


def choose(arena, runner, scopes, order, freq, mode, prior):
    """Keep the candidates blind to last. The critic sees the clause scopes.

    In hidden mode we require the exact production labels. Otherwise we
    simulate forgetting and reject only a missing input at a scheduled read.
    Score safe programs by total stored coordinates, breaking ties by order.
    """
    m = runner.m
    pos = {i: k for k, i in enumerate(order)}
    ends = [[] for _ in order]
    peers = [set() for _ in order]
    exact = [set() for _ in order]
    relational = mode in ('relations', 'transfer')
    for scope in scopes:
        if not scope:
            continue
        m.pay('audit_schedule', 1+len(scope))
        end = max(pos[i] for i in scope)
        ends[end].append(scope)
        if relational:
            for i in scope:
                m.pay('audit_relation', len(scope))
                peers[i].update(pos[j] for j in scope if i != j)
        if mode == 'hidden':
            for i in scope:
                for k in range(pos[i], end):
                    m.pay('audit_label')
                    exact[k].add(i)
    peers = [tuple(sorted(s)) for s in peers]

    def predicate(rule):
        def keep(k, p, i):
            env = dict(step=k, position=p, frequency=freq[i])
            if relational:
                env['peers'] = peers[i]
            return runner.value(rule, env) is True
        return keep

    def assess(keep):
        cost, live = 0, set()
        for k, i in enumerate(order):
            live.add(i)
            for scope in ends[k]:
                m.pay('audit_read', 1+len(scope))
                if not live.issuperset(scope):
                    return None
            if mode == 'hidden':
                # Test every assigned position even after it was discarded,
                # matching the production verifier's exact per-cut contract.
                live = set(order[:k+1])
            m.pay('audit_cut', 1+len(live))
            live = {j for j in sorted(live) if keep(k, pos[j], j)}
            if mode == 'hidden' and live != exact[k]:
                return None
            cost += len(live)
        return cost

    options = forms(relational)
    if mode == 'transfer':
        if prior is None or tuple(prior) not in options:
            raise C.Unsupported('no transferable expression')
        options = [tuple(prior)]
    best = None
    for form in options:
        m.pay('audit_candidate')
        keep = predicate(compile_rule(arena, form))
        cost = assess(keep)
        if cost is not None and (best is None or cost < best[0]):
            best = cost, form, keep
            if mode == 'hidden':
                break
    if best is None:
        raise C.Unsupported('no accepted expression')
    return best


class Intervention(I.Projection):
    def __init__(self, task, mode, prior, cap):
        super().__init__(task, cap)
        self.mode, self.prior = mode, prior

    def synthesize(self, indices, last, freq, library):
        if self.mode == 'direct':
            def keep(k, p, i):
                self.m.pay('audit_direct')
                return k < last[i]
            return keep
        if self.mode in ('cold', 'book'):
            return super().synthesize(indices, last, freq, library)
        scopes = [c[0] for c in self.checks]
        cost, form, keep = choose(self.arena, self.r, scopes, indices, freq, self.mode, self.prior)
        self.stats.update(projection=form, retained=cost)
        return keep


def run(mission, mode, prior=None, cap=CAP, order='forward'):
    if mode not in MODES:
        raise ValueError(mode)
    a = entry.O.Arena(Meter(cap))
    q = entry.B.mission_task(a, mission)
    task = entry.B.freeze_params(a, q.args[0], a.value(q.args[1]))
    book = entry.STATE.load(entry.DEFAULT_STATE).value('projection_book') if mode == 'book' else ()
    p = Intervention(task, mode, prior, cap)
    value = None
    try:
        value = p.count(order, mode != 'retain', book)
        status = 'answered'
    except Exhausted:
        status = 'budget'
    except C.Unsupported as exc:
        if str(exc) not in ('no accepted expression', 'no transferable expression'):
            raise
        status = 'refused'
    if not 0 <= p.m.paid == sum(p.m.count.values()) <= cap:
        raise RuntimeError('work accounting')
    return dict(status=status, value=value, work=p.m.paid, rule=p.stats.get('projection'),
                peak=p.stats['peak'], retained=p.stats.get('retained'))
