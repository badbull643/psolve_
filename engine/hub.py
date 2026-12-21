"""Opt-in coordination for a single task. Independent grading stays in entry."""
from copy import deepcopy
from dataclasses import dataclass, field
from typing import Any, Protocol

import interfaces
import own_cases
from psolve.base_objects import Arena, B
from psolve.universal_discovery import Exhausted, Meter


@dataclass(frozen=True)
class Witness:
    kind: str
    contract: str
    payload: Any
    source: str
    scope: tuple = ()


@dataclass(frozen=True)
class BObject:
    term: Any
    kind: str
    cost: int = 0
    guards: tuple = ()
    derivation: str = ''
    verified: bool = False


@dataclass
class PluginResult:
    status: str
    value: Any = None
    objects: list[BObject] = field(default_factory=list)
    witnesses: list[Witness] = field(default_factory=list)
    work: int = 0
    trace: dict = field(default_factory=dict)


def _key(x):
    """Typed structural identity. B nodes are interned in the job arena."""
    if isinstance(x, dict):
        return dict, frozenset((_key(k), _key(v)) for k, v in x.items())
    if isinstance(x, (tuple, list)):
        return type(x), tuple(map(_key, x))
    return type(x), x


class WitnessStore:
    """One job only. Source records provenance, not mathematical identity."""
    def __init__(self):
        self._groups = {}
        self._size = 0

    def __len__(self):
        return self._size

    def add(self, witness):
        group = self._groups.setdefault((witness.kind, witness.contract, witness.scope), {})
        key = _key(witness.payload)
        if key in group:
            return False
        group[key] = deepcopy(witness)
        self._size += 1
        return True

    def query(self, kind, contract, scope=()):
        group = self._groups.get((kind, contract, scope), {})
        return deepcopy(list(group.values()))

    def records(self):
        for group in self._groups.values():
            yield from group.values()

    def rejects(self, predicate, kind, contract, scope=()):
        return any(predicate(w.payload) for w in self.query(kind, contract, scope))


class SolverPlugin(Protocol):
    name: str

    def run(self, task: Any, arena: Arena, witnesses: WitnessStore,
            objects: list[BObject], meter: Meter, library: list) -> PluginResult: ...


@dataclass
class Job:
    """Only share this working memory between attempts on the same frozen task."""
    arena: Arena = field(default_factory=Arena)
    witnesses: WitnessStore = field(default_factory=WitnessStore)
    objects: list[BObject] = field(default_factory=list)
    seen: set = field(default_factory=set)


class UnifiedCoordinator:
    """Plugins share one arena, a per-job evidence store and a single ledger.

    Optional gate(plugin, round_index, allowance, meter) returns a smaller
    allowance or zero. Only verified projection predicates persist as hints.
    """
    def __init__(self, plugins: list[SolverPlugin], library=None, *, gate=None):
        self.plugins = tuple(plugins)
        self.library = list(library or ())
        self.gate = gate

    def solve(self, task, cap, max_rounds=3, *, job=None):
        if type(cap) is not int or cap < 0 or type(max_rounds) is not int or max_rounds < 1:
            raise ValueError('invalid budget or rounds')
        meter = Meter(cap)
        job = job if job is not None else Job()
        arena, seen = job.arena, job.seen
        self.witnesses = store = job.witnesses
        self.objects = objects = job.objects
        log = []

        def finish(status, **extra):
            return dict(status=status, work=meter.paid, ledger=dict(meter.count),
                        log=log, witnesses=len(store), objects=len(objects), **extra)

        for rnd in range(max_rounds):
            start = len(store) + len(objects)
            for i, plugin in enumerate(self.plugins):
                left = cap - meter.paid
                if not left:
                    return finish('too_costly')
                # Unused shares go to later plugins, including the last one.
                share = max(1, left // (len(self.plugins) - i))
                sub = Meter(share)
                previous_meter = arena.m
                arena.m = sub
                before = len(store), len(objects)
                try:
                    limit = self.gate(plugin, rnd, share, sub) if self.gate else share
                    if type(limit) is not int or not 0 <= limit <= share:
                        raise ValueError('invalid gate allowance')
                    sub.cap = max(sub.paid, limit)
                    if sub.paid == sub.cap:
                        result = PluginResult('skipped')
                    else:
                        result = plugin.run(task, arena, store, objects.copy(), sub, self.library)
                        # A native adapter may report separately metered work.
                        # Its receipt is inclusive. Never pay for the same work twice.
                        if type(result.work) is not int or result.work < 0:
                            raise ValueError('invalid plugin work')
                        if result.work > sub.paid:
                            sub.pay('external', result.work - sub.paid)
                except Exhausted:
                    result = PluginResult('too_costly')
                finally:
                    arena.m = previous_meter
                for kind, amount in sub.count.items():
                    meter.pay(f'{plugin.name}/{kind}', amount)
                for witness in result.witnesses:
                    store.add(witness)
                for obj in result.objects:
                    key = obj.kind, _key(obj.term), _key(obj.guards), obj.verified
                    if key not in seen:
                        seen.add(key)
                        objects.append(obj)
                log.append(dict(round=rnd, plugin=plugin.name, status=result.status,
                                work=sub.paid, budget=sub.cap, trace=result.trace,
                                new_witnesses=len(store)-before[0], new_objects=len(objects)-before[1]))
                if result.status == 'done':
                    return finish('done', value=result.value, winner=plugin.name)
            if len(store) + len(objects) == start or meter.paid == cap:
                break
        return finish('too_costly' if meter.paid == cap else 'unresolved')


def controller_gate(program, frames):
    """Supply actual V1 signals via frames(plugin, round_index, share).

    Return (depth_options, retry_signals). Either may be None. The controller
    ranks eligible budgets, never decides the truth of a claim.
    """
    import controller

    def gate(plugin, rnd, share, meter):
        options, retry = frames(plugin, rnd, share)
        if rnd and retry is not None:
            if controller.decide('delay', program['delay'], retry, meter) == 'skip':
                return 0
        if options is None:
            return share
        depth = controller.decide('rank', program['rank'], options, meter)
        return {'skip': 0, 'focus': share//4, 'broad': share//2, 'full': share}[depth]
    return gate


# A minimum live set is a stronger obligation than preserving all future reads.
MINIMAL = 'minimal_live_set/v1'


class _Projection(interfaces.Projection):
    def synthesize(self, indices, last, freq, library):
        self.m.pay('projection_scope', 1+len(indices))
        self.scope = tuple(indices)
        examples = []
        for witness in self.store.query('projection', MINIMAL, self.scope):
            self.m.pay('witness_check')
            row = witness.payload
            if type(row) is not tuple or len(row) != 4:
                continue
            k, pos, i, need = row
            if (all(type(v) is int for v in (k, pos, i)) and 0 <= pos <= k < len(indices)
                    and indices[pos] == i and need is (last[i] > k)):
                examples.append(row)
        self.stats['shared_examples'] = len(examples)
        start = self.m.paid
        rule = super().synthesize(indices, last, freq, library, examples=examples)
        self.rule_cost = self.m.paid - start
        return rule


class ProjectionPlugin:
    name = 'projection'

    def __init__(self, order='connected', forget=True, *, observation=None):
        self.order, self.forget, self.observation = order, forget, observation

    def run(self, task, arena, witnesses, objects, meter, library):
        if isinstance(task, dict):
            from inquiry.spaces import statement
            try:
                task = statement(arena, task)
            except (TypeError, KeyError, ValueError, IndexError) as err:
                return PluginResult('unsupported', trace=dict(reason=str(err)), work=meter.paid)
        p = _Projection(task, meter.cap-meter.paid, arena=arena)
        p.store = witnesses
        order = self.order
        if order == 'meta':
            order = next((o.term for o in objects if o.kind == 'elimination_order'), 'connected')
        result = PluginResult('unsupported', trace=p.stats)
        try:
            result.value = p.count(order, self.forget, library, self.observation)
            result.status = 'done'
        except Exhausted:
            result.status = 'too_costly'
        except (own_cases.Unsupported, ArithmeticError, KeyError, IndexError, TypeError, ValueError) as err:
            p.stats['reason'] = str(err)
        # A checked predicate remains useful even when counting was interrupted.
        new = p.witnesses[p.stats.get('shared_examples', 0):]
        result.witnesses = [Witness('projection', MINIMAL, row, self.name, p.scope) for row in new]
        if 'projection' in p.stats:
            form = p.stats['projection']
            result.objects.append(BObject(tuple(form), 'projection_rule', p.rule_cost,
                                          (MINIMAL, p.scope), self.name, True))
            if form not in library:
                library.append(list(form))
        result.work = meter.paid
        return result


class MissionPlugin:
    """Bridge existing mission-based workers without handing them the checker.

    The native entry points allocate private meters. Debit their entire receipt,
    including failed probes, before publishing any result. OpenLab predictions
    are conjectures and cannot finish an exact solve.
    """
    def __init__(self, name, state=None, *, prepared=None):
        if name not in ('meta', 'shape', 'openlab', 'psolve', 'inquiry'):
            raise ValueError('unknown mission plugin')
        if name == 'psolve' and state is None:
            raise ValueError('psolve requires a CP70 book')
        self.name, self.state, self.prepared = name, state, prepared

    def run(self, task, arena, witnesses, objects, meter, library):
        if isinstance(task, B):
            from psolve import base_engine
            term = arena.unpack(arena.pack(task))
            task = base_engine.mission(arena, base_engine.req(arena, 'evaluate', term, arena.datum({})))
        cap = meter.cap - meter.paid
        if cap <= 0:
            return PluginResult('too_costly', work=meter.paid)
        if self.name == 'meta':
            from meta import runtime
            row = runtime.attempt(task, self.state or runtime.initial(), cap, 'frozen',
                                  read_examples=True, prepared=self.prepared)
        elif self.name == 'shape':
            from shape import learn
            row = learn.run(task, self.state or learn.initial(), cap, 'frozen', prepared=self.prepared)
        elif self.name == 'inquiry':
            from inquiry import lab
            row = lab.attempt(task, self.state or lab.initial(), cap)
        elif self.name == 'openlab':
            from openlab import lab
            row, _ = lab.compete(task, self.state or lab.initial(), cap, 'frozen')
        else:
            import entry
            # Use CP70's existing proof replay with its bounded worker setting.
            row = entry.route_cp70(dict(mission=task, book=self.state, record='hub', policies={}), cap)
        meter.pay('native', row['paid'])
        ev = row.get('evidence', {})
        result = PluginResult('too_costly' if row['paid'] == cap else 'unsupported',
                              trace=dict(reason=row.get('reason'), evidence=ev), work=meter.paid)
        if self.name == 'meta' and 'order' in ev:
            # Even an over-budget contraction can suggest an order. Projection
            # checks the permutation and reconstructs every dependency itself.
            order = tuple(ev['order'])
            result.objects.append(BObject(order, 'elimination_order', row['paid'], derivation=self.name))
            result.witnesses = [Witness('projection', MINIMAL, example, self.name, order)
                                for example in ev.get('read_examples', ())]
        if self.name == 'openlab':
            result.witnesses = [Witness('probe', 'openlab/v1', tuple(w), self.name)
                                for w in ev.get('witnesses', ())]
            if row['status'] == 'candidate':
                result.objects.append(BObject(ev['program'], 'conjecture', row['paid'],
                                              derivation=self.name))
        elif row['status'] == 'candidate':
            result.status, result.value = 'done', row['answer']
            return result
        if result.objects or result.witnesses:
            result.status = 'progress'
        return result


def register(task, routes):
    """Avoid running the same CP70 or portfolio projection twice."""
    if task.op == 'term/exists':
        for i, method in enumerate(routes):
            if method['name'] == 'cp70-hypersection':
                routes[i] = dict(name='hub', run=route)
                return
    elif (task.op in ('term/count', 'term/total', 'term/minimum', 'term/maximum')
          and task.args[1].op in ('term/dom_integers', 'term/dom_sequences', 'term/dom_tuples')):
        routes.insert(0, dict(name='hub', run=route))


def route(ctx, cap):
    """New trials leave at least half the budget for the original routes."""
    task = ctx['task']
    if task.op == 'term/exists':
        plugins = [MissionPlugin('psolve', ctx['book'])]
    elif task.args[1].op == 'term/dom_integers':
        plugins = [MissionPlugin('shape')]
    else:
        plugins = [MissionPlugin('meta'), ProjectionPlugin('meta', observation=ctx.get('observation'))]
    state = ctx['state']
    library = state.value('projection_book') if 'projection_book' in state.entries else ()
    allowance = cap if task.op == 'term/exists' else cap//2
    result = UnifiedCoordinator(plugins, library).solve(ctx['mission'], allowance, max_rounds=1)
    if result['status'] == 'done' and type(result['value']) in (int, bool):
        return dict(status='candidate', paid=result['work'], answer=result.pop('value'),
                    kind='proved' if result['winner'] == 'psolve' else 'computed', evidence=result)
    return dict(status='no_candidate', paid=result['work'], reason=result['status'], evidence=result)
