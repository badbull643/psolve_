"""Failure-driven B synthesis. No reference input, Python evaluation or task labels.

The outer interpreter supplies proof obligations and composition rules. A repair
has to produce an executable B expression, pass its verifier and then actually
use that expression on the full instance. Probe, search and execution share
one task budget. A prior operation can only change enumeration order.
"""
import hashlib
import json

import own_cases as C
import portfolio
from psolve import base_objects as O
from psolve.universal_discovery import Meter, Exhausted


class Refusal(Exception):
    pass


def need(condition, reason):
    if not condition:
        raise Refusal(reason)


def canonical(data):
    return json.dumps(data, sort_keys=True, separators=(',', ':'))


def digest(data):
    return hashlib.sha256(canonical(data).encode()).hexdigest()


class Lab:
    def __init__(self, task, meter, prior=(), ablate=False):
        self.m = meter
        self.a = O.Arena(meter)
        self.task = self.a.unpack(O.Arena(meter).pack(task))
        self.run = C.Run(meter)
        self.memory = self.library = None
        self.representation = 'search'
        self.prior = prior
        self.ablate = ablate
        self.recipes = {}
        self.recalled = set()
        self.events = []
        self.detail = {}
        self.t = lambda op, *args: self.a.call('term/' + op, *args)

    def var(self, name):
        return self.t('var', self.a.datum(name))

    def const(self, x):
        return self.t('const', self.a.datum(x))

    def apply(self, term, **env):
        return self.run.value(term, env)

    def fit(self, rows, width):
        from invent_sum import fit
        return fit(self.m, rows, width)

    def feedback(self, failures, cases, violations):
        """Only an exhausted, empty stream can certify a candidate.

        Each violation supplies a key for the fitter, an ordinal and a
        diagnostic. Ordinary solving still refits after the first failure.
        """
        first = next(violations, None)
        if first is None:
            return None
        key, checked, error = first
        limit = self.batch_size(cases, checked, len(failures))
        if type(limit) is not int or not 1 <= limit <= cases:
            raise ValueError('invalid feedback limit')
        if key not in failures:
            failures.append(key)
        for _ in range(limit-1):
            more = next(violations, None)
            if more is None:
                break
            self.m.pay('additional_counterexample', 1+len(failures))
            if more[0] not in failures:
                failures.append(more[0])
        return error

    def batch_size(self, cases, checked, known):
        return 1

    def discover(self, goal, witness, candidates, verify, proof, *, adaptive=False):
        """Verifier returns None on success or an explicit counterexample.

        Reuse is by exact match against locally constructed, typed candidates.
        Never execute expressions supplied by an external file.
        """
        names = {row['id'] for row in self.prior if row.get('goal') == goal}
        event = dict(goal=goal, witness=witness, tested=0, rejected=[], accepted=False)
        self.events.append(event)
        start = self.m.paid
        if self.library is not None:
            self.library.begin(self, goal, witness)
        deferred = []

        def ordered():
            for tree in candidates:
                self.m.pay('candidate')
                packed = self.a.pack(tree)
                key = digest(packed)
                if adaptive or not names or key in names:
                    yield tree, packed, key
                else:
                    deferred.append((tree, packed, key))
            yield from deferred

        for tree, packed, key in ordered():
            event['tested'] += 1
            error = verify(tree)
            if error is None:
                event.update(id=key, program=packed, expression=O.show(tree), proof=proof,
                             reused=key in names and (not adaptive or tree in self.recalled), accepted=True, work=self.m.paid-start)
                if event.get('library', {}).get('matched'):
                    event['reused'] = True
                if tree in self.recipes:
                    event['coefficients'] = self.recipes[tree]
                if self.ablate:
                    raise Refusal('ablation: verified operation withheld')
                return tree
            if len(event['rejected']) < 12:
                event['rejected'].append(dict(expression=O.show(tree), counterexample=error))
        raise Refusal('no verified repair for ' + goal)


def prior_from(report):
    return [dict(goal=e['goal'], id=e['id'], coefficients=e.get('coefficients'))
            for route in report.get('routes', []) if route['name']=='invention'
            for e in route.get('evidence', {}).get('operations', []) if e.get('accepted')]


def route(ctx, cap):
    from invent_finite import repair_finite
    from invent_sum import repair_sum
    from invent_runs import repair_runs
    from invent_pairs import repair_pairs
    from invent_image import repair_image

    # Test the live incumbent on the real input. Its failure is the trigger.
    probe_cap = min(cap, 30000)
    probe = portfolio.route(ctx, probe_cap)
    if probe['status'] == 'candidate':
        probe['evidence']['incumbent'] = True
        return probe
    remaining = cap - probe['paid']
    m = Meter(max(0, remaining * 9 // 10))
    ev = dict(failure=probe['evidence'], probe_work=probe['paid'], operations=[], details={})
    outcome = dict(status='no_candidate', evidence=ev)
    try:
        if ctx.get('policies') is None:
            lab = Lab(ctx['task'], m, ctx['prior'], ctx['ablate'])
        else:
            from adaptive import Adaptive
            lab = Adaptive(ctx['task'], m, ctx['policies'], ctx['prior'], ctx['ablate'])
        lab.library = ctx.get('library')
        lab.task_digest = ctx.get('task_digest')
        ev.update(operations=lab.events, details=lab.detail)
        failures = probe['evidence']['attempts']
        need(any(r['status'] in ('unsupported', 'too_costly') for r in failures), 'no witnessed failure')
        reasons, queue = [], {}
        ev["triggers"] = []
        for attempt in failures:
            why = attempt.get('reason', '')
            kind = attempt['program'][0]
            costly = attempt['status'] == 'too_costly'
            if kind == 'shift' and (costly or why == 'no justified displacement'):
                queue.setdefault(repair_sum, attempt)
            if kind == 'fold':
                if costly:
                    queue.setdefault(repair_finite, attempt)
                if why == 'nonlocal fold' or costly:
                    queue.setdefault(repair_runs, attempt)
                if why.startswith('unbound variable') or why == 'indirect read':
                    queue.setdefault(repair_pairs, attempt)
            if kind == 'evaluate' and costly:
                queue.setdefault(repair_image, attempt)
        if ctx.get('memory') is not None and lab.task.op == 'term/count':
            import mask_cover
            import mask_relations
            lab.memory = ctx['memory']
            lab.observation = ctx.get('observation')
            # Exhaust the old repair queue first. The new interpreters share
            # one synthesizer, selected here by the type of the assignment.
            compiler = {'term/dom_tuples': mask_relations.tuples,
                        'term/dom_permutations': mask_cover.reciprocal}.get(lab.task.args[1].op)
            lab.representation = ctx.get('representation', 'search')
            if (lab.representation != 'off' and lab.task.args[1].op in
                    ('term/dom_sequences', 'term/dom_functions', 'term/dom_colourings')):
                from partition_search import represent
                compiler = represent
            if compiler:
                queue[compiler] = next(r for r in failures if r['status'] in ('unsupported', 'too_costly'))
            else:
                ev['details']['missing_representation'] = lab.task.args[1].op
        need(queue, 'no repair for observed failures')
        for repair, attempt in queue.items():
            ev['triggers'].append(dict(repair=repair.__name__, program=attempt['program'],
                                       reason=attempt.get('reason', attempt['status'])))
            try:
                answer = repair(lab)
                need(type(answer) is int and any(e['accepted'] for e in lab.events), 'missing derivation')
                outcome.update(status='candidate', answer=answer, kind='computed')
                break
            except (Refusal, C.Unsupported) as exc:
                ev['triggers'][-1]['declined'] = str(exc)
                reasons.append(str(exc))
                if ctx['ablate'] and any(e['accepted'] for e in lab.events):
                    break
        if outcome['status'] != 'candidate':
            outcome['reason'] = ' / '.join(reasons)
    except Exhausted:
        outcome['reason'] = 'synthesis or execution exhausted its share'
    except (C.Unsupported, Refusal, ZeroDivisionError, IndexError) as exc:
        outcome['reason'] = str(exc)
    ev['ledger'] = dict(m.count)
    outcome['paid'] = probe['paid'] + m.paid
    return outcome
