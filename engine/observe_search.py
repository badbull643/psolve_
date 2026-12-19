"""Diagnose conflicting observations and propose a new scalar feature."""
from collections import namedtuple
from itertools import chain

import observations as O

Example = namedtuple('Example', 'case step position frequency keep')


def examples(m, schedules):
    """Ask what read would fail if a single stored position were deleted.

    The demand for minimal storage supplies training decisions. No answer
    for the counting problem is needed. The runtime critic permits extras.
    """
    events = []
    for case, (n, rows, freq) in enumerate(schedules):
        uses = [[] for _ in range(n)]
        for row in rows:
            m.pay('training_use', 1+2*len(row))
            for j in row:
                uses[j].append(row)
        for k in range(n):
            for p in range(k+1):
                m.pay('deletion_probe', 1+sum(map(len, uses[p])))
                needed = any(j > k for row in uses[p] for j in row)
                events.append(Example(case, k, p, freq[p], needed))
    return events


def conflicts(m, events):
    """Report identical observable tuples requiring opposite decisions."""
    seen, pairs = {}, []
    for e in events:
        m.pay('compare_context', 4)
        key = e.step, e.position, e.frequency
        old = seen.setdefault(key, e)
        if old.keep != e.keep:
            pairs.append((old, e))
    return pairs


def fit(m, schedules, mode='guided'):
    """Use the same forms, order and exact comparison learner in both arms.

    Guided search rejects a candidate as soon as a witnessed collision
    survives the new feature. Plain search starts fitting immediately.
    """
    if mode not in ('guided', 'plain', 'unfiltered', 'scalar'):
        raise ValueError(mode)
    samples = [(n, *O.prepare(m, n, rows)) for n, rows in schedules]
    events = examples(m, samples)
    pairs = conflicts(m, events) if mode != 'plain' else []
    log = dict(mode=mode, events=len(events), collisions=len(pairs),
               features=0, screened=0, comparisons=0, attempts=[])
    if mode != 'plain':
        if not pairs:
            return None, dict(log, reason='no conflicting decisions observed')
        left, right = pairs[0]
        log['witness'] = [left._asdict(), right._asdict()]
        if mode == 'scalar':
            return None, dict(log, reason='incompatible scalar decisions')

    vm = O.Programs(m)
    tests = [(form, vm.decision(form)) for form in O.comparisons()]
    for form in O.features():
        m.pay('consider_observation')
        if mode == 'unfiltered' and form[0] != 'all':
            continue
        log['features'] += 1
        observation = vm.feature(form)
        cache = {}

        def value(e):
            m.pay('observe_lookup')
            key = e.case, e.position
            if key not in cache:
                rows = samples[e.case][1]
                cache[key] = vm.observe(observation, rows, e.position, e.frequency)
            return cache[key]

        rejected = next((i for i, (a, b) in enumerate(pairs) if value(a) == value(b)), None)
        event = dict(form=form, conflict=rejected)
        log['attempts'].append(event)
        if rejected is not None:
            log['screened'] += 1
            continue
        # Replay earlier counterexamples first in both arms.
        failures = {}
        for spec, program in tests:
            m.pay('consider_comparison')
            log['comparisons'] += 1
            bad = next((e for e in chain(failures, events)
                        if vm.decide(program, e.step, e.position, e.frequency, value(e)) != e.keep), None)
            if bad is None:
                rule = O.record(form, spec)
                log['resolved'] = [value(e) for e in pairs[0]] if pairs else []
                for n, rows, _ in samples:
                    O.plan(m, n, rows, rule, {})
                return rule, log
            failures[bad] = True
        event['counterexamples'] = [e._asdict() for e in failures]
    return None, dict(log, reason='no fit in grammar')


def investigate(m, schedule):
    """Look for a missing distinction using single edits to one read pattern.

    The edited schedules are internal probes, never changes to the mission.
    A collision establishes insufficiency for these two schedules together.
    """
    n, scopes = schedule
    rows, freq = O.prepare(m, n, scopes)
    original = examples(m, [(n, rows, freq)])
    baseline = {(e.step, e.position, e.frequency): e.keep for e in original}
    m.pay('index_decisions', len(original))
    probes = 0
    for i, row in enumerate(rows):
        for j, old in enumerate(row):
            for new in range(n):
                m.pay('propose_read', 1+len(row))
                if new in row:
                    continue
                replacement = tuple(sorted((*row[:j], new, *row[j+1:])))
                changed = (*rows[:i], replacement, *rows[i+1:])
                m.pay('change_read', len(rows)+len(row))
                probes += 1
                other = O.prepare(m, n, changed)
                for e in examples(m, [(n, *other)]):
                    m.pay('compare_probe')
                    key = e.step, e.position, e.frequency
                    if key in baseline and baseline[key] != e.keep:
                        return changed, dict(probes=probes, row=i, before=old, after=new)
    return None, dict(probes=probes, reason='no distinguishing single edit')


def discover(m, schedule, mode='guided'):
    """Probe one read pattern, synthesise on both patterns and recheck the fit."""
    changed, probe = investigate(m, schedule)
    if changed is None:
        return None, dict(mode=mode, reason=probe['reason'], probe=probe)
    rule, log = fit(m, [schedule, (schedule[0], changed)], mode)
    return rule, dict(log, probe=probe, changed=changed)
