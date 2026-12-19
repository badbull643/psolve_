"""Online research on previously checked inventions. No answer or checker interface."""
import adaptive
import invention
import mask_programs
from own_cases import Unsupported
from psolve import base_objects as O, base_engine as B
from psolve.universal_discovery import Meter, Exhausted


def initial():
    return dict(format='psolve/continual-1', memory=mask_programs.memory(), prior=[],
                policies={}, samples={}, seen=0, book=None)


def validate(state):
    if state.get('format') != 'psolve/continual-1':
        raise ValueError('unknown engine state')
    for goal, edit in state['policies'].items():
        adaptive.validate(edit)
        if goal != edit['goal']:
            raise ValueError('policy scope mismatch')
    if 'vocabulary' in state:
        import vocabulary
        vocabulary.validate(state['vocabulary'])
    mask_programs.validate_memory(state['memory'])
    for key in ('improver', 'fixed_search'):
        if key in state:
            import evolution
            evolution.validate(state[key])


def operations(report):
    for route in report['routes']:
        if route['name'] == 'invention' and route.get('check') == 'pass':
            for op in route['evidence'].get('operations', []):
                if op.get('accepted'):
                    yield op


def remember(state, mission, report, book):
    """Save recipes only after an independent pass. Never cache a task answer."""
    if report['status'] != 'solved':
        return
    if report['solved_by'] == 'cp70-hypersection':
        state['book'] = book.snapshot()
    if report['solved_by'] != 'invention':
        return
    if not any(operations(report)):
        return
    state['seen'] += 1
    mask_programs.learn(state['memory'], report)
    for event in operations(report):
        goal = event['goal']
        if goal not in ('weighted coordinate partitions', 'forbidden mask'):
            record = dict(goal=goal, id=event['id'], coefficients=event.get('coefficients'),
                          source=report['task_digest'])
            state['prior'] = [record]+[r for r in state['prior'] if
                                       (r['id'], r['goal']) != (record['id'], goal)][:63]
        if goal not in adaptive.GOALS or event.get('reused') or goal in state['policies']:
            continue
        # Two distinct, independently checked fits form a practice/validation
        # pair. Save statements and operation digests, never reference grades.
        samples = state['samples'].setdefault(goal, [])
        if any(s['task'] == report['task_digest'] for s in samples):
            continue
        samples.append(dict(task=report['task_digest'], mission=mission, operation=event['id'],
                            work=event['work'], profile=event['profile']))
        del samples[:-2]


class Fitted(Exception):
    pass


class Replay(adaptive.Adaptive):
    """Stop when the existing mathematical verifier has accepted the operation."""
    def discover(self, *args, **kwargs):
        super().discover(*args, **kwargs)
        raise Fitted


def replay(sample, goal, edit, meter):
    from invent_image import repair_image
    from invent_runs import repair_runs
    from invent_sum import repair_sum
    from partition_search import represent
    methods = {'discrete primitive': repair_sum, 'future lower bound': repair_image,
               'run debit': repair_runs, 'weighted coordinate partitions': represent}
    arena = O.Arena(meter)
    statement = B.mission_task(arena, sample['mission'])
    task = B.freeze_params(arena, statement.args[0], arena.value(statement.args[1]))
    lab = Replay(task, meter, {goal: edit} if edit else {})
    try:
        methods[goal](lab)
    except Fitted:
        event = lab.events[-1]
        if event['goal'] == goal and event['id'] == sample['operation']:
            return event['work']+int(edit is not None)
    except (invention.Refusal, Unsupported):
        pass
    return None


def investigate(state, cap, remaining):
    """A planning estimate can prevent speculative work. Actual charges are hard caps."""
    if not cap or not remaining:
        return dict(decision='skip', reason='no research allowance or future jobs', work=0)
    options = []
    for goal, samples in state['samples'].items():
        if len(samples) != 2 or goal in state['policies']:
            continue
        practice, validation = samples
        for site in adaptive.SITES:
            cost = practice['profile'].get(site, 0)
            if cost:
                options.append((cost, goal, site))
    if not options:
        return dict(decision='skip', reason='need distinct checked fits', work=0)
    meter = Meter(cap)
    log = dict(decision='skip', trials=[])
    try:
        meter.pay('rank', len(options)*4)
        cost, goal, site = max(options)
        practice, validation = state['samples'][goal]
        # Approximate the future mix by the relative frequency of these
        # two cold fits among previously verified invention jobs.
        uses = remaining*2//max(2, state['seen'])
        estimate = practice['work']+validation['work']
        log.update(goal=goal, site=site, forecast=uses, estimate=estimate)
        if cost*uses <= estimate or cap < estimate:
            log['reason'] = 'insufficient expected reuse or budget'
        else:
            # Interleave edits to both sites. On cheaper fits also try an
            # expression derived from the current candidate number.
            candidates = []
            sites = [s for _, name, s in sorted(options, reverse=True) if name == goal]
            for target in sites:
                candidates.append(dict(goal=goal, site=target, code=next(adaptive.proposals(target))))
            if 'feedback' in sites and cap >= estimate + 2*practice['work']:
                for code in adaptive.proposals('feedback'):
                    if isinstance(code, list) and code[1] == 'attempt':
                        candidates.append(dict(goal=goal, site='feedback', code=code))
            # Rebuild the parent cold too. Historical trials may have paid
            # for failed recall attempts that do not belong to this edit.
            parent = replay(practice, goal, None, meter)
            winner, best = None, parent
            log['baseline'] = parent
            for edit in candidates:
                meter.pay('proposal', len(invention.canonical(edit)))
                work = replay(practice, goal, edit, meter)
                log['trials'].append(dict(edit=edit, work=work))
                if best is not None and work is not None and work < best:
                    winner, best = edit, work
            log['decision'] = 'reject'
            if winner:
                original = replay(validation, goal, None, meter)
                trial = replay(validation, goal, winner, meter)
                log.update(finalist=winner, validation=trial, validation_baseline=original)
                if original is not None and trial is not None:
                    gain = min(parent-best, original-trial)
                    log['projected_saving'] = gain*uses
                    if gain > 0 and gain*uses > meter.paid:
                        adaptive.validate(winner)
                        state['policies'][goal] = winner
                        log['decision'] = 'adopt'
            # No retry on the same evidence after inspecting validation.
            del state['samples'][goal]
    except Exhausted:
        log['decision'] = 'budget'
        if 'goal' in log:
            state['samples'].pop(log['goal'], None)
    return dict(log, work=meter.paid, ledger=dict(meter.count))
