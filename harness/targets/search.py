"""Find a costly learner decision, propose bounded edits and test one for adoption."""
from collections import Counter
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from harness.feedback import learner as L
from invent_sum import extend_fit

FORMAT = 'psolve/target-1'
SITES = ('equations', 'feedback')
SLOTS = 2


def proposals(site):
    """B programs over local counts only. No operation names or references."""
    if site == 'feedback':
        yield 2
        yield 'cases'
        yield 'attempt'
        for x in ('attempt', 'known'):
            for op in ('add', 'sub'):
                yield [op, x, 1]
    elif site == 'equations':
        yield 1
        for x in ('width', 'rows', 'attempt'):
            for a, b in ((x, 2), (2, x)):
                yield ['lt', a, b]
    else:
        raise ValueError('unknown site')


def state(edit=None):
    body = dict(format=FORMAT, parent=dict(feedback=1, equations=0), edit=edit)
    return dict(body, id=L.invention.digest(body))


def load(path):
    if path.stat().st_size > 4096:
        raise ValueError('oversized policy')
    data = json.loads(path.read_text())
    if not isinstance(data, dict):
        raise ValueError('invalid policy')
    canonical = L.invention.canonical
    if canonical(data) == canonical(state()):
        return None
    edit = data.get('edit')
    if (isinstance(edit, dict) and isinstance(edit.get('goal'), str)
            and 0 < len(edit['goal']) <= 128 and edit['goal'] != '*'):
        site = edit.get('site')
        for code in proposals(site):
            valid = state(dict(goal=edit['goal'], site=site, code=code))
            if canonical(data) == canonical(valid):
                return valid['edit']
    raise ValueError('invalid program, parent or digest')


class Targeted(L.Learner):
    """Only the experimental harness instantiates this lab. One fit per mission."""
    def __init__(self, problem, meter, edit, profile):
        super().__init__(problem, meter, L.PARENT)
        self.edit = edit
        self.profile = profile
        self.reuse = None
        self.saved = None

    def discover(self, goal, witness, candidates, verify, proof, **kwargs):
        if self.edit:
            if self.edit['goal'] != '*':
                self.m.pay('target_match')
            if self.edit['goal'] in (goal, '*'):
                if self.edit['site'] == 'feedback':
                    self.code = self.edit['code']
                else:
                    self.reuse = L.portfolio.formula(self.a, self.edit['code'])

        def timed(tree):
            before = self.m.paid
            error = verify(tree)
            if error is not None:
                self.profile['feedback'] += self.m.paid-before
            return error

        return super().discover(goal, witness, candidates, timed, proof, **kwargs)

    def fit(self, rows, width):
        start = self.m.paid
        if self.reuse is None:
            result = super().fit(rows, width)
        else:
            result = self.incremental(rows, width)
        self.profile['equations'] += self.m.paid-start
        return result

    def incremental(self, rows, width):
        self.m.pay('cache_decision', 3)
        active = self.apply(self.reuse, width=width, rows=len(rows), attempt=self.events[-1]['tested'])
        if not active:
            self.saved = None
            return super().fit(rows, width)
        # Retain a basis only within one fit. A changed prefix, changed width
        # or inconsistent system invalidates it. Never reuse a fitted answer.
        self.m.pay('snapshot', 1+len(rows)*(width+1))
        snapshot = tuple((tuple(row), rhs) for row, rhs in rows)
        offset, basis = 0, {}
        if self.saved is not None:
            old_width, previous, old_basis = self.saved
            self.m.pay('compare_prefix', 1+len(previous)*(width+1))
            if width == old_width and snapshot[:len(previous)] == previous:
                offset, basis = len(previous), old_basis
                self.profile['reused_rows'] += offset
        result = extend_fit(self.m, rows[offset:], width, basis)
        self.saved = None if result is None else (width, snapshot, basis)
        return result


def run(mission, edit=None, cap=L.CAP):
    profile = Counter()

    def factory(problem, meter, code):
        return Targeted(problem, meter, code, profile)

    row = L.run(mission, edit, cap, learner=factory)
    if row['status'] == 'answered':
        L.check(sum(profile[s] for s in SITES) <= row['fitting'], 'overlapping charges')
    return dict(row, profile=dict(profile))


def rank(rows):
    """Use observed goal names, never the generator's problem labels."""
    costs = Counter()
    for row in rows:
        if row['status'] == 'answered':
            for site in SITES:
                costs[row['goal'], site] += row['profile'].get(site, 0)
    sites = sorted(costs, key=lambda k: (-costs[k], k))
    return [dict(goal=g, site=s, work=costs[g, s]) for g, s in sites]


def improves(parent, trial):
    # The only quality signals here are internal proofs and agreement with
    # verified parent outputs. Never let a refusal look like a cheap success.
    if not parent or any(a['status'] != 'answered' or b['status'] != 'answered'
                         or a['value'] != b['value'] for a, b in zip(parent, trial, strict=True)):
        return False
    return sum(r['work'] for r in trial) < sum(r['work'] for r in parent)


def learn(practice, validation, limit=L.LIMIT, *, selected=None, runner=run):
    meter = L.Meter(limit)
    log = dict(ranking=[], proposals=[], decision='no gain')
    chosen = None

    def measure(missions, edit, phase):
        results = []
        for mission in missions:
            if meter.paid >= limit:
                raise L.Exhausted
            row = runner(mission, edit, min(L.CAP, limit-meter.paid))
            meter.pay(phase, row['work'])
            if meter.paid == limit:
                raise L.Exhausted
            results.append(row)
        return results

    try:
        base = measure(practice, None, 'diagnosis')
        meter.pay('rank', len(base)*len(SITES)*4)
        log['ranking'] = rank(base)
        order = [(r['goal'], r['site']) for r in log['ranking']]
        # Only the external control enumerates forced pairs. Use a common
        # tie order so the two chosen sites are the entire intervention.
        slots = order[:SLOTS] if selected is None else selected
        L.check(len(set(slots)) == min(SLOTS, len(order)) and set(slots) <= set(order), 'invalid sites')
        log['slots'] = sorted(slots)
        best, winner = 0, None
        for goal, site in log['slots']:
            # Only affected fits need re-execution. Account for one match
            # on every unaffected fit. Adoption replays the entire batch.
            pairs = [(m, r) for m, r in zip(practice, base, strict=True) if r.get('goal') == goal]
            missions, original = zip(*pairs)
            for code in proposals(site):
                edit = dict(goal=goal, site=site, code=code)
                meter.pay('proposal', len(L.invention.canonical(edit))+len(base))
                rows = measure(missions, edit, 'search')
                saving = sum(a['work']-b['work'] for a, b in zip(original, rows, strict=True))
                saving -= len(base)-len(original)
                eligible = improves(original, rows) and saving > 0
                log['proposals'].append(dict(edit=edit, saving=saving, eligible=eligible))
                if eligible and saving > best:
                    winner, best = edit, saving
        if winner:
            old = measure(validation, None, 'validation')
            new = measure(validation, winner, 'validation')
            log['finalist'] = winner
            log['validation'] = [sum(r['work'] for r in batch) for batch in (old, new)]
            if improves(old, new):
                chosen = winner
                log['decision'] = 'adopt'
            else:
                log['decision'] = 'rollback'
    except L.Exhausted:
        chosen = None
        log['decision'] = 'budget'
    L.check(meter.paid == sum(meter.count.values()) <= limit, 'training charges')
    return state(chosen), dict(log, work=meter.paid, ledger=dict(meter.count))
