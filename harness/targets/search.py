"""Find a costly learner decision, propose bounded edits and test one for adoption."""
from collections import Counter
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from harness.feedback import learner as L
from adaptive import Adaptive, proposals, SITES

FORMAT = 'psolve/target-1'
SLOTS = 2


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


class Targeted(Adaptive):
    """Harness adapter for the same learner used in the live route."""
    def __init__(self, problem, meter, edit, profile):
        super().__init__(problem, meter, {edit['goal']: edit} if edit else {})
        self.profile = profile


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
