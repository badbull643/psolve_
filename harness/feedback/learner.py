"""Bounded edits to the learner's counterexample collection rule."""
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from harness.observations.trial import CAP, Meter, task, check
import invention
import portfolio
from invent_image import repair_image
from invent_runs import repair_runs
from invent_sum import repair_sum
from partition_search import represent
from psolve.universal_discovery import Exhausted

LIMIT = 10_000_000
INPUTS = ('cases', 'checked', 'known', 'attempt')
CONSTANTS = (1, 2, 4, 8)
PARENT = 1
FORMAT = 'psolve/feedback-1'


def edits(parent):
    """Replace a leaf, then grow the best program by one more operation."""
    if parent == PARENT:
        yield from (*CONSTANTS[1:], *INPUTS)
    for x in (1, 2, *INPUTS):
        yield ['add', parent, x]
        yield ['sub', parent, x]
    yield ['floordiv', parent, 2]
    yield ['mul', parent, 2]


def record(program, parent):
    body = dict(format=FORMAT, base=PARENT, parent=parent, program=program)
    return dict(body, id=invention.digest(body))


def load(path):
    if path.stat().st_size > 4096:
        raise ValueError('oversize controller')
    data = json.loads(path.read_text())
    first = [PARENT, *edits(PARENT)]
    # Compare canonical JSON so booleans and floats cannot impersonate integers.
    for parent in first:
        for program in (parent, *edits(parent)):
            if invention.canonical(data) == invention.canonical(record(program, parent)):
                return program
    raise ValueError('unrecognised edit or digest')


class Learner(invention.Lab):
    """Only the feedback limit changes. Candidate construction and proofs stay fixed."""
    def __init__(self, problem, meter, code):
        super().__init__(problem, meter)
        self.code = code
        self.policy = None
        self.decisions = []

    def batch_size(self, cases, checked, known):
        if self.code == PARENT:
            return super().batch_size(cases, checked, known)
        if self.policy is None:
            self.policy = portfolio.formula(self.a, self.code)
        env = dict(cases=cases, checked=checked, known=known, attempt=self.events[-1]['tested'])
        self.m.pay('feedback_inputs', 4)
        size = self.apply(self.policy, **env)
        check(type(size) is int, 'noninteger feedback policy')
        self.m.pay('feedback_clamp', 2)
        size = max(1, min(size, cases))
        self.decisions.append(dict(**env, size=size))
        return size


def run(mission, code, cap=CAP, *, learner=Learner):
    meter = Meter(cap)
    try:
        lab = learner(task(mission, meter), meter, code)
        q = lab.task
        if q.op == 'term/total':
            method = repair_sum
        elif q.op == 'term/minimum':
            method = repair_image
        else:
            # The two count templates have different outer predicates.
            check(q.op == 'term/count', 'unexpected mission')
            cond = q.args[2]
            runs = (cond.op == 'term/and' and cond.args[1].op == 'term/forall'
                    and cond.args[1].args[2].op == 'term/le')
            method = repair_runs if runs else represent
        answer = method(lab)
        event, = lab.events
        check(type(answer) is int and event['accepted'] and not event['reused'], 'no fresh derivation')
        result = dict(status='answered', value=answer, operation=event['id'], goal=event['goal'],
                      candidates=event['tested'], fitting=event['work'], decisions=lab.decisions)
        if method is represent:
            from harness.representations.audit import audit
            audit(dict(details=lab.detail, operations=lab.events), answer)
    except Exhausted:
        result = dict(status='budget')
    except invention.Refusal as err:
        result = dict(status='refused', reason=str(err))
    check(meter.paid == sum(meter.count.values()) <= cap, 'work accounting')
    return dict(result, work=meter.paid)


def learn(practice, validation, limit=LIMIT, constants_only=False):
    """Select on internal proof completion and metered work alone."""
    meter = Meter(limit)
    cache, history = {}, []

    def score(code, batch, phase):
        key = (phase, invention.canonical(code))
        meter.pay('proposal', 1+len(key[1]))
        if key not in cache:
            failures = work = 0
            for mission in batch:
                remaining = limit-meter.paid
                if remaining < 1:
                    raise Exhausted
                row = run(mission, code, min(CAP, remaining))
                meter.pay('practice', row['work'])
                failures += row['status'] != 'answered'
                work += row['work']
            cache[key] = (failures, work)
            history.append(dict(phase=phase, program=code, failures=failures, work=work))
        return cache[key]

    program = parent = PARENT
    try:
        def fit(p):
            return score(p, practice, 'fit')

        def test(p):
            return score(p, validation, 'adoption')

        def adopt(candidate):
            return fit(candidate) < fit(PARENT) and test(candidate) < test(PARENT)

        if constants_only:
            first = child = min(CONSTANTS, key=fit)
        else:
            first = min([PARENT, *edits(PARENT)], key=fit)
            child = min([first, *edits(first)], key=fit)
        # Only the training winner faces the adoption test. No second choice
        # after a failed check. A separately trained constant is a control.
        if adopt(child):
            program = child
            parent = PARENT if child == first else first
        status = 'complete'
    except Exhausted:
        program = parent = PARENT
        status = 'budget'
    return record(program, parent), dict(status=status, work=meter.paid, ledger=dict(meter.count),
                                          trials=history)
