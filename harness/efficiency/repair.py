"""A bounded extension to the previous challenge procedure, for experiments."""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from harness.probing import controller as C
from harness.probing.apply import task, interfaces
from own_cases import Unsupported


def unused(m, schedule, scopes):
    """Witness an unnecessary retained coordinate by replaying outstanding reads.

    The caller has already established safety. A value at cut k can be
    removed permanently if none of the clauses executed later reads it.
    """
    m.pay('index_cuts', len(schedule))
    outstanding = set()
    due = [[] for _ in schedule]
    for row in scopes:
        m.pay('index_read', 1+len(row))
        if row:
            due[max(row)].append(row)
    for k in reversed(range(len(schedule))):
        m.pay('scan_cut')
        for p in schedule[k]:
            m.pay('inspect_live')
            if p not in outstanding:
                return dict(cut=k, position=p)
        for row in due[k]:
            m.pay('pending', len(row))
            outstanding.update(row)
    return None


class Efficient(C.Episode):
    """Same gate, edit ranking and fitting grammar. No access to task grades."""

    def __init__(self, n, rows):
        super().__init__(n, rows)
        self.evidence = {}
        self.started = False

    def check_one(self, m, changed):
        try:
            plan = C.O.plan(m, self.n, changed, self.rule, {})
        except Unsupported:
            self.evidence[changed] = dict(reason='unsafe')
            return False
        witness = unused(m, plan, changed)
        m.pay('measure_storage', len(plan))
        self.evidence[changed] = dict(reason='excess' if witness else 'ok',
                                      witness=witness, stored=sum(map(len, plan)))
        return witness is None

    def refit(self, m, changed):
        evidence = self.evidence[changed]
        candidate = super().refit(m, changed)
        if evidence['reason'] == 'unsafe':
            return candidate
        # Retain the parent if a safe replacement cannot lower the number
        # of stored coordinates on this probe. The common fitter also checks
        # both original practice schedules. Future uses always run preflight.
        if candidate is not None:
            try:
                plan = C.O.plan(m, self.n, changed, candidate, {})
            except Unsupported:
                return self.rule
            m.pay('measure_storage', len(plan))
            evidence['replacement'] = sum(map(len, plan))
            if evidence['replacement'] < evidence['stored']:
                return candidate
        return self.rule

    def attempt(self, policy):
        # One continuation per instance. Avoid carrying witnesses between runs.
        if self.started or self.cache:
            raise ValueError('use a new episode for each continuation')
        self.started = True
        result = self.apply(policy)
        evidence = next((v for v in self.evidence.values() if v['reason'] != 'ok'), None)
        return dict(result, evidence=evidence, replaced=self.rule != result['rule'])


def learn(mission, policy):
    meter = C.Meter(C.CAP)
    t = task(mission, meter)
    p = interfaces.Projection(t, C.CAP-meter.paid)
    p.task = p.arena.unpack(C.O.Arena(p.m).pack(t))
    p.split(p.domain(), {})
    meter.pay('compile', p.m.paid)
    rows = tuple(c[0] for c in p.checks if c[0])
    if not rows:
        raise Unsupported('no read patterns to study')
    result = Efficient(len(p.coords), rows).attempt(policy)
    meter.pay('training', result['work'])
    if result['rule'] is None:
        raise Unsupported('no verified observation')
    C.O.plan(meter, len(p.coords), rows, result['rule'], {})
    return dict(result, work=meter.paid)


if __name__ == '__main__':
    import argparse
    import json

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mission', type=Path)
    parser.add_argument('--policy', type=Path, required=True)
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    try:
        row = learn(json.loads(args.mission.read_text()), C.load(args.policy))
        with args.out.open('x') as output:
            json.dump(row.pop('rule'), output, indent=2)
            output.write('\n')
        print(json.dumps(row))
    except C.Exhausted:
        parser.error('learning budget exhausted')
    except (Unsupported, OSError, ValueError) as err:
        parser.error(str(err))
