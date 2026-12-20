"""RC1 plus research on missed problems. Use --study --db PATH --budget N between jobs."""
import argparse
from pathlib import Path

import full
import v1
from inquiry import lab


class Session(full.Session):
    command = 'research'
    modes = ('full', 'flat', 'memory', 'frozen', 'fresh')

    def configure(self, state, mode):
        return super().configure(state, 'frozen' if mode == 'fresh' else mode)

    def read(self, slot='live'):
        row = super().read(slot)
        if 'research' in row[1]:
            lab.validate(row[1]['research'])
        return row

    def status(self, history=0):
        out = super().status(history)
        out['inventory']['research'] = self.read()[1].get('research', lab.initial())
        return out

    def finish_solve(self, boundary, mission, report, state, mode, budget):
        inherited = {'flat': 'full', 'fresh': 'frozen'}.get(mode, mode)
        super().finish_solve(boundary, mission, report, state, inherited, budget)

    def solve_job(self, boundary, mission, state, requested, budget, **options):
        self.statement = mission
        data = state.get('research', lab.initial())
        fresh = requested == 'fresh'
        if not data['methods'] and not fresh:
            return super().solve_job(boundary, mission, state, requested, budget, **options)
        trial = lab.attempt(mission, data, budget*4//5, fresh)
        if trial['status'] != 'candidate':
            report = super().solve_job(boundary, mission, state, requested, budget-trial['paid'], **options)
            report['routes'].insert(0, trial)
            report['ledger']['route/inquiry'] = trial['paid']
            report['paid'] += trial['paid']
            report['budget'] = budget
            report['budget_rule'] = 'inquiry up to 80%, then RC1 with remainder'
            return report
        check = trial['check'] = boundary.submit(trial['answer'])['status']
        report = dict(record=options['record'], status={'pass': 'solved', 'fail': 'wrong',
                      'undecided': 'undecided'}[check], answer=trial['answer'], budget=budget,
                      budget_rule='inquiry up to 80%, then RC1 with remainder', arm='strict',
                      paid=trial['paid'], ledger={'route/inquiry': trial['paid']}, routes=[trial],
                      task_digest=trial['evidence']['task'], boundary=boundary.status())
        if check == 'pass':
            report.update(solved_by='inquiry', evidence_kind='computed')
        return report

    def review(self, state, report, study, mode, remaining, bad):
        if mode in ('fresh', 'frozen'):
            return
        before = study['work']
        super().review(state, report, study, 'full' if mode == 'flat' else mode, remaining, bad)
        remaining -= study['work']-before
        if mode == 'memory':
            return
        data = state.get('research', lab.initial())
        for route in report['routes']:
            if route['name'] == 'inquiry' and route['status'] == 'candidate':
                ev = route['evidence']
                item = data['methods'][ev['method']]
                if route['check'] == 'pass' and ev['novel']:
                    item['uses'] += 1
                    study['verified_use'] = ev['method']
                if route['check'] == 'fail':
                    item['disabled'] = True
                    study['quarantine'] = ev['method']
        if bad:
            return
        if report['status'] == 'unsolved' and 'task_digest' in report:
            state['research'] = data
            study['queued'] = lab.enqueue(data, self.statement, report)
            study.update(decision='queue', reason='unresolved task')
        if remaining and data['pending']:
            receipt = lab.study(data, remaining, mode == 'flat')
            study.update(inquiry=receipt, decision='research', reason='open question')
            study['work'] += receipt['work']
            study.setdefault('ledger', {})['inquiry'] = receipt['work']

    def study(self, budget, *, flat=False):
        if budget <= 0:
            raise ValueError('study needs a positive budget')
        with self.db:
            self.db.execute('BEGIN IMMEDIATE')
            revision, state, digest = self.read()
            if not state.get('research', {}).get('pending'):
                raise ValueError('no pending questions')
            receipt = lab.study(state['research'], budget, flat)
            blob, key = v1.encode(state)
            if digest != key:
                revision += 1
                self.db.execute("DELETE FROM versions WHERE slot='undo'")
                self.db.execute("UPDATE versions SET slot='undo' WHERE slot='live'")
                self.db.execute("INSERT INTO versions VALUES ('live',?,?,?)", (revision, blob, key))
            summary = dict(event='study', revision=revision, paid=receipt['work'], research=receipt)
            self.log(summary)
            return summary


def main(argv):
    if '--study' in argv:
        p = argparse.ArgumentParser(description=__doc__)
        p.add_argument('--study', action='store_true')
        p.add_argument('--mode', choices=('full', 'flat'), default='full')
        p.add_argument('--db', type=Path, required=True)
        p.add_argument('--budget', type=int, required=True)
        args = p.parse_args(argv)
        if not args.db.is_file():
            p.error('missing database')
        try:
            with Session(args.db) as session:
                v1.output(session.study(args.budget, flat=args.mode == 'flat'))
        except ValueError as exc:
            p.error(str(exc))
        return
    return v1.main(argv, Session)
