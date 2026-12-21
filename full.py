"""PSolver full engine RC1. Run V2 and discharge remaining obligations in one worker."""
import v1
import v2
import vocabulary
import bound_methods as methods
import obligations


class Session(v2.Session):
    command = 'full'
    modes = ('full', 'fixed', 'direct', 'flat', 'memory', 'frozen')

    def configure(self, state, mode):
        if mode == 'memory':
            return 'memory', None
        return super().configure(state, 'frozen' if mode == 'frozen' else 'full')

    def read(self, slot='live'):
        revision, state, digest = super().read(slot)
        if 'obligations' in state:
            methods.validate(state['obligations'])
        return revision, state, digest

    def status(self, history=0):
        result = super().status(history)
        result['inventory']['obligations'] = self.read()[1].get('obligations', methods.initial())
        return result

    @staticmethod
    def finish_solve(boundary, mission, report, state, mode, budget):
        if (report['status'] != 'unsolved' or 'task_digest' not in report
                or any(r['status'] in ('candidate', 'error') for r in report['routes'])):
            return
        left = budget-report['paid']
        if left <= 0:
            return
        route = obligations.resolve(mission, left, state.get('obligations', methods.initial()),
                                    state.get('vocabulary', vocabulary.initial()), mode,
                                    report['task_digest'])
        report['routes'].append(route)
        report['paid'] += route['paid']
        report['ledger']['route/obligations'] = route['paid']
        ev = route['evidence']
        report['extension'] = {k: v for k, v in ev.items() if k not in ('samples', 'trace')}
        if route['status'] != 'candidate':
            report['reason'] = report.get('reason', '')+'; obligations: '+route['reason']
            return
        check = boundary.submit(route['answer'])['status']
        route['check'] = check
        st = boundary.status()
        report['boundary'] = {k: st[k] for k in ('paid', 'submissions', 'log_digest')}
        if check in ('pass', 'fail', 'undecided'):
            report.pop('reason', None)
            report.update(status={'pass': 'solved', 'fail': 'wrong', 'undecided': 'undecided'}[check],
                          answer=route['answer'])
        if check == 'pass':
            report.update(solved_by='obligations', evidence_kind='computed')

    def review(self, state, report, study, mode, remaining, bad):
        if ('extension' not in report or mode in ('memory', 'fixed', 'direct', 'frozen')
                or bad or report['status'] not in ('solved', 'unsolved') or not remaining):
            return
        ev = report['routes'][-1]['evidence']
        if not ev.get('shape') and not ev.get('samples'):
            return
        data = state.get('obligations', methods.initial())
        updated, receipt = methods.update(data, ev, report['task_digest'],
                                          report['status'] == 'solved', mode, remaining)
        if updated != data:
            state['obligations'] = updated
        study.update(obligations=receipt, decision='review', reason='support obligations')
        study['work'] += receipt['work']
        study.setdefault('ledger', {})['obligations'] = receipt['work']


def main(argv):
    return v1.main(argv, Session)
