"""Learn research procedures on finite products. Training needs spare research budget."""
import research
import v1
from meta import induce, runtime


class Session(research.Session):
    command = 'meta'
    modes = ('full','frozen','memory','static','fixed','greedy','rebuild')

    def read(self, slot='live'):
        value = super().read(slot)
        if 'meta' in value[1]:
            induce.check(value[1]['meta'])
        return value

    def status(self, history=0):
        status = super().status(history)
        status['inventory']['meta'] = self.read()[1].get('meta',induce.initial())
        return status

    def inherited(self, mode):
        return mode if mode in ('full','memory') else 'frozen'

    def configure(self, state, mode):
        return super().configure(state,self.inherited(mode))

    def solve_job(self, boundary, mission, state, requested, budget, **options):
        self.statement = mission
        trial = runtime.attempt(mission,state.get('meta',induce.initial()),budget*4//5,requested)
        used = trial['paid']
        rule = 'meta up to 80%, then research with remaining work and original checker'
        if trial['status']!='candidate':
            report = super().solve_job(boundary,mission,state,self.inherited(requested),budget-used,**options)
            report['routes'].insert(0,trial)
            report['ledger']['route/meta'] = used
            report.update(paid=report['paid']+used,budget=budget,budget_rule=rule)
            return report
        result = trial['check'] = boundary.submit(trial['answer'])['status']
        report = dict(record=options['record'],status={'pass':'solved','fail':'wrong',
                      'undecided':'undecided'}[result],answer=trial['answer'],budget=budget,
                      budget_rule=rule,arm='strict',paid=used,ledger={'route/meta':used},
                      routes=[trial],task_digest=trial['evidence']['task'],boundary=boundary.status())
        if result=='pass':
            report.update(solved_by='meta',evidence_kind='computed')
        return report

    def review(self, state, report, study, mode, remaining, bad):
        before = study['work']
        super().review(state,report,study,self.inherited(mode),remaining,bad)
        if mode!='full':
            return
        room = remaining-(study['work']-before)
        trial = next((r for r in report['routes'] if r['name']=='meta' and 'evidence' in r), None)
        if trial is None:
            return
        data = state.get('meta',induce.initial())
        if bad:
            if trial.get('check')=='fail':
                state.pop('meta',None)
                study['meta_quarantine'] = True
            return
        if trial.get('check')=='pass' and trial['evidence'].get('new_task'):
            data['uses'] += 1
            study['meta_use'] = trial['evidence']['program']
        # Even a failed attempt can teach. No outcome, reference, or feedback
        # from the checker is passed to the research procedure.
        if room and trial['name']=='meta' and 'task' in trial['evidence']:
            receipt = induce.train(data,self.statement,trial['evidence']['task'],room)
            study['work'] += receipt['work']
            study.setdefault('ledger',{})['meta'] = receipt['work']
            study.update(meta=receipt,decision='research',reason='structural experiment')
            if data['history']:
                state['meta'] = data


def main(argv):
    return v1.main(argv,Session)
