"""Reflective invention worker. Conjectures consume the same submission as exact routes."""
import meta_worker
import v1
from openlab import lab, evolve


class Session(meta_worker.Session):
    command = 'open'
    modes = ('full','frozen','memory','fixed','plain','fresh','off')

    def read(self,slot='live'):
        row = super().read(slot)
        if 'open' in row[1]:
            lab.check(row[1]['open'])
        return row

    def status(self,history=0):
        out = super().status(history)
        out['inventory']['open'] = self.read()[1].get('open',lab.initial())
        return out

    def solve_job(self,boundary,mission,state,requested,budget,**options):
        self.statement = mission
        inherited = self.inherited(requested)
        if requested=='off':
            return super().solve_job(boundary,mission,state,inherited,budget,**options)
        data = lab.initial() if requested in ('plain','fresh') else state.get('open',lab.initial())
        trial,self.children = lab.attempt(mission,data,budget*3//5,requested)
        self.trial = trial
        used = trial['paid']
        rule = 'open up to 60%, meta with remainder, one independent checker'
        if trial['status']!='candidate':
            report = super().solve_job(boundary,mission,state,inherited,budget-used,**options)
            report['routes'].insert(0,trial)
            report['ledger']['route/open'] = used
            report.update(paid=report['paid']+used,budget=budget,budget_rule=rule)
            return report
        check = trial['check'] = boundary.submit(trial['answer'])['status']
        report = dict(record=options['record'],status={'pass':'solved','fail':'wrong',
                      'undecided':'undecided'}[check],answer=trial['answer'],budget=budget,
                      budget_rule=rule,arm='strict',paid=used,ledger={'route/open':used},
                      routes=[trial],task_digest=trial['evidence']['task'],boundary=boundary.status())
        if check=='pass':
            report.update(solved_by='open',evidence_kind='checked conjecture')
        return report

    def review(self,state,report,study,mode,remaining,bad):
        if mode not in ('full','memory'):
            return
        trial = self.trial
        if mode=='full' and trial.get('check')=='fail':
            state.pop('open',None)
            study['open_quarantine'] = True
        if mode=='full' and not bad and remaining and 'task' in trial['evidence']:
            data = state.setdefault('open',lab.initial())
            result = evolve.study(data,self.statement,trial,self.children,remaining)
            study.update(open=result,decision='research',reason='replay scientist proposals')
            study['work'] += result['work']
            study.setdefault('ledger',{})['open'] = result['work']
            remaining -= result['work']
        if len(report['routes'])>1:
            inherited = dict(report,routes=report['routes'][1:])
            super().review(state,inherited,study,mode,remaining,bad)


def main(argv):
    return v1.main(argv,Session)
