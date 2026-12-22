"""PSolver 1.0 release candidate. Try checked partitions before the inherited
portfolio. Use --study --budget N between jobs, --snapshot NAME to keep a
generation or --restore NAME to resume it. Only explore submits open guesses."""
import argparse
from pathlib import Path
import re
import sqlite3
import zlib

import open_worker
import meta_worker
import v1
from inquiry import lab as inquiry
from openlab import evolve, lab
from shape import learn
from shape.kernel import take_certificate

VERSION = '1.0.0-rc.1'


def charge(study, name, receipt):
    study[name] = receipt
    study['work'] += receipt['work']
    study.setdefault('ledger', {})[name] = receipt['work']


class Session(open_worker.Session):
    command = 'rc'
    modes = ('full', 'memory', 'frozen', 'fixed', 'direct', 'off', 'explore')

    def read(self, slot='live'):
        row = super().read(slot)
        if 'shape' in row[1]:
            learn.check(row[1]['shape'])
        return row

    def status(self, history=0):
        row = super().status(history)
        row['release'] = VERSION
        row['inventory']['shape'] = self.read()[1].get('shape', learn.initial())
        row['snapshots'] = {k[5:]:dict(revision=r, digest=h) for k,r,h in self.db.execute(
            "SELECT slot,revision,digest FROM versions WHERE slot LIKE 'save:%' ORDER BY slot")}
        return row

    def inherited(self, mode):
        return 'full' if mode in ('fixed','explore') else super().inherited(mode)

    def solve_job(self, boundary, mission, state, requested, budget, **options):
        self.statement = mission
        if requested == 'off':
            return meta_worker.Session.solve_job(self,boundary,mission,state,'frozen',budget,**options)
        data = state.get('shape',learn.initial())
        shape = learn.run(mission,data,budget//3,requested)
        cost = shape['paid']
        rule = 'shape up to one third, inherited portfolio with remainder'
        if shape['status']=='candidate':
            certificate = take_certificate(shape['evidence'])
            reply = boundary.submit(shape['answer'], **({'certificate': certificate} if certificate else {}))
            check = shape['check'] = reply['status']
            shape.update({k: reply[k] for k in ('basis','certificate_rejected') if k in reply})
            return dict(record=options['record'], status={'pass':'solved','fail':'wrong',
                        'undecided':'undecided'}[check], answer=shape['answer'],
                        solved_by='shape' if check=='pass' else None,
                        evidence_kind=None if check!='pass' else
                        'certified' if reply.get('basis')=='certificate' else 'computed',
                        budget=budget, budget_rule=rule, arm='strict', paid=cost,
                        ledger={'route/shape':cost}, routes=[shape],
                        task_digest=shape['evidence']['task'], boundary=boundary.status())
        if requested == 'explore':
            report = super().solve_job(boundary,mission,state,'full',budget-cost,**options)
        else:
            report = meta_worker.Session.solve_job(self,boundary,mission,state,
                        self.inherited(requested),budget-cost,**options)
        report['routes'].insert(0,shape)
        report['ledger']['route/shape'] = cost
        report.update(budget_rule=rule, budget=budget, paid=report['paid']+cost)
        return report

    def review(self, state, report, study, mode, remaining, bad):
        if mode in ('frozen','direct','off'):
            return
        shape = next((r for r in report['routes'] if r['name']=='shape' and 'evidence' in r), None)
        if shape is None:
            return meta_worker.Session.review(self,state,report,study,self.inherited(mode),remaining,bad)
        rest = [r for r in report['routes'] if r is not shape]
        ev = shape['evidence']
        if 'task' in ev and ev['obstructions']:
            d = state.setdefault('shape',learn.initial())
            method = ev['method']
            if method in d['methods']:
                entry = d['methods'][method]
                if shape.get('check') == 'fail':
                    entry['disabled'] = True
                    study['shape_quarantine'] = method
                elif shape.get('check') == 'pass' and ev['novel']:
                    entry['uses'] += 1
                    study['shape_verified_use'] = method
            if (not bad and mode!='memory' and shape['status']!='candidate'
                    and not study.get('question_covered')):
                learn.enqueue(d,self.statement,ev)
                study['shape_queued'] = ev['task']
                if remaining:
                    result = learn.study(d,remaining,fixed=mode=='fixed')
                    charge(study,'shape',result)
                    study.update(decision='research',reason='resolve structural obstruction')
                    remaining -= result['work']
        if mode=='explore' and rest:
            trial = rest.pop(0)
            if trial.get('check')=='fail':
                state.pop('open',None)
                study['open_quarantine'] = True
            if not bad and remaining and 'task' in trial['evidence']:
                data = state.setdefault('open',lab.initial())
                receipt = evolve.study(data,self.statement,trial,self.children,remaining,shared=True)
                charge(study,'open',receipt)
                study.update(decision='research',reason='shared evidence contest')
                remaining -= receipt['work']
        if rest:
            meta_worker.Session.review(self,state,dict(report,routes=rest),study,
                                       self.inherited(mode),remaining,bad)

    def save_live(self, revision, state, digest):
        blob, key = v1.encode(state)
        if key != digest:
            revision += 1
            self.db.execute("DELETE FROM versions WHERE slot='undo'")
            self.db.execute("UPDATE versions SET slot='undo' WHERE slot='live'")
            self.db.execute("INSERT INTO versions VALUES ('live',?,?,?)",(revision,blob,key))
        return revision

    def generation(self, name, restore=False):
        if not re.fullmatch('[a-zA-Z0-9_-]{1,64}',name):
            raise ValueError('invalid snapshot name')
        slot = 'save:'+name
        with self.db:
            self.db.execute('BEGIN IMMEDIATE')
            revision, _, digest = self.read()
            if restore:
                _, state, _ = self.read(slot)
                revision = self.save_live(revision,state,digest)
            else:
                self.db.execute("INSERT INTO versions SELECT ?,revision,payload,digest "
                                "FROM versions WHERE slot='live'",(slot,))
            summary = dict(event='restore' if restore else 'snapshot', name=name,
                           revision=revision, paid=0, research=dict(work=0))
            self.log(summary)
        return summary

    def study(self, budget, *, fixed=False):
        if budget <= 0:
            raise ValueError('study needs a positive budget')
        with self.db:
            self.db.execute('BEGIN IMMEDIATE')
            revision, state, digest = self.read()
            receipt = dict(work=0,decision='idle',ledger={})
            while receipt['work'] < budget:
                left = budget-receipt['work']
                if state.get('shape',{}).get('pending'):
                    r = learn.study(state['shape'],left,fixed=fixed)
                    receipt.setdefault('rounds',[]).append(r)
                    receipt['work'] += r['work']
                    receipt['ledger']['shape'] = receipt['work']
                    if r['decision'] in ('certified','covered'):
                        receipt['decision'] = 'research'
                        continue
                break
            left = budget-receipt['work']
            if left and state.get('research',{}).get('pending'):
                charge(receipt,'inquiry',inquiry.study(state['research'],left))
                receipt['decision'] = 'research'
            revision = self.save_live(revision,state,digest)
            summary = dict(event='study', revision=revision, paid=receipt['work'], research=receipt)
            self.log(summary)
            return summary


def main(argv):
    actions = ('--snapshot','--restore','--study')
    if not any(arg.split('=')[0] in actions for arg in argv):
        return v1.main(argv,Session)
    p = argparse.ArgumentParser(prog='solve.py rc',description=__doc__)
    p.add_argument('--db', type=Path, required=True)
    group = p.add_mutually_exclusive_group(required=True)
    group.add_argument('--snapshot')
    group.add_argument('--restore')
    group.add_argument('--study',action='store_true')
    p.add_argument('--mode', choices=('full','fixed'), default='full')
    p.add_argument('--budget', type=int)
    args = p.parse_args(argv)
    if not args.db.is_file():
        p.error('missing database')
    try:
        with Session(args.db) as session:
            if args.study:
                v1.output(session.study(args.budget or 0,fixed=args.mode=='fixed'))
            else:
                v1.output(session.generation(args.restore or args.snapshot,args.restore is not None))
    except (ValueError,sqlite3.Error,zlib.error) as err:
        p.error(str(err))
