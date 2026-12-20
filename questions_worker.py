"""PSolver 1.01. Use --ask FILE --budget N for a question, --questions to
list the graph, --question KEY to inspect a node, --study --rounds R --budget N
to continue without jobs. Named --snapshot and --restore include the graph.
Use rc10 for the previous worker."""
import argparse
import json
from pathlib import Path
import sqlite3
import zlib

import rc_worker
import v1
from inquiry import lab as inquiry
from openlab.machine import Fault
from psolve.program_kernel import Invalid
from questions import graph, scientist
from shape import learn

VERSION='1.01-rc.1'


def workspace(state,mode):
    return graph.Graph(state.setdefault('questions',graph.initial()),
                       state.setdefault('shape',learn.initial()),mode)


def public(item,g):
    if not isinstance(item,dict):
        raise ValueError('expected a question')
    if 'subject_from' in item:
        source=item['subject_from']
        if source=='controller':
            subject=g.d['controller'] or dict(program=['quote',0])
        elif source=='generator':
            subject=g.shape['generator']
        elif source=='history':
            subject=g.d['history']
        elif source in g.nodes:
            subject=g.nodes[source]
        else:
            raise ValueError('unknown subject')
        item=dict(item,subject=subject)
    spec=graph.ask_spec(item)
    if g.mode=='no-elementary' and spec['kind']=='decision':
        spec['elementary']=False
    return spec


class Session(rc_worker.Session):
    modes=rc_worker.Session.modes+tuple(k for k in graph.MODES if k!='full')

    def inherited(self,mode):
        return 'full' if mode in graph.MODES else super().inherited(mode)

    def read(self,slot='live'):
        row=super().read(slot)
        if 'questions' in row[1]:
            graph.check(row[1]['questions'])
        return row

    def status(self,history=0):
        out=super().status(history)
        out['release']=VERSION
        out['inventory']['questions']=graph.describe(self.read()[1].get('questions',graph.initial()))
        return out

    def questions(self,key=None):
        nodes=self.read()[1].get('questions',graph.initial())['nodes']
        if key:
            if key not in nodes:
                raise ValueError('unknown question')
            return nodes[key]
        return [dict(key=k,kind=n['spec']['kind'],**{i:n[i] for i in
                     ('root','state','work','needs','attempts','serial')})
                for k,n in sorted(nodes.items(),key=lambda item:item[1]['serial'])]

    def review(self,state,report,study,mode,remaining,bad):
        if mode in graph.MODES and not bad:
            row=report['routes'][0]
            ev=row['evidence']
            eligible=('task' in ev and any(q['d'] for q in ev['questions']) and
                      (row['status']!='candidate' or
                       (mode in ('full','no-elementary') and row.get('check')=='pass'
                        and ev.get('novel'))))
            if eligible or 'questions' in state:
                g=workspace(state,mode)
                root=None
                if eligible:
                    mission={k:v for k,v in self.statement.items()
                             if k in ('schema','kind','term','parameters')}
                    try:
                        root=g.add(scientist.goal(g,mission,ev['task']),True)
                        study['question']=root
                    except graph.Blocked as err:
                        study['question_limit']=str(err)
                if remaining and any(n['state'] not in ('answered','blocked') for n in g.nodes.values()):
                    result=g.run(remaining)
                    rc_worker.charge(study,'questions',result)
                    study.update(decision='research',reason='resolve question dependencies')
                    remaining-=result['work']
                if root and g.nodes[root]['state']=='answered':
                    study['question_covered']=g.nodes[root]['answer'].get('method')
        super().review(state,report,study,mode,remaining,bad)

    def study(self,budget,*,mode='full',rounds=1,ask=None):
        if budget<=0 or not 1<=rounds<=128 or mode not in graph.MODES:
            raise ValueError('positive budget, question mode and 1..128 rounds required')
        with self.db:
            self.db.execute('BEGIN IMMEDIATE')
            revision,state,digest=self.read()
            g=workspace(state,mode)
            receipt=dict(work=0,ledger={},generated=[])
            key=g.add(public(ask,g),True) if ask is not None else None
            for i in range(rounds):
                left=budget-receipt['work']
                if not left:
                    break
                active=any(n['state'] not in ('answered','blocked') for n in g.nodes.values())
                if not active and not key and len(g.nodes)<graph.LIMIT:
                    cost=min(left,1+len(g.nodes))
                    rc_worker.charge(receipt,'planning_'+str(i),dict(work=cost))
                    if cost==left:
                        break
                    new=scientist.generate(g)
                    if new:
                        receipt['generated'].append(new)
                        active=True
                if not active:
                    break
                r=g.run(budget-receipt['work'])
                rc_worker.charge(receipt,'graph_'+str(i),r)
                if key or not r['events'] or any(e['state']=='paused' for e in r['events']):
                    break
            while not key and g.shape['pending'] and receipt['work']<budget:
                r=learn.study(g.shape,budget-receipt['work'])
                rc_worker.charge(receipt,'shape_'+str(len(receipt['ledger'])),r)
                if r['decision'] not in ('certified','covered'):
                    break
            if not key and state.get('research',{}).get('pending') and receipt['work']<budget:
                rc_worker.charge(receipt,'inquiry',inquiry.study(state['research'],budget-receipt['work']))
            graph.check(g.d)
            revision=self.save_live(revision,state,digest)
            summary=dict(event='ask' if key else 'study',revision=revision,
                         paid=receipt['work'],research=receipt,mode=mode)
            if key:
                summary.update(key=key,node=g.nodes[key])
            self.log(summary)
            return summary


def main(argv):
    actions=('--snapshot','--restore','--study','--ask','--questions','--question')
    if not any(arg.split('=')[0] in actions for arg in argv):
        return v1.main(argv,Session)
    p=argparse.ArgumentParser(prog='solve.py rc',description=__doc__)
    p.add_argument('--db',type=Path,required=True)
    group=p.add_mutually_exclusive_group(required=True)
    for option in actions:
        group.add_argument(option,action='store_true' if option in ('--questions','--study') else 'store')
    p.add_argument('--mode',choices=graph.MODES+('fixed',),default='full')
    p.add_argument('--budget',type=int,default=0)
    p.add_argument('--rounds',type=int,default=1)
    a=p.parse_args(argv)
    if not a.ask and not a.db.is_file():
        p.error('missing database')
    try:
        with Session(a.db) as session:
            if a.questions or a.question:
                out=session.questions(a.question)
            elif a.study and a.mode=='fixed':
                out=rc_worker.Session.study(session,a.budget,fixed=True)
            elif a.study or a.ask:
                item=json.loads(Path(a.ask).read_text()) if a.ask else None
                if a.ask and not isinstance(item,dict):
                    raise ValueError('expected a question object')
                out=session.study(a.budget,mode=a.mode,rounds=a.rounds,ask=item)
            else:
                out=session.generation(a.restore or a.snapshot,a.restore is not None)
            v1.output(out)
    except (ValueError,KeyError,TypeError,RecursionError,OSError,sqlite3.Error,zlib.error,
            Invalid,Fault,graph.Blocked) as err:
        p.error(str(err) or type(err).__name__)
