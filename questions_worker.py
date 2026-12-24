"""PSolver 1.01. Use --ask FILE --budget N for a question, --questions to
list the graph, --question KEY to inspect a node, --study --rounds R --budget N
to continue without jobs. Named --snapshot and --restore include the graph.
Jobs and study use the hub by default. Use --mode hub-frozen to evaluate
without updates, --mode full for the previous RC2 policy, --workspace to
inspect shared evidence or rc10 for the previous worker."""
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

VERSION='1.01-rc.2'


def workspace(state,mode):
    from goals import Workspace
    return Workspace(state.setdefault('questions',graph.initial()),
                       state.setdefault('shape',learn.initial()),mode,state.get('vocabulary'))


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
    if spec['kind']=='apply':
        from method_index import Knowledge
        if not Knowledge(dict(vocabulary=g.book)).find('numeric',spec['name']):
            raise ValueError('unknown or unpromoted operation')
    if g.mode=='no-elementary' and (spec['kind']=='decision' or 'allow' in spec):
        spec['elementary']=False
    return spec


class Session(rc_worker.Session):
    default_mode = 'hub'
    modes=rc_worker.Session.modes+tuple(k for k in graph.MODES if k!='full')+('hub','hub-frozen')

    def job_options(self,requested,research):
        return dict(discovery_budget=research) if requested=='hub' else {}

    def solve_job(self, boundary, mission, state, requested, budget, **options):
        if requested not in ('hub','hub-frozen'):
            return super().solve_job(boundary,mission,state,requested,budget,**options)
        from campaign import Campaign
        self.statement = mission
        plan = Campaign(state,budget,requested=='hub-frozen',options.pop('discovery_budget',0))
        report = v1.Session.solve_job(self,boundary,mission,state,self.inherited(requested),
                                      budget-plan.io.cap,campaign=plan,**options)
        return plan.finish(report,budget)

    def inherited(self,mode):
        if mode == 'hub-frozen':
            return 'frozen'
        return 'full' if mode in graph.MODES or mode=='hub' else super().inherited(mode)

    def read(self,slot='live'):
        row=super().read(slot)
        if 'quotients' in row[1]:
            import quotient
            quotient.validate(row[1]['quotients'])
        if 'relations' in row[1]:
            import relations
            relations.validate(row[1]['relations'])
        if 'hub' in row[1]:
            import hub_state
            hub_state.validate(row[1]['hub'])
        if 'questions' in row[1]:
            graph.check(row[1]['questions'])
        if 'claims' in row[1]:
            import claim_policy
            claim_policy.validate(row[1]['claims'])
        if 'prover' in row[1]:
            import prover
            if type(row[1]['prover']) is not dict or not set(row[1]['prover']) <= {'library', 'templates', 'lemmas', 'methods'}:
                raise ValueError('invalid prover state')
            prover.check_library(row[1]['prover'].get('library', {}))
            if 'templates' in row[1]['prover']:
                import replay
                replay.check_store(row[1]['prover']['templates'])
            if 'lemmas' in row[1]['prover']:
                import lemmas
                lemmas.check_store(row[1]['prover']['lemmas'])
            if 'methods' in row[1]['prover']:
                import learn
                learn.check_state(row[1]['prover']['methods'])
        return row

    def status(self,history=0):
        out=super().status(history)
        out['release']=VERSION
        state = self.read()[1]
        out['inventory']['questions']=graph.describe(state.get('questions',graph.initial()))
        if 'hub' in state:
            import hub_state
            out['inventory']['hub']=hub_state.describe(state['hub'])
        if 'claims' in state:
            import claim_policy
            out['inventory']['claims']=claim_policy.describe(state['claims'])
        return out

    def workspace(self):
        import hub_state
        out = hub_state.catalog(self.read()[1])
        history = self.db.execute("SELECT summary FROM events WHERE event='job' ORDER BY id DESC LIMIT 32")
        out['recent_goals'] = [goal for row in history for goal in
                               json.loads(row[0]).get('hub',{}).get('goals',[])]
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
        if mode=='hub-frozen':
            return
        if mode=='hub':
            if not bad and any(r['name']=='claims' and r['status']!='skipped' for r in report['routes']):
                import claim_policy, claim_strategy
                d=state.setdefault('claims',claim_policy.initial())
                claim_strategy.remember(d.setdefault('evolved',claim_strategy.initial()),self.statement)
                row=next(r for r in report['routes'] if r['name']=='claims')
                found=row.get('evidence',{}).get('templates',[]) if row.get('check')=='pass' else []
                if found:
                    import claim_deep
                    library=claim_deep.Library()
                    library.entries=d.setdefault('library',[])
                    for x in found:
                        library.store(x['keys'],x['template'])
                    claim_deep.check(library.entries)
            if remaining and not bad and any(r['name']=='claims' and r['status']!='skipped' for r in report['routes']):
                import claim_policy
                d=state.get('claims',claim_policy.initial())
                result=claim_policy.study(d,self.statement,remaining)
                rc_worker.charge(study,'claims',result)
                if result['decision']=='learned':
                    state['claims']=d
                    study.update(decision='research',reason='compare moves on a claim')
                remaining-=result['work']
            if not bad and any(r['name']=='claims' and r['status']!='skipped' for r in report['routes']):
                remaining-=self.upkeep(state,report,study,remaining)
            row=next((r for r in report['routes'] if r['name']=='prover'),None)
            if not bad and row and row.get('check')=='pass' and row.get('evidence',{}).get('witnesses'):
                # Witnesses of a checked proof teach the prover's template library (prover.Library).
                import prover
                d=state.setdefault('prover',dict(library={}))
                library=prover.Library.load(d.get('library',{}))
                for rec in row['evidence']['witnesses']:
                    library.merge(rec)
                d['library']=library.export()
                prover.check_library(d['library'])
                cost=min(remaining,1+8*len(row['evidence']['witnesses']))
                rc_worker.charge(study,'prover_library',dict(work=cost,ledger={'prover_learn':cost}))
                remaining-=cost
            if not bad and row and isinstance(row.get('evidence'),dict) and 'methods_trial' in row['evidence']:
                # The tactic program learns online (engine/learn.py): a candidate change on trial is promoted or
                # dropped by its record, and a new one proposed where the program fails.
                import learn
                d=state.setdefault('prover',dict(library={}))
                m=d.setdefault('methods',learn.initial())
                events=learn.online(m,row['evidence']['methods_trial'])
                learn.check_state(m)
                cost=min(remaining,1+4*len(events))
                rc_worker.charge(study,'prover_methods',dict(work=cost,ledger={'prover_methods':cost},events=events))
                remaining-=cost
            if not bad and row and row['status']!='skipped' and 'evidence' in row:
                # The proof becomes a template row (engine/replay.py), and the templates tried are scored.
                import replay
                d=state.setdefault('prover',dict(library={}))
                T=replay.Templates(d.get('templates',{}))
                ev=row['evidence']
                if ev.get('replay'):
                    T.feedback(self.statement['term'],[tuple(x) for x in ev['replay']['tried']],self.statement.get('parameters',{}))
                cert=row.pop('steps_proof',None)
                if row.get('check')=='pass' and isinstance(cert,dict) and cert.get('kind')=='steps/v1':
                    T.learn(self.statement['term'],cert,self.statement.get('parameters',{}))
                    # Closed inequalities in the proof become lemmas for claims of other shapes (engine/lemmas.py).
                    import lemmas as LM
                    lib=LM.Library.load(d.get('lemmas',[]))
                    used=set(ev.get('lemmas_used',[]))
                    for e in lib.entries:
                        e.uses+=int(e.export()['q'] in used)
                    lib.harvest(cert,self.statement['term'][:2000])
                    d['lemmas']=lib.export()
                    LM.check_store(d['lemmas'])
                replay.trim(T)
                d['templates']=T.export()
                replay.check_store(d['templates'])
                cost=min(remaining,1+len(json.dumps(cert))//400 if cert else 1)
                rc_worker.charge(study,'prover_templates',dict(work=cost,ledger={'prover_templates':cost}))
                remaining-=cost
            mode='recursive'
        if mode in graph.MODES and not bad:
            row=next((r for r in report['routes'] if r['name']=='shape'), {})
            ev=row.get('evidence',{})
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
        for r in report.get('routes',[]):
            r.pop('steps_proof',None)

    def upkeep(self,state,report,study,remaining):
        """Store the boundary's settle answers and learn tests from them; try one more removal from the menu.
        Returns the work spent, which never exceeds remaining."""
        import claim_menu, claim_policy, claim_settle
        spent=0
        row=next(r for r in report['routes'] if r['name']=='claims')
        found=row.get('evidence',{}).get('settle',{})
        d=state.get('claims')
        rejected='certificate_rejected' in row
        s=d.get('settle') if d else None
        if found or (rejected and s):
            d=state.setdefault('claims',claim_policy.initial())
            s=d.setdefault('settle',claim_settle.initial())
            audits=row.get('evidence',{}).get('settle_audit',{})
            for slot in claim_settle.SLOTS:
                rows=found.get(slot,[])
                claim_settle.merge(s,slot,rows) if rows else None
                again=claim_settle.audited(s,slot,**audits[slot]) if slot in audits else False
                if rejected and slot in s['tests']:
                    s['audit'][slot]=0          # a learned test may have misled the search
                if not (rows or again):
                    continue
                cost=claim_settle.relearn_cost(s,slot)
                if spent+cost<=remaining and claim_settle.relearn(s,slot) is not None:
                    spent+=cost
                    rc_worker.charge(study,'settle_'+slot,dict(work=cost,ledger={'settle_learn':cost}))
            claim_settle.check(s)
        got=row.get('evidence',{}).get('amgm')
        a=d.get('amgm') if d else None
        if got and a is not None and got['witnesses']:
            import claim_amgm
            claim_amgm.merge(a,got['witnesses'],got['settled'])
            cost=claim_amgm.relearn_cost(a)
            if spent+cost<=remaining and claim_amgm.relearn(a) is not None:
                spent+=cost
                rc_worker.charge(study,'amgm_patterns',dict(work=cost,ledger={'amgm_learn':cost},
                                                            patterns=len(a['patterns'])))
            claim_amgm.check(a)
        menu=d.get('menu') if d else None
        pool=[x['term'] for x in d.get('evolved',{}).get('pool',[])] if d else []
        if menu and menu['learn'] and pool and spent+claim_menu.step_cost(pool)<=remaining:
            result=claim_menu.step(menu,pool)
            if result:
                spent+=result['work']
                rc_worker.charge(study,'menu',dict(work=result['work'],ledger={'menu_trials':result['work']},
                                                    tried=result['tried'],kept=result['kept']))
                claim_menu.check(menu)
        return spent

    def study(self,budget,*,mode=None,rounds=1,ask=None):
        requested=mode=self.default_mode if mode is None else mode
        if mode=='hub':
            mode='recursive'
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
                queued = requested=='hub' and (g.shape['pending'] or state.get('research',{}).get('pending'))
                if not active and not key and not queued and len(g.nodes)<graph.LIMIT:
                    cost=min(left,1+len(g.nodes))
                    rc_worker.charge(receipt,'planning_'+str(i),dict(work=cost))
                    if cost==left:
                        break
                    new=scientist.generate(g)
                    if new:
                        receipt['generated'].append(new)
                        active=True
                if requested=='hub' and not key:
                    from campaign import study_round
                    result=study_round(state,g,budget-receipt['work'])
                    if result is None or not result['work']:
                        break
                    rc_worker.charge(receipt,'hub_'+str(i),result)
                    continue
                if not active:
                    break
                r=g.run(budget-receipt['work'])
                rc_worker.charge(receipt,'graph_'+str(i),r)
                if key or not r['events'] or any(e['state']=='paused' for e in r['events']):
                    break
            while requested!='hub' and not key and g.shape['pending'] and receipt['work']<budget:
                r=learn.study(g.shape,budget-receipt['work'])
                rc_worker.charge(receipt,'shape_'+str(len(receipt['ledger'])),r)
                if r['decision'] not in ('certified','covered'):
                    break
            if requested!='hub' and not key and state.get('research',{}).get('pending') and receipt['work']<budget:
                rc_worker.charge(receipt,'inquiry',inquiry.study(state['research'],budget-receipt['work']))
            graph.check(g.d)
            revision=self.save_live(revision,state,digest)
            summary=dict(event='ask' if key else 'study',revision=revision,
                         paid=receipt['work'],research=receipt,mode=requested)
            if key:
                summary.update(key=key,node=g.nodes[key])
            self.log(summary)
            return summary


def main(argv):
    actions=('--snapshot','--restore','--study','--ask','--questions','--question','--workspace')
    if not any(arg.split('=')[0] in actions for arg in argv):
        return v1.main(argv,Session)
    p=argparse.ArgumentParser(prog='solve.py rc',description=__doc__)
    p.add_argument('--db',type=Path,required=True)
    group=p.add_mutually_exclusive_group(required=True)
    for option in actions:
        group.add_argument(option,action='store_true' if option in ('--questions','--study','--workspace') else 'store')
    p.add_argument('--mode',choices=graph.MODES+('fixed','hub'),default=Session.default_mode,help='study policy (default %(default)s)')
    p.add_argument('--budget',type=int,default=0)
    p.add_argument('--rounds',type=int,default=1)
    a=p.parse_args(argv)
    if not a.ask and not a.db.is_file():
        p.error('missing database')
    try:
        with Session(a.db) as session:
            if a.workspace:
                out=session.workspace()
            elif a.questions or a.question:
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
