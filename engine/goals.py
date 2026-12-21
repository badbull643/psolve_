"""Scoped solve goals, checked subquestions and transaction-local proposals."""
from copy import deepcopy
from dataclasses import dataclass, field

from invention import canonical, digest
from method_index import Knowledge
from psolve.universal_discovery import Exhausted, Meter
from questions import graph, scientist, independent
from shape import kernel, learn


@dataclass
class Goal:
    task: str
    contract: str
    source: str
    obstruction: str
    checker: str
    question: str | None = None
    events: list = field(default_factory=list)

    def record(self,phase,work=0,**evidence):
        self.events.append(dict(phase=phase,work=work,**evidence))

    def receipt(self):
        return dict(id=digest([self.task,self.contract,self.source,self.obstruction,self.checker]),
                    task=self.task,contract=self.contract,source=self.source,
                    obstruction=self.obstruction,checker=self.checker,question=self.question,
                    events=self.events)


class Workspace(graph.Graph):
    """Use the ordinary question DAG. A synchronous request can only run its dependencies."""
    focus = None

    def choose(self,m,skip):
        if self.focus is None:
            return super().choose(m,skip)
        todo,seen = [self.focus],set()
        while todo:
            key = todo.pop()
            if key in seen or key in skip:
                continue
            seen.add(key)
            m.pay('goal_schedule')
            node = self.nodes[key]
            if node['state'] in ('answered','blocked'):
                continue
            if node['state']=='waiting':
                pending = [k for k in node['needs'] if self.nodes[k]['state'] not in ('answered','blocked')]
                if pending:
                    todo.extend(reversed(pending))
                    continue
            return key
        return None

    def step(self,node,m):
        s = node['spec']
        if s['kind']=='independent':
            return independent.solve(s['subject'],s['pruning'],m,checkpoint=node)
        return super().step(node,m)

    def request(self,spec,goal,m):
        m.pay('goal_identity',1+len(canonical(spec))//32)
        key = digest(spec)
        prior = self.nodes.get(key)
        self.focus = goal.question = self.add(spec,True)
        node = self.nodes[key]
        start = m.paid
        previous = node['state'] if prior else 'new'
        try:
            if node['state'] not in ('answered','blocked'):
                receipt = self.run(m.cap-m.paid)
                for k,v in receipt['ledger'].items():
                    m.pay(k,v)
        finally:
            self.focus = None
        goal.record('question',m.paid-start,previous=previous,state=node['state'],
                    needs=list(node['needs']))
        return node.get('answer')


class Exchange:
    """A job may stage new methods. Publish only after the external grading decision."""
    def __init__(self,state,frozen,research,job):
        self.job,self.forms = job,{}
        self.state,self.frozen = state,frozen
        self.research = Meter(0 if frozen else research)
        self.knowledge = Knowledge(state)
        self.goals = []
        self.pending = None
        self.quotient = None
        self.cover = None
        self.method = None

    def workspace(self,m):
        if self.pending is None:
            d = self.state.get('questions',graph.initial())
            shape = self.state.get('shape',learn.initial())
            m.pay('workspace_index',1+len(d['nodes'])+len(shape['methods']))
            self.pending = Workspace(deepcopy(d),deepcopy(shape),'recursive',
                                     self.state.get('vocabulary'))
        return self.pending

    def goal(self,task,contract,source,reason,checker):
        g = Goal(task,contract,source,reason,checker)
        self.goals.append(g)
        return g

    def repair_shape(self,ctx,result,cap):
        """Spend research on proposal construction, then solve credit on complete replay."""
        ev = result.get('evidence',{})
        m = self.research
        if (m.cap==0 or cap<=0 or result['status']=='candidate' or 'task' not in ev
                or not any(q['d'] for q in ev.get('questions',()))):
            return result
        key = ctx['task_digest']
        goal = self.goal(key,'integer_cover','shape',result['reason'],'shape.kernel')
        goal.record('obstruction',result['paid'],operations=ev['obstructions'])
        start = m.paid
        try:
            g = self.workspace(m)
            subject = {k:v for k,v in ctx['mission'].items() if k in ('schema','kind','term','parameters')}
            spec = scientist.goal(g,subject,key)
            a = g.request(spec,goal,m)
            self.cover = goal.question
            if not a or not a.get('method'):
                return result
            lib = Knowledge(dict(shape=g.shape))
            method = lib.find('shape',a['method'])
            if method is None:
                goal.record('unavailable')
                return result
            policy = lib.resolve(method)
            m.pay('goal_proposal',1+len(canonical(policy))//32)
            self.method = method.id
        except (graph.Blocked,Exhausted) as err:
            goal.record('deferred',reason=str(err) or 'research budget')
            return result
        finally:
            goal.record('discovery',m.paid-start)
        trial = kernel.attempt(ctx['mission'],policy,cap,prepared=(ctx['task'],key))
        goal.record('replay',trial['paid'],method=method.id,status=trial['status'])
        result['paid'] += trial['paid']
        result['ledger']['shape/replay'] = trial['paid']
        if trial['status']=='candidate':
            verified = trial['evidence']
            verified.update(method=method.id,source=method.source,novel=method.source!=key,
                            question=goal.question,discovered=True)
            result.update(status='candidate',kind='computed',answer=trial['answer'],evidence=verified)
            result.pop('reason',None)
        return result

    def finish(self,report,failed,*,persist=True):
        safe = persist and not failed and report['status']!='undecided'
        accepted = safe and not self.frozen and report.get('solved_by')=='represent'
        if accepted and self.quotient:
            import quotient
            key,record = self.quotient
            updated = {**self.state.get('quotients',{}),key:record}
            quotient.validate(updated)
            self.state['quotients'] = updated
        if accepted and self.forms:
            import relations
            relations.publish(self.state,self.forms)
        if self.pending is not None and safe and not self.frozen:
            g = self.pending
            graph.check(g.d)
            learn.check(g.shape)
            self.state.update(questions=g.d,shape=g.shape)
        if self.research.paid:
            r = dict(work=self.research.paid,ledger=dict(self.research.count))
            if safe and self.cover:
                r['question'] = self.cover
                if self.method:
                    r['question_covered'] = self.method
            report['discovery'] = r
        for goal in self.goals:
            goal.record('grade',result=next((x.get('check') for x in report['routes']
                        if x['name']==goal.source),None),published=bool((accepted and (self.forms or self.quotient)) or (safe and not self.frozen
                        and self.pending is not None and goal.question is not None)))
        return [g.receipt() for g in self.goals]
