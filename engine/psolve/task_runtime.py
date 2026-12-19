"""V192 exact B request/result binding + V190 shared-open dependency graph.

The common runtime owns all live requests, not a single call stack. A
worklet may suspend on one child; multiple worklets can share that exact
pending request. Only the F3 explicit local proof kernel checks proofs.
No inherited mathematical adapter or evaluator is available.
"""
from . import base_objects as O, base_engine as B, structural_tasks as T
from . import proof_rules as Q, programs as P, scoped_proof as C, support_tasks as S
from . import meta_policy as M, task_composition as F, meta_portfolio as MP, dependent_build as DB, typed_repair as TR
from . import recursive_programs as R, information_tasks as I, representation_tasks as RP, interface_reuse as IR
from . import construction as GC, construction_policy as SP, strategy_composition as SC
from . import strategy_tasks as ST, completion_tasks as CT, completion_feedback as CF, completion_population as PF
from .program_kernel import Invalid
from .residual_unified import Stop


class TaskRuntime:
    def __init__(self,a,m,cap,emit,strategy_composition=False,strategy_config=None):
        self.a,self.m,self.cap,self.emit=a,m,cap,emit
        self.strategy_config=strategy_config
        self._active={};self.memo=SC.Memo(strategy_composition);self.unresolved={};self.waiting={}
        self.links={};self.parents={};self.children={};self.wrappers={}
        self.completed=[];self._construction_policy_arms={}
        self.construction_index={'task/synthesize':[],'task/construction-policy':[]}

    @property
    def active(self):return list(self._active)

    def proof_task(self,goal,context=None):
        return C.task(self.a,goal,context)

    def goal(self,t):
        if t.op in ('task/evaluate','task/reduce','task/subtask','task/name'):t=self.leaf(t)
        return C.goal_context(self.a,t.args[0] if t.op in ('task/support','task/policy','task/portfolio','task/fuse','task/build','task/service','task/repair','task/recursive-call','task/information','task/representation','task/synthesize','task/construction-policy',CT.KIND,*CF.KINDS,PF.KIND,*ST.KINDS) else t)[0]

    def context(self,t):
        if t.op in ('task/evaluate','task/reduce','task/subtask','task/name'):t=self.leaf(t)
        return C.goal_context(self.a,t.args[0] if t.op in ('task/support','task/policy','task/portfolio','task/fuse','task/build','task/service','task/repair','task/recursive-call','task/information','task/representation','task/synthesize','task/construction-policy',CT.KIND,*CF.KINDS,PF.KIND,*ST.KINDS) else t)[1]

    def leaf(self,t):
        # Structural wrapper traversal only; no solved dependency supplied.
        seen=set()
        while t not in seen:
            seen.add(t);c=self.child(t)
            if c is None:return t
            t=c
        raise Invalid('cyclic task wrapper')

    def event(self,status,t,**kw):
        self.emit(dict(status=status,task=self.a.pack_evidence(t),paid=self.m.paid,**kw))

    def count(self):return len(self._active)+len(self.memo)+len(self.unresolved)

    def owns(self,t):
        return isinstance(t,O.B) and t.kind=='apply' and self.a.rows.get(t.ref.slot) is t

    def is_active(self,t):return t in self._active

    def child(self,t,verification=False):
        a=self.a
        if t.op=='task/evaluate':return T.frozen(a,t)
        if t.op=='task/reduce':
            g,s=O.need(t,'task/reduce',2)
            if s is not B.declare(a,()):raise Invalid('open reduction has no strict adapter')
            return self.proof_task(g)
        if t.op=='task/subtask':return O.need(t,'task/subtask',1)[0]
        if t.op=='task/name':return O.need(O.need(t,'task/name',1)[0],'claim',2)[0]
        if t.op==CT.KIND:
            if not self.strategy_config or not self.strategy_config.get('unified_completion',False):raise Invalid('completion disabled')
            CT.parts(a,None,t,self.memo);return None
        if t.op==PF.KIND:
            if not self.strategy_config or not self.strategy_config.get('population_feedback',False):raise Invalid('population feedback disabled')
            PF.parts(a,a,t,self.memo);return None
        if t.op in CF.KINDS:
            if not self.strategy_config or not self.strategy_config.get('completion_feedback',False):raise Invalid('completion feedback disabled')
            CF.parts(a,a,t,self.memo);return None
        if t.op=='task/recursive-call':R.parts(a,t);return None
        if t.op=='task/support':S.parts(a,t);return None
        if t.op=='task/information':I.parts(a,t);return None
        if t.op=='task/representation':RP.parts(a,t);return None
        if t.op=='task/policy':M.parts(a,t);return None
        if t.op=='task/portfolio':MP.parts(a,t);return None
        if t.op=='task/fuse':F.parts(a,t);return None
        if t.op in ('task/build','task/service'):DB.parts(a,t);return None
        if t.op=='task/synthesize':GC.parts(a,t,self.memo);return None
        if t.op=='task/construction-policy':SP.parts(a,t,self.memo);return None
        if t.op in ST.KINDS:
            if not self.strategy_config or not self.strategy_config.get('strategy_episode_width',0) or not self.strategy_config.get('strategy_recursive_tasks',True):raise Invalid('strategy tasks disabled')
            ST.parts(a,t);return None
        if t.op=='task/repair':TR.parts(a,None if verification else self.m,t,self.memo);return None
        if t.op in ('task/prove','task/return'):
            C.validate_task(a,t)
            if t.op=='task/return':
                original,lift=O.need(t,'task/return',2)
                C.validate_task(a,lift)
                if self.goal(lift) in C.parts(a,self.context(original))[0]:
                    raise Invalid('return premise already available')
            return None
        raise Invalid('unsupported B task kind')

    def result(self,t):
        self.m.pay('B_task_lookup');return self.memo.get(t)

    def value_proof(self,t):
        r=self.result(t)
        if r is None:return None
        bound,v,p=O.need(r,'task/result',3)
        if bound is not t or v is not C.result_value(self.a,t):raise Invalid('foreign or non-proof result')
        return p

    # V190 cycle test follows the actual open dependency graph, not merely
    # membership in a stack. Only structural B links are traversed.
    def cyclic(self,parent,t,charge=True):
        todo=[t];seen=set()
        while todo:
            x=todo.pop()
            if charge:self.m.pay('B_task_cycle_visit')
            if x is parent:return True
            if x in seen:continue
            seen.add(x)
            c=self.waiting.get(x)
            if c is not None:todo.append(c)
            for owner in self.children.get(x,()):
                if charge:self.m.pay('B_task_cycle_link')
                todo.append(self.links[owner][1])
        return False

    def _link(self,owner,parent,t):
        if owner in self.links:raise Invalid('worklet already suspended')
        self.links[owner]=(parent,t)
        self.children.setdefault(parent,{})[owner]=None
        self.parents.setdefault(t,{})[owner]=None

    def detach(self,owner):
        if owner not in self.links:return None
        self.m.pay('B_task_detach')
        parent,t=self.links.pop(owner)
        for index,key in ((self.children,parent),(self.parents,t)):
            del index[key][owner]
            if not index[key]:del index[key]
        return t

    def dependents(self,t):
        self.m.pay('B_task_waiters',1+len(self.parents.get(t,())))
        return tuple(self.parents.get(t,()))

    def demanded(self,t):
        return bool(self.parents.get(t) or self.wrappers.get(t))

    def request(self,parent,t,owner=None,wrapper=False):
        if not self.owns(t):raise Invalid('foreign or malformed B task')
        if parent is None:
            if self._active:raise Invalid('root while tasks are active')
        elif parent not in self._active:raise Invalid('request parent not active')
        if t.op==CT.KIND:
            anchor,_,_=CT.parts(self.a,None,t,self.memo)
            if not self.strategy_config or not self.strategy_config.get('unified_completion',False):raise Invalid('completion disabled')
            if parent is not None and self.context(parent) is not C.goal_context(self.a,anchor)[1]:raise Invalid('completion foreign consumer scope')
        if t.op==PF.KIND:
            anchor,_=PF.parts(self.a,self.a,t,self.memo)
            if parent is None or wrapper or owner is None or self.context(parent) is not C.goal_context(self.a,anchor)[1]:raise Invalid('population requires owned same-scope consumer')
        if t.op in CF.KINDS:
            anchor,_=CF.parts(self.a,self.a,t,self.memo)
            if parent is None or wrapper or owner is None or self.context(parent) is not C.goal_context(self.a,anchor)[1]:
                raise Invalid('completion feedback requires actual same-scope consumer')
        if t.op=='task/recursive-call' and (wrapper or owner is None or not R.allowed_parent(self.a,parent,t)):
            raise Invalid('recursive call requires exact consumer or descending same-name call')
        if t.op in ('task/information','task/representation') and (parent is not t.args[0] or wrapper or owner is None):
            raise Invalid('information requires actual consuming proof worklet')
        if t.op=='task/representation':
            _,record,q,_=RP.parts(self.a,t)
            if self.memo.get(q) is not record:raise Invalid('representation requires checked information dependency')
        if t.op=='task/construction-policy' and (wrapper or owner is None or not SP.allowed_parent(self.a,parent,t,self.memo)):
            raise Invalid('construction policy requires an actual synthesis consumer')
        if t.op in ST.KINDS:
            if wrapper or owner is None or not ST.allowed_parent(self.a,parent,t):raise Invalid('foreign strategy consumer')
            if t.op==ST.KINDS[0]:
                prefix=t.args[1].args[1]
                if any(self.memo.get(r.args[0]) is not r for r in prefix.args[6].args[1].args):raise Invalid('foreign strategy prefix')
        if t.op=='task/repair':
            if parent is None or parent is not t.args[0] or wrapper or owner is None:
                raise Invalid('repair requires actual consuming proof worklet')
        if t.op=='task/fuse':
            consumer,job,*_=F.parts(self.a,t)
            if parent is None or parent is not consumer or wrapper or owner is not job:
                raise Invalid('composition requires its actual consuming worklet')
        self.m.pay('B_subtask')
        if parent is not None:
            self.event('task_dependency',t,parent=self.a.pack_evidence(parent))
            if self.cyclic(parent,t):
                self.event('cyclic_task_rejected',t);return 'cycle',None
            # A not-yet-open structural wrapper has no waiting edge in
            # the graph. Check its prospective chain before mutating it,
            # or an ancestor could be linked through a new name/subtask.
            q=t;seen=set()
            while q.op in ('task/evaluate','task/reduce','task/subtask','task/name') and q not in self.memo and q not in self.unresolved and q not in self._active:
                self.m.pay('B_task_wrapper_cycle')
                if q in seen:raise Invalid('cyclic prospective wrapper')
                seen.add(q);q=self.child(q)
                if self.cyclic(parent,q):
                    self.event('cyclic_task_rejected',t);return 'cycle',None
        if not wrapper and parent is not None:
            owner=parent if owner is None else owner
            if not self.owns(owner) or owner in self.links:raise Invalid('invalid worklet request token')
        kind,value=self._dispatch(t)
        if parent is not None and not wrapper and kind in ('open','pending'):
            self._link(owner,parent,t)
        return kind,value

    def _dispatch(self,t):
        self.m.pay('B_task')
        if t in self.memo:
            self.event('shared_task_result',t);return 'solved',self.memo[t]
        if t in self.unresolved:
            self.event('shared_bounded_outcome',t);return 'unresolved',None
        if t in self._active:
            self.event('shared_open_task',t);return 'pending',t
        if self.count()>=self.cap:raise Stop('B task state cap')
        c=self.child(t)
        if t.op=='task/fuse':
            # Inline, bounded, read-only capability. Verify the whole grant
            # before mutating any task state; no pending link is created.
            p=F.compute(self.a,self.m,t,self.memo);v=F.binding(self.a,t,p,self.memo)
            self._active[t]=None;self.event('task_opened',t)
            return 'solved',self._record(t,v,p)
        self._active[t]=None;self.event('task_opened',t)
        if c is None:return 'open',t
        self.waiting[t]=c;self.wrappers.setdefault(c,{})[t]=None
        try:k,v=self.request(t,c,wrapper=True)
        except Invalid as e:
            self._abandon(t,'invalid dependent adapter: '+str(e));return 'unresolved',None
        if k in ('open','pending'):return k,v
        if k=='solved':
            self._settle_wrapper(t,v)
            if t in self.memo:return 'solved',self.memo[t]
            return 'unresolved',None
        self._abandon(t,'bounded dependency not solved')
        return 'unresolved',None

    def _top(self,t):
        if t not in self._active:raise Invalid('task settlement not active')

    def _remove(self,t):
        del self._active[t]
        self._construction_policy_arms.pop(t,None)
        c=self.waiting.pop(t,None)
        if c is not None:
            del self.wrappers[c][t]
            if not self.wrappers[c]:del self.wrappers[c]

    def index_construction(self,r):
        # Derived exact task-kind projection, not another result authority.
        # Rebuild in the same memo order on restore; no untrusted index wire.
        rows=self.construction_index.get(r.args[0].op)
        if rows is not None:
            self.a.pay('construction_index_record');rows.append(r)
            self.memo.register(self.a,r)

    def _record(self,t,v,p):
        self._top(t);self.m.pay('B_task_settle')
        r=self.a.call('task/result',t,v,p)
        self._remove(t);self.memo[t]=r;self.index_construction(r);self.completed.append(t)
        self.event('task_checked_result',t,result=self.a.pack_evidence(r))
        return r

    def _abandon(self,t,reason):
        self._top(t);self.m.pay('B_task_unresolved')
        self._remove(t);self.unresolved[t]=self.a.datum(reason);self.completed.append(t)
        self.event('task_bounded_unresolved',t,reason=reason)

    def cancel(self,t):
        """V190 orphan cancellation is not failed proof search."""
        self._top(t)
        if self.demanded(t) or self.children.get(t):
            raise Invalid('cancelling demanded or linked task')
        child=self.waiting.get(t)
        self.m.pay('B_task_cancel');self._remove(t)
        self.event('task_abandoned_unneeded',t)
        return child

    def reopen(self,t):
        if t not in self.unresolved or t in self._active or t in self.memo:
            raise Invalid('not a bounded unresolved task')
        self.m.pay('B_task_reopen');del self.unresolved[t];self.event('task_reopened',t)

    def drain_completed(self):
        rows=tuple(self.completed);self.completed.clear();return rows

    def _settle_wrapper(self,t,r):
        a=self.a
        child,v,p=O.need(r,'task/result',3)
        if self.waiting.get(t) is not child or self.child(t) is not child or self.memo.get(child) is not r:
            raise Invalid('foreign dependent result')
        if t.op=='task/name':
            claim,=O.need(t,'task/name',1);_,expected=O.need(claim,'claim',2)
            if v is not expected:
                self._abandon(t,'checked claim result differs from contract');return None
            v=a.call('definition/checked',claim)
        return self._record(t,v,a.call('proof/task-dependency',r))

    def _return_to_wrappers(self,t,r):
        todo=[(t,r)]
        while todo:
            child,value=todo.pop()
            for parent in tuple(self.wrappers.get(child,())):
                self.m.pay('B_task_wrapper_return')
                if value is None:self._abandon(parent,'bounded dependency not solved');out=None
                else:out=self._settle_wrapper(parent,value)
                todo.append((parent,out))

    def complete_proof(self,t,p):
        a=self.a;m=self.m;self._top(t)
        original=C.claim_task(a,t)
        rule,payload,children=C.proof_parts(a,original,p)
        if t.op=='task/return':
            lift=t.args[1]
            if rule.atom!=C.RETURN_RULE or payload.args!=(self.goal(lift),):
                raise Invalid('foreign dependent return certificate')
            first=self.result(lift)
            if first is None:raise Invalid('missing checked lift result')
            second=C.return_request(a,t,first)
            returned=self.result(second)
            if returned is None:raise Invalid('missing checked return result')
            if children.args!=(first.args[2],returned.args[2]):
                raise Invalid('return certificate differs from checked dependencies')
        needs=C.checked_premises(a,m,original,rule.atom,payload.args)
        if len(needs)!=len(children.args):raise Invalid('proof arity')
        for need,child in zip(needs,children.args):
            if self.value_proof(need) is not child:
                # Preserve legacy optimized replay for old closed proofs;
                # scoped proofs use sequent-bound replay, never old memo.
                if p.op=='proof/step':P.checked(a,m,p)
                else:C.replay(a,m,original,p)
                break
        if t.op=='task/return' and tuple(needs)!=(lift,second):
            raise Invalid('return request binding')
        r=self._record(t,C.result_value(a,t),p);self._return_to_wrappers(t,r)
        return r

    def complete_recursive(self,t,rows,proof):
        self._top(t);a=self.a
        p=a.call('evidence/recursive-call',t,rows,proof)
        v=R.binding(a,self.m,t,p,self.memo)
        r=self._record(t,v,p);self._return_to_wrappers(t,r)
        return r

    def complete_repair(self,t):
        self._top(t);p=TR.compute(self.a,self.m,t,self.memo)
        v=TR.binding(self.a,self.m,t,p,self.memo)
        r=self._record(t,v,p);self._return_to_wrappers(t,r)
        return r

    def complete_synthesis(self,t,state,record):
        self._top(t);p=GC.certificate(self.a,t,state,record,self.memo)
        v=GC.result(self.a,p)
        r=self._record(t,v,p);self._return_to_wrappers(t,r)
        return r

    def construction_policy_arm(self,t,arm):
        self._top(t)
        old=self._construction_policy_arms.get(t,())
        if len(old)>=2 or arm is not t.args[5+len(old)]:raise Invalid('construction policy arm order')
        row=SP.trial(self.a,self.m,t,arm,self.memo)
        self._construction_policy_arms[t]=(*old,row)
        return row

    def restore_construction_policy_arms(self,t,rows):
        self._top(t)
        if t in self._construction_policy_arms or len(rows)>2:raise Invalid('duplicate construction policy arms')
        for row,arm in zip(rows,t.args[5:7]):SP.replay_arm(self.a,t,row,arm,self.memo)
        self._construction_policy_arms[t]=rows

    def complete_construction_policy(self,t,rows):
        self._top(t)
        if self._construction_policy_arms.get(t,())!=rows:raise Invalid('construction policy arms not runtime-owned')
        p=SP.report(self.a,t,rows,self.memo)
        # Each arm was actually metered by this runtime (or independently
        # replayed from a checkpoint); selection is rechecked at settlement.
        v=SP.result(self.a,p)
        r=self._record(t,v,p);self._return_to_wrappers(t,r)
        return r

    def complete_strategy(self,t):
        self._top(t);a=self.a
        if t.op==ST.KINDS[2]:
            p=ST.arm_run(a,self.m,t,self.strategy_config);v=ST.arm_value(a,t,p)
        elif t.op==ST.KINDS[1]:v,p=ST.region_result(a,t,self.memo)
        elif t.op==ST.KINDS[0]:v,p=ST.search_result(a,t,self.memo)
        else:raise Invalid('not strategy task')
        r=self._record(t,v,p);self._return_to_wrappers(t,r);return r

    def complete_build(self,t,rows):
        self._top(t);p=DB.certificate(self.a,self.m,t,rows,self.memo)
        v=DB.result(self.a,t,p)
        r=self._record(t,v,p);self._return_to_wrappers(t,r)
        return r

    def complete_progress(self,t,rows,record=None,debt=None,reason=None):
        self._top(t);p=CT.certificate(self.a,self.m,t,rows,self.memo,record,debt,reason,self.unresolved)
        r=self._record(t,CT.result(self.a,t,p),p);self._return_to_wrappers(t,r);return r

    def complete_population(self,t):
        self._top(t);p=PF.compute(self.a,self.m,t,self.memo)
        r=self._record(t,PF.binding(self.a,t,p),p);self._return_to_wrappers(t,r);return r

    def complete_feedback(self,t):
        self._top(t);p=CF.compute(self.a,self.m,t,self.memo)
        r=self._record(t,CF.binding(self.a,t,p),p);self._return_to_wrappers(t,r);return r

    def complete_representation(self,t):
        self._top(t);p=RP.compute(self.a,self.m,t,self.memo)
        r=self._record(t,RP.binding(self.a,t,p),p);self._return_to_wrappers(t,r)
        return r

    def complete_information(self,t):
        self._top(t);p=I.compute(self.a,self.m,t,self.memo)
        r=self._record(t,I.binding(self.a,t,p),p);self._return_to_wrappers(t,r)
        return r

    def complete_interface(self,t,source):
        # Non-proof result only. The common runtime verifies the exact
        # checked source receipt and full target interface before allowing
        # a transferred profile into memo. Normal checkpoint restoration
        # still independently rebuilds I.compute/RP.compute for every result.
        self._top(t);a=self.a
        p,contract=IR.transfer(a,self.m,t,source,self.memo)
        if t.op=='task/information':v=I.binding(a,t,p)
        elif t.op=='task/representation':v=RP.binding(a,t,p)
        else:raise Invalid('unadmitted transferred profile')
        r=self._record(t,v,p);self._return_to_wrappers(t,r)
        return r,contract

    def complete_support(self,t):
        self._top(t)
        p=S.compute(self.a,self.m,t,self.cap)
        r=self._record(t,S.binding(self.a,t,p),p);self._return_to_wrappers(t,r)
        return p

    def support_value(self,t):
        r=self.result(t)
        if r is None:return None
        bound,v,p=O.need(r,'task/result',3)
        if bound is not t or v is not S.binding(self.a,t,p):
            raise Invalid('foreign support result')
        # Before consuming an analysis, independently verify the frozen
        # graph result under the same shared meter. Never a theorem of math.
        S.replay(self.a,self.m,t,p,self.cap)
        return p

    def complete_policy(self,t,r0,r1):
        self._top(t)
        p=M.report(self.a,self.m,t,r0,r1)
        r=self._record(t,M.binding(self.a,t,p),p);self._return_to_wrappers(t,r)
        return p

    def policy_value(self,t):
        r=self.result(t)
        if r is None:return None
        bound,v,p=O.need(r,'task/result',3)
        if bound is not t or v is not M.binding(self.a,t,p):
            raise Invalid('foreign policy result')
        return p

    def complete_portfolio(self,t,rows):
        self._top(t)
        p=MP.report(self.a,self.m,t,rows)
        r=self._record(t,MP.binding(self.a,t,p),p);self._return_to_wrappers(t,r)
        return p

    def portfolio_value(self,t):
        r=self.result(t)
        if r is None:return None
        bound,v,p=O.need(r,'task/result',3)
        if bound is not t or v is not MP.binding(self.a,t,p):raise Invalid('foreign portfolio result')
        return p

    def abandon_proof(self,t,reason):
        self.goal(t);self._abandon(t,reason);self._return_to_wrappers(t,None)

    def snapshot(self):
        a=self.a
        return a.call('runtime/task-graph',a.seq(*self._active),a.seq(*self.memo.values()),
            a.seq(*(a.seq(t,v) for t,v in self.unresolved.items())),
            a.seq(*(a.seq(t,v) for t,v in self.waiting.items())),
            a.seq(*(a.seq(k,p,t) for k,(p,t) in self.links.items())),a.seq(*self.completed))

    @classmethod
    def restore(cls,a,m,cap,emit,s,strategy_composition=False,strategy_config=None):
        active,memo,unresolved,waiting,links,completed=O.need(s,'runtime/task-graph',6)
        if any(x.kind!='tuple' for x in (active,memo,unresolved,waiting,links,completed)):
            raise Invalid('task-state container')
        o=cls(a,m,cap,emit,strategy_composition,strategy_config);o._active=dict.fromkeys(active.args)
        if len(o._active)!=len(active.args):raise Invalid('duplicate active task')
        if any(t.op=='task/fuse' for t in active.args):raise Invalid('inline composition cannot be suspended')
        for r in memo.args:
            t,v,p=O.need(r,'task/result',3)
            if t in o.memo:raise Invalid('duplicate task result')
            c=o.child(t,verification=True)
            if c is None and t.op==CT.KIND:
                if v is not CT.binding(a,None,t,p,o.memo):raise Invalid('checkpoint completion binding')
            elif c is None and t.op==PF.KIND:
                if v is not PF.binding(a,t,p) or PF.compute(a,a,t,o.memo) is not p:raise Invalid('checkpoint population profile')
            elif c is None and t.op in CF.KINDS:
                if v is not CF.binding(a,t,p) or CF.compute(a,a,t,o.memo) is not p:raise Invalid('checkpoint feedback profile')
            elif c is None and t.op=='task/support':
                if v is not S.binding(a,t,p):raise Invalid('checkpoint support binding')
            elif c is None and t.op=='task/representation':
                if v is not RP.binding(a,t,p) or RP.compute(a,a,t,o.memo) is not p:raise Invalid('checkpoint representation result binding')
            elif c is None and t.op=='task/information':
                if v is not I.binding(a,t,p) or I.compute(a,a,t,o.memo) is not p:raise Invalid('checkpoint information result binding')
            elif c is None and t.op=='task/recursive-call':
                if v is not R.binding(a,a,t,p,o.memo):raise Invalid('checkpoint recursive result binding')
            elif c is None and t.op=='task/repair':
                if v is not TR.binding(a,None,t,p,o.memo):raise Invalid('checkpoint typed repair binding')
            elif c is None and t.op=='task/construction-policy':
                if v is not SP.binding(a,t,p,o.memo,verify=True):raise Invalid('checkpoint construction policy binding')
            elif c is None and t.op in ST.KINDS:
                if v is not ST.binding(a,t,p,o.memo,strategy_config,verify=True):raise Invalid('checkpoint strategy result binding')
            elif c is None and t.op=='task/synthesize':
                if v is not GC.binding(a,t,p,o.memo):raise Invalid('checkpoint synthesis binding')
            elif c is None and t.op in ('task/build','task/service'):
                if v is not DB.binding(a,None,t,p,o.memo):raise Invalid('checkpoint construction binding')
            elif c is None and t.op=='task/fuse':
                if v is not F.binding(a,t,p,o.memo):raise Invalid('checkpoint composition binding')
            elif c is None and t.op=='task/portfolio':
                if v is not MP.binding(a,t,p):raise Invalid('checkpoint portfolio binding')
            elif c is None and t.op=='task/policy':
                if v is not M.binding(a,t,p):raise Invalid('checkpoint policy binding')
            elif c is None:
                if v is not C.result_value(a,t):raise Invalid('checkpoint proof result binding')
                rule,pl,ch=C.proof_parts(a,C.claim_task(a,t),p)
                if t.op=='task/return':
                    lift=t.args[1];first=o.memo.get(lift)
                    if rule.atom!=C.RETURN_RULE or pl.args!=(o.goal(lift),) or first is None:
                        raise Invalid('checkpoint lift binding')
                    second=C.return_request(a,t,first)
                    if second not in o.memo or ch.args!=(first.args[2],o.memo[second].args[2]):
                        raise Invalid('checkpoint return binding')
            else:
                child_result,=O.need(p,'proof/task-dependency',1)
                if o.memo.get(c) is not child_result:raise Invalid('checkpoint dependent result binding')
                cv=O.need(child_result,'task/result',3)[1]
                if t.op=='task/name':
                    claim,=O.need(t,'task/name',1);_,expected=O.need(claim,'claim',2)
                    if cv is not expected or v is not a.call('definition/checked',claim):
                        raise Invalid('checkpoint name result binding')
                elif cv is not v:raise Invalid('checkpoint wrapper result binding')
            o.memo[t]=r;o.index_construction(r)
        for dest,rows in ((o.unresolved,unresolved),(o.waiting,waiting)):
            for row in rows.args:
                if row.kind!='tuple' or len(row.args)!=2 or row.args[0] in dest:raise Invalid('task-state row')
                dest[row.args[0]]=row.args[1]
        if any(t.op=='task/fuse' for t in o.unresolved):raise Invalid('inline composition cannot be unresolved')
        states=set(o._active)|set(o.memo)|set(o.unresolved)
        if len(states)!=o.count() or o.count()>cap:raise Invalid('disjoint task states')
        for t,c in o.waiting.items():
            if t not in o._active or o.child(t) is not c or c not in o._active:
                raise Invalid('invalid suspended wrapper')
            o.wrappers.setdefault(c,{})[t]=None
        for row in links.args:
            if row.kind!='tuple' or len(row.args)!=3:raise Invalid('task link shape')
            k,p,t=row.args
            if p not in o._active or t not in o._active or not o.owns(k) or k in o.links:
                raise Invalid('invalid open worklet link')
            o._link(k,p,t)
        for p,t in list(o.waiting.items())+list(o.links.values()):
            if o.cyclic(p,t,charge=False):raise Invalid('cyclic checkpoint links')
        o.completed=list(completed.args)
        if any(t not in o.memo and t not in o.unresolved for t in o.completed):
            raise Invalid('foreign task completion')
        return o
