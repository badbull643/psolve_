"""V190 worklet agenda + V204 acquired dependency continuations on V210 B.

Each proof obligation has independently resumable primitive and learned
producers and competing checked inference continuations. The common B
runtime shares both open and checked obligations. Scheduling and paid
backpressure concern worklets, never a mathematical carrier or answer.
"""
from . import base_objects as O,proof_rules as Q,syntax_growth as G,program_learning as L,programs as P,learned_dispatch as V,structural_tasks as T
from .task_runtime import TaskRuntime
from . import recursive_programs as R, information_tasks as I, representation_tasks as RP, service_learning as SL, class_matching as CM, interface_reuse as IR
from . import scoped_proof as C,context_space as CS,support_tasks as S,dependent_build as DB,typed_repair as TR
from .worklets import Worklets
from . import construction as GC, reasoning_bridge as RB, construction_policy as SP, construction_economics as EC
from . import meta_policy as M,task_composition as F,meta_portfolio as MP, strategy_episode as SE, strategy_tasks as ST
from . import strategy_handoff as SH, construction_learning as CL, goal_construction as GD, construction_composition as CO
from .proof_frontier import ProofFrontier
from .equivalence_graph import EqualityGraph
from .alias_evidence import AliasEvidence
from .program_kernel import Invalid
from .residual_unified import Stop
from . import completion_tasks as CT, completion_feedback as CF, completion_population as PF
from . import proof_transfer as PT, durable_fragments as DF, induced_interfaces as IF, hypothesis_runtime as HR, cold_runtime as CR, cold_composition as CC, graph_interfaces as GI, cut_interfaces as CI, occurrence_interfaces as OI


class Discovery:
    def __init__(self,a,m,task,config):
        self.a,self.m,self.task,self.config=a,m,task,config
        a.evidence_enabled=config.get('structural_representation_optimization',True)
        self.choices=CL.Book(a,m,config['library_cap'],config.get('construction_learning',False),config.get('durable_fragments',False),config.get('induced_interfaces',False),config.get('graph_interfaces',False),config.get('cut_interfaces',False),config.get('cut_wide',False),config.get('occurrence_interfaces',False),config.get('occurrence_counts',False),config.get('hypergraph_interfaces',False),config.get('hypergraph_batch',False),config.get('hypergraph_programs',False),config.get('hypergraph_proof_reuse',False),config.get('hypergraph_composition',False),config.get('hypergraph_subprogram_reuse',False),config.get('hypergraph_economics',False),config.get('hypergraph_economic_feedback',False),config.get('hypergraph_capabilities',False),config.get('capability_composition',False),config.get('parameterized_interfaces',False),config.get('parameterized_proof_composition',False),config.get('structural_views',False),config.get('learned_views',False))
        self.goal_choices=GD.Book(a,m,config.get('goal_construction',False))
        self.composed_choices=CO.Book(a,m,config.get('construction_composition',False),config.get('construction_revision',False))
        self.growth=None;self.learn=L.Programs(a,m,config['library_cap']);self.recursive=R.Book(a,m);self.information=I.Book(a,m);self.services=SL.Book(a,m,config['library_cap'])
        self.feedback_origins=[];self.population_launches=[];self.events=[];self.tasks=TaskRuntime(a,m,config['frontier_states'],self.log,config.get('structural_strategy_composition',True),config)
        self.root=self.tasks.goal(self.tasks.leaf(task));self.contexts={};self.cut_attempted=False
        self.agenda=Worklets(a,m,config['frontier_states'],self.log,checked_continuations=config.get('checked_continuations',False),global_purchases=config.get('global_purchases',False),progress_purchases=config.get('proof_progress_purchases',False))
        self.frontier=ProofFrontier(a,m,config['frontier_states'])
        self.equivalence=EqualityGraph(a,m,config['frontier_states'])
        self.class_matches=CM.Book(a,m);self.interfaces=IR.Book(a,m)
        self.aliases=AliasEvidence(a,m,config['frontier_states'])
        self.fragments=F.Book(a,m,config['frontier_states'])
        self.fail_scope={}
        self.expansions=self.attempts=self.rejected=self.depth_limits=self.duplicates=0
        self.memo_hits=self.learned_hits=self.learned_rejected=self.solved=self.failed_count=self.pending_hits=0
        self.status='ready';self.certificate=None;self.active=None;self.acquisition=None
        self.root_task=None;self.repair_attempted=False
        self.meta_attempted=False;self.meta_job=None;self.meta_lease=0
        self.meta_incumbent=None;self.meta_selection=None;self.meta_used=False
        self.strategy_episode=SE.Book(a,config.get("strategy_episode_width",0))

    @property
    def library(self):return self.a.seq(*self.learn.entries)

    @property
    def pool(self):return self.a.seq(*(self.growth.pool if self.growth else ()))

    @property
    def grammar_layers(self):return self.growth.stats() if self.growth else ()

    def log(self,event):self.events.append(event)

    def revision(self):return len(self.learn.entries)+len(self.growth.defs)+len(self.recursive.entries)

    def proof_plans(self,t):
        a,m,cat=self.a,self.m,self.choices.inherited
        if self.config.get('induced_interfaces',False):return IF.plans(a,m,t,cat,self.config.get('induced_hypotheses',True))
        return (DF if self.config.get('durable_fragments',False) else PT).plans(a,m,t,cat)

    def open_group(self,t,depth,priority):
        a=self.a;g=self.tasks.goal(t);self.m.pay('agenda_open')
        self.agenda.open_group(t,depth,self.revision())
        if t.op=='task/recursive-call':
            if R.parts(a,t)[1] not in self.recursive.entries.values():raise Invalid('unadmitted recursive name')
            inherited=R.parts(a,t)[1] in self.recursive.inherited.values()
            self.agenda.spawn(t,'recursive','recursive-call',a.call('worklet/recursive-call',a.atom(None),a.atom(None),a.seq(),*((a.atom(None),) if inherited else ())),priority)
            return
        if t.op=='task/portfolio':
            self.agenda.spawn(t,'meta','portfolio-trial',a.call('worklet/portfolio-trial',a.seq()),priority)
            return
        if t.op=='task/policy':
            self.agenda.spawn(t,'meta','policy-trial',a.call('worklet/policy-trial',a.atom(None),a.atom(None)),priority)
            return
        if t.op==PF.KIND:
            self.agenda.spawn(t,'information','information-profile',a.call('worklet/population-profile'),priority)
            return
        if t.op in CF.KINDS:
            self.agenda.spawn(t,'information','information-profile',a.call('worklet/completion-profile'),priority)
            return
        if t.op=='task/representation':
            if not RP.admitted(a,t,self.tasks.memo,self.information.offers):raise Invalid('unadmitted representation demand')
            self.agenda.spawn(t,'information','representation-profile',a.call('worklet/representation-profile'),priority)
            return
        if t.op=='task/information':
            if t not in self.information.offers:raise Invalid('unadmitted information demand')
            self.agenda.spawn(t,'information','information-profile',a.call('worklet/information-profile'),priority)
            return
        if t.op=='task/support':
            self.agenda.spawn(t,'support','support',a.call('worklet/support'),priority)
            return
        if t.op=='task/repair':
            self.agenda.spawn(t,'repair','repair-build',a.call('worklet/repair-build'),priority)
            return
        if t.op in ST.KINDS:
            self.agenda.spawn(t,'meta','strategy-node',a.call('worklet/strategy-node',a.seq()),priority)
            return
        if t.op=='task/construction-policy':
            self.agenda.spawn(t,'return','construction-policy',a.call('worklet/construction-policy',a.seq()),priority)
            return
        if t.op=='task/synthesize':
            enabled=self.config.get('structural_self_optimization',True) and self.strategy_episode.coordinator is None and not self.strategy_episode.bypass(t) and not (self.config.get('structural_handoffs',False) and SH.is_projection(t))
            economic=enabled and self.config.get('construction_policy_economics',True)
            before=self.m.paid;quotes=[]
            choice=SP.opportunity(a,self.m,t,self.tasks.memo,self.tasks.active,self.tasks.unresolved,economic,quotes.append,self.tasks.construction_index if economic else None) if enabled else None
            if economic:
                self.log(dict(status='construction_purchase_decision',task=a.pack_evidence(t),
                              decision=EC.summary(quotes[0]) if quotes else None,
                              decision_paid=self.m.paid-before,paid=self.m.paid))
            before=self.m.paid
            if choice is None:state=GC.state(a,t,self.tasks.memo,priced=economic)
            elif choice.op=='task/result':
                state=GC.frontier_state(a,t,self.tasks.memo,choice)
                self.log(dict(status='construction_policy_reused',task=a.pack_evidence(t),policy=a.pack_evidence(state.args[5] if state.op=='worklet/synthesis-frontier' else choice),paid=self.m.paid,
                              activation_paid=self.m.paid-before))
            else:
                state=a.call('worklet/synthesis-policy',choice)
                self.strategy_episode.arm()
                self.log(dict(status='construction_policy_demand',task=a.pack_evidence(t),request=a.pack_evidence(choice),paid=self.m.paid))
            self.agenda.spawn(t,'return','synthesis',state,priority)
            return
        if t.op==CT.KIND:
            _,_,prefix=CT.parts(a,self.m,t,self.tasks.memo)
            self.agenda.spawn(t,'return','build',a.call('worklet/completion',prefix),priority)
            return
        if t.op in ('task/build','task/service'):
            offer=self.services.offer(t,self.tasks.memo)
            state=a.call('worklet/build',a.seq()) if offer is None else a.call('worklet/service-contract',offer,a.seq())
            self.agenda.spawn(t,'return','build',state,priority)
            if offer is not None:self.log(dict(status='service_contract_offered',offer=a.pack_evidence(offer),paid=self.m.paid))
            return
        if t.op=='task/return':
            if self.config.get('construction_search',False):
                demand=GC.return_demand(a,t)
                state=a.call('worklet/return-synthesis',demand)
                self.log(dict(status='return_synthesis_demand',task=a.pack_evidence(t),request=a.pack_evidence(demand),paid=self.m.paid))
            else:
                plan=DB.return_plan(a,t);state=a.call('worklet/return-build',plan)
            self.agenda.spawn(t,'return','return',state,priority)
            return
        q=self.recursive.offer(t)
        if q is not None:
            self.agenda.spawn(t,'recursive','recursive-demand',a.call('worklet/recursive-demand',q),priority)
            self.log(dict(status='acquired_recursive_offered',task=a.pack_evidence(q),paid=self.m.paid))
            # A bounded first opportunity, not pruning: ordinary producers
            # remain ready and compete after the structural priority credit.
            priority+=R.PROBE_CREDIT
        if self.config.get('occurrence_interfaces',False) and t is self.root_task and t.op=='task/prove':
            os=OI.space(a,self.m,t,self.choices.inherited,self.config.get('occurrence_counts',False),self.config.get('hypergraph_interfaces',False),self.config.get('hypergraph_batch',False),self.config.get('hypergraph_programs',False),self.config.get('hypergraph_proof_reuse',False),self.config.get('hypergraph_composition',False),self.config.get('hypergraph_subprogram_reuse',False),self.config.get('hypergraph_economics',False),self.config.get('hypergraph_economic_feedback',False),self.config.get('hypergraph_capabilities',False),self.config.get('capability_composition',False),self.config.get('parameterized_interfaces',False),self.config.get('parameterized_proof_composition',False),self.config.get('structural_views',False),self.config.get('learned_views',False))
            if os is not None:
                self.agenda.spawn(t,'occurrence-search','producer',OI.initial(a,os),priority)
                priority+=OI.credit(os)
                self.log(dict(status='occurrence_offered',task=a.pack_evidence(t),space=a.pack_evidence(os),credit=OI.credit(os),paid=self.m.paid))
        if self.config.get('cut_interfaces',False) and t is self.root_task and self.choices.inherited is not CL.empty(a):
            cps=CI.plans(a,self.m,t,self.choices.inherited,self.config.get('cut_wide',False))
            if cps.args:
                self.agenda.spawn(t,'cut-transfer','producer',CI.initial(a,cps),priority)
                priority+=CI.CREDIT
                self.log(dict(status='cut_transfer_offered',task=a.pack_evidence(t),plans=a.pack_evidence(cps),credit=CI.CREDIT,paid=self.m.paid))
        transfer_available=False
        if self.config.get('proof_transfer',False) and t is self.root_task and self.choices.inherited is not CL.empty(a):
            try:plans=self.proof_plans(t)
            except Invalid:plans=a.seq()
            if plans.args:
                transfer_available=True
                if self.config.get('hypothesis_program',False):
                    state=HR.initial(a,self.m,t,self.choices.inherited,plans,self.config.get('hypothesis_policy',False))
                    self.agenda.spawn(t,'proof-transfer','producer',state,priority)
                    self.log(dict(status='hypothesis_policy_selected',task=a.pack_evidence(t),policy=a.pack_evidence(state.args[1]),paid=self.m.paid))
                    priority+=state.args[1].args[3].atom
                else:
                    self.agenda.spawn(t,'proof-transfer','producer',a.call('worklet/proof-transfer',plans,a.atom(0)),priority)
                    if self.config.get('induced_interfaces',False) and any(not row.args[5].atom for plan in plans.args for row in plan.args[5].args):
                        # A bounded paid-priority opportunity for actual incomplete interfaces.
                        # Other worklets remain runnable; no route is pruned.
                        priority+=IF.PROBE_CREDIT
                self.log(dict(status='proof_transfer_offered',task=a.pack_evidence(t),plans=a.pack_evidence(plans),paid=self.m.paid))
        if self.config.get('graph_interfaces',False) and t is self.root_task and self.choices.inherited is not CL.empty(a):
            gps=GI.plans(a,self.m,t,self.choices.inherited)
            if gps.args:
                self.agenda.spawn(t,'graph-transfer','producer',GI.initial(a,gps),priority)
                priority+=GI.CREDIT
                self.log(dict(status='graph_transfer_offered',task=a.pack_evidence(t),plans=a.pack_evidence(gps),credit=GI.CREDIT,paid=self.m.paid))
        cold_space=None
        if self.config.get('cold_acquisition',False) and t is self.root_task and not transfer_available:
            cold_space=self.goal_choices.create(t)
            if cold_space is not None:
                learn=self.config.get('cold_policy',True)
                compose=self.config.get('cold_composition',False) and CC.eligible(cold_space)
                search=CC.initial(a,cold_space,learn,self.config.get('cold_purchase',False)) if compose else CR.initial(a,cold_space,learn)
                self.agenda.spawn(t,'cold-search','producer',search,priority)
                credit=CR.credit(cold_space);priority+=credit
                if compose:self.log(dict(status='cold_composition_offered',task=a.pack_evidence(t),adaptive=self.config.get('cold_purchase',False),paid=self.m.paid))
                self.log(dict(status='cold_acquisition_offered',task=a.pack_evidence(t),recipes=len(cold_space.args[2].args),credit=credit,learned=self.config.get('cold_policy',True),paid=self.m.paid))
        rules=[]
        for rule in Q.HEADS:
            self.m.pay('agenda_rule_head')
            if rule in ('elementary-replace','exists-intro'):continue
            head=Q.HEADS[rule]
            if isinstance(head,list) and head[0]!=g.op:continue
            try:Q.head_matches(a,rule,g)
            except Invalid:continue
            rules.append(a.symbol(rule))
        self.agenda.spawn(t,'primitive','producer',
            a.call('worklet/primitive',a.seq(*rules),a.datum((0,0,False,False))),priority)
        c=self.tasks.context(t)
        if c is C.empty(a):
            composed=self.composed_choices.create(t,self.choices.entries)
            if composed is not None:
                self.agenda.spawn(t,'compose','producer',a.call('worklet/composed-choice',composed,a.atom(0)),priority)
                self.log(dict(status='construction_composition_demand',demand=a.pack_evidence(composed.args[1]),plans=len(composed.args[3].args),paid=self.m.paid))
            space=cold_space or self.goal_choices.create(t)
            if space is not None:
                self.agenda.spawn(t,'goal','producer',a.call('worklet/goal-choice',space,a.atom(0)),priority)
                self.log(dict(status='goal_construction_demand',demand=a.pack_evidence(space.args[1]),recipes=len(space.args[2].args),paid=self.m.paid))
            self.agenda.spawn(t,'learned','producer',
                a.call('worklet/library',a.atom(None),a.atom(0)),priority)
        else:
            # Existing F3 learned capabilities have unscoped proof contracts.
            # They cannot execute on conditional premises without a separately
            # audited scoped acquisition/interpreter.
            if c not in self.contexts:
                if len(self.contexts)>=self.config['frontier_states']:raise Stop('context space cap')
                self.contexts[c]=CS.Space(a,self.m,c,self.config['frontier_states'])
            self.agenda.spawn(t,'context','producer',a.call('worklet/context',a.atom(0)),priority)

    def initialize(self):
        self.growth=G.Growth(self.a,self.m,self.root,self.config['syntax_cost'],self.config['syntax_terms'])
        kind,leaf=self.tasks.request(None,self.task)
        if kind!='open' or self.tasks.goal(leaf) is not self.root:raise Invalid('root task route')
        self.root_task=leaf
        self.open_group(leaf,1,0);self.status='searching'

    def _orphan(self,t):
        # Only undemanded OPEN work is abandoned; no negative proof or
        # bounded-failure memo is installed for cancelled branches.
        if t is None or t is self.root_task or not self.tasks.is_active(t) or self.tasks.demanded(t):return
        if t in self.agenda.groups:self.close_group(t,None)
        elif t not in self.tasks.waiting:raise Invalid('orphan has no worklet or suspended wrapper')
        child=self.tasks.cancel(t)
        if child is not None:self._orphan(child)

    def close_group(self,t,winner):
        g=self.agenda.groups[t];children=[]
        for key in tuple(g.jobs):
            j=self.agenda.jobs[key]
            self.fragments.discard(key)
            if j is not winner and j.state.op=='worklet/context-class-match':
                offer,=O.need(j.state,'worklet/context-class-match',1)
                record=self.tasks.memo.get(t)
                row=self.class_matches.retire(t,offer,record,self.tasks.memo)
                self.log(dict(status='class_match_covered_by_other_route' if record is not None else 'class_match_cancelled_unmeasured',
                              evidence=self.a.pack_evidence(row),paid=self.m.paid))
            if j is not winner:self.choices.retire(j);self.goal_choices.retire(j);self.composed_choices.retire(j)
            child=self.agenda.remove(j,cancel=j is not winner,wake=False)
            if child is not None:
                if self.tasks.detach(key) is not child:raise Invalid('cancelled dependency mismatch')
                children.append(child)
        self.agenda.drop_group(t)
        for child in children:self._orphan(child)

    def _wake_completed(self):
        for t in self.tasks.drain_completed():
            for key in self.tasks.dependents(t):
                if self.tasks.detach(key) is not t:raise Invalid('settled dependency mismatch')
                self.agenda.wake(key,t,checked=t in self.tasks.memo)

    def finish_job(self,j,reason=None):
        if reason is not None:
            self.log(dict(status='worklet_bounded_failure',worklet=j.key.args[0].atom,
                          reason=reason,goal=self.a.pack_evidence(self.tasks.goal(j.task)),paid=self.m.paid))
        t=j.task
        self.fragments.discard(j.key)
        self.choices.retire(j);self.goal_choices.retire(j);self.composed_choices.retire(j)
        if self.agenda.remove(j) is not None:raise Invalid('finishing suspended worklet')
        group=self.agenda.groups[t]
        if group.jobs:return
        self.fail_scope[t]=(group.depth,group.revision)
        self.agenda.drop_group(t);self.tasks.abandon_proof(t,'all available bounded alternatives exhausted')
        self.failed_count+=1
        self.log(dict(status='obligation_unresolved',goal=self.a.pack_evidence(self.tasks.goal(t)),
                      reason='all worklets exhausted',paid=self.m.paid))
        self._wake_completed()
        if t is self.root_task:
            if self.tasks.active:raise Invalid('unsettled active graph after root exhaustion')
            self.status='unresolved'

    def settle(self,j,p,learned=False):
        a=self.a;m=self.m;t=j.task;g=self.tasks.goal(t)
        original=C.claim_task(a,t);rule,payload,children=C.proof_parts(a,original,p)
        if p.op=='proof/step':self.equivalence.observe(p)
        record=self.tasks.complete_proof(t,p)
        consumed=self.choices.consume(j,record,self.tasks.memo)
        if consumed is not None:self.log(dict(status='construction_choice_used',evidence=a.pack_evidence(consumed),paid=m.paid))
        used=self.goal_choices.consume(j,record,self.tasks.memo)
        if used is not None:self.log(dict(status='goal_construction_used',evidence=a.pack_evidence(used),paid=m.paid))
        if used is not None and j.lane=='goal-revision':self.log(dict(status='goal_revision_used',evidence=a.pack_evidence(used),paid=m.paid))
        composed=self.composed_choices.consume(j,record,self.tasks.memo)
        if composed is not None:self.log(dict(status='construction_composition_used',evidence=a.pack_evidence(composed),paid=m.paid))
        if p.op!='proof/step' and t.op=='task/prove' and g.op=='term/eq' and self.class_matches.observe(record,self.tasks.memo):
            self.log(dict(status='scoped_equality_link_checked',result=a.pack_evidence(record),paid=m.paid))
        if learned:
            self.frontier.append(g,rule.atom,payload.args,tuple(O.need(x,'proof/step',4)[0] for x in children.args))
        elif t.op=='task/return':
            needs=C.checked_premises(a,m,original,rule.atom,payload.args)
            self.frontier.append_scoped(original,rule.atom,payload.args,needs)
        self.close_group(t,j);self.solved+=1;m.pay('agenda_settle')
        self.log(dict(status='obligation_solved',goal=a.pack_evidence(g),paid=m.paid))
        self._wake_completed()
        if t is self.root_task:
            bound=self.tasks.result(self.task)
            if bound is None or O.need(bound,'task/result',3)[0] is not self.task or self.tasks.active:
                raise Invalid('root not fully settled')
            self.certificate=p;self.status='certificate_candidate'
            if not self.config.get('proof_transfer',False):self.acquire_root_choices()
            return
        # Never admit a conditional derivation into F3's unscoped library
        # or grammar/equality acquisition. Scope-aware acquisition is pending.
        if p.op!='proof/step':return
        for entry in self.learn.observe(p):
            self.log(dict(status='acquired_capability',entry=a.pack_evidence(entry),paid=m.paid))
        entry=self.growth.observe(p)
        if entry is not None:self.log(dict(status='acquired_grammar_definition',entry=a.pack_evidence(entry),paid=m.paid))
        entry=self.recursive.observe(self.tasks.memo[t],self.tasks.memo,self.learn) if self.learn.cap else None
        if entry is not None:self.log(dict(status='acquired_recursive_definition',entry=a.pack_evidence(entry),paid=m.paid))

    def acquire_root_choices(self):
        a,m=self.a,self.m
        if self.status!='certificate_candidate' or self.certificate is None:raise Invalid('acquisition without root certificate')
        start=m.paid
        for entry in self.choices.observe_tree(self.certificate,self.tasks.memo,self.goal_choices.used.values(),self.composed_choices.used.values()):
            self.log(dict(status='construction_choice_acquired',entry=a.pack_evidence(entry),paid=m.paid))
        for entry,bundle,reason,cost in self.choices.bundle_attempts:
            if bundle is None:self.log(dict(status='proof_fragment_refused',entry=a.pack_evidence(entry),reason=reason,compilation_paid=cost,paid=m.paid))
            else:self.log(dict(status='proof_fragment_acquired',bundle=a.pack_evidence(bundle),compilation_paid=cost,acquisition_paid=m.paid-start,paid=m.paid))

        if self.config.get('graph_interfaces',False):
            for e in self.choices.entries:
                if e.op not in ('definition/choice-origin-single','definition/choice-origin-graph') or e.args[2] is not self.certificate:continue
                start=m.paid
                try:g=GI.compile_origin(a,m,e)
                except Invalid as exc:
                    self.log(dict(status='graph_interface_refused',entry=a.pack_evidence(e),reason=str(exc),paid=m.paid));continue
                self.log(dict(status='graph_interface_acquired',graph=a.pack_evidence(g),compilation_paid=m.paid-start,paid=m.paid))

        if self.config.get('cut_interfaces',False):
            for e in self.choices.entries:
                if e.op not in ('definition/choice-origin-single','definition/choice-origin-graph','definition/choice-origin-cut') or e.args[2] is not self.certificate:continue
                start=m.paid
                try:b=CI.compile_origin(a,m,e)
                except Invalid as exc:
                    self.log(dict(status='cut_interface_refused',entry=a.pack_evidence(e),reason=str(exc),paid=m.paid));continue
                self.log(dict(status='cut_interface_acquired',bundle=a.pack_evidence(b),compilation_paid=m.paid-start,paid=m.paid))

    def try_rule(self,j,rule,payload,choice=None,goal=None,composition=None):
        a=self.a;m=self.m;g=self.tasks.goal(j.task)
        m.pay('proof_candidate');self.attempts+=1
        event=dict(attempt=self.attempts,expansion=self.expansions,goal=a.pack_evidence(g),rule=rule,payload=a.pack_evidence(a.seq(*payload)))
        if self.tasks.context(j.task) is not C.empty(a):event['task']=a.pack_evidence(j.task)
        try:needs=C.checked_premises(a,m,j.task,rule,payload)
        except Invalid as e:
            self.rejected+=1;event.update(status='rejected',reason=str(e),paid=m.paid);self.log(event);return False
        if self.tasks.context(j.task) is C.empty(a) and rule in Q.HEADS:
            self.frontier.append(g,rule,payload,tuple(self.tasks.goal(t) for t in needs))
        else:self.frontier.append_scoped(j.task,rule,payload,needs)
        edge=a.call('agenda/edge',a.symbol(rule),a.seq(*payload),a.seq(*needs))
        child=self.agenda.spawn(j.task,'choice' if choice is not None else 'goal' if j.lane=='cold-search' and goal is not None else j.lane,'edge',a.call('worklet/edge',edge,a.atom(0)),j.priority)
        if choice is not None:
            o=self.choices.offer(j.task,choice,a.seq(*payload),child)
            self.log(dict(status='construction_choice_proposed',offer=a.pack_evidence(o),paid=m.paid))
        if goal is not None:
            o=self.goal_choices.offer(child,*goal)
            self.log(dict(status='goal_construction_proposed',offer=a.pack_evidence(o),paid=m.paid))
            if child.lane=='goal-revision':self.log(dict(status='goal_revision_proposed',offer=a.pack_evidence(o),paid=m.paid))
        if composition is not None:
            o=self.composed_choices.offer(child,*composition,self.tasks.memo)
            self.log(dict(status='construction_composition_proposed',offer=a.pack_evidence(o),paid=m.paid))
        event.update(status='admitted',paid=m.paid);self.log(event);return True

    def composition_producer(self,j):
        a,m=self.a,self.m
        if self.agenda.backpressure(j):return
        space,index=O.need(j.state,'worklet/composed-choice',2)
        rows=space.args[3].args
        if index.atom>=len(rows) or len(self.composed_choices.offers)>=CO.MAX_OFFERS:
            self.finish_job(j);return
        plan=self.composed_choices.plan_at(space,index.atom);q=plan.args[1]
        if self.composed_choices.revision and self.composed_choices.already_offered(j.task,plan):
            j.state=a.call('worklet/composed-choice',space,a.atom(index.atom+1));return
        kind,record=self.need_task(j,q,record=True)
        if kind in ('open','pending'):return
        j.state=a.call('worklet/composed-choice',space,a.atom(index.atom+1))
        if kind!='solved':
            self.log(dict(status='construction_composition_bounded',task=a.pack_evidence(q),reason=kind,paid=m.paid));return
        value=CO.checked_service(a,m,record,q,self.tasks.memo)
        if space.op=='compose/revision-space':self.log(dict(status='construction_revision_service_checked',task=a.pack_evidence(q),paid=m.paid))
        self.log(dict(status='construction_composition_service_checked',task=a.pack_evidence(q),calls=len(plan.args[3].args),paid=m.paid))
        self.try_rule(j,'exists-intro',(value,),composition=(space,plan,index.atom,record))

    def goal_producer(self,j):
        a,m=self.a,self.m
        if self.agenda.backpressure(j):return
        space,index=O.need(j.state,'worklet/goal-choice',2)
        rows=space.args[2].args
        if index.atom>=len(rows) or len(self.goal_choices.offers)>=GD.MAX_OFFERS:
            self.finish_job(j);return
        recipe=rows[index.atom];value=recipe.args[1]
        j.state=a.call('worklet/goal-choice',space,a.atom(index.atom+1))
        self.try_rule(j,'exists-intro',(value,),goal=(space,recipe))

    def cold_search_step(self,j):
        a,m=self.a,self.m
        if j.state.op=='worklet/cold-composed':
            before=m.paid
            kind,state,observation,quote,wire=CC.advance(a,m,j.state)
            if kind=='exhausted':
                self.finish_job(j,'cold composition bound');return
            # A measured quote buys only this producer a bounded priority
            # offset. Other ready worklets remain runnable; no proof is pruned.
            grant=min(quote,j.priority)
            j.priority-=grant
            self.log(dict(status='cold_composition_step',observation=wire,
                          step=state.args[2].atom,quote=quote,grant=grant,step_paid=m.paid-before,paid=m.paid))
            j.state=state
            if kind=='winner':
                search=CC.winner(state);space=search.args[0]
                if space.args[1].op=='goal/widen-demand':self.goal_choices.admit_widened(space)
                j.state=a.call('worklet/cold-deliver',search,a.atom(0),state)
                self.log(dict(status='cold_candidate_replayed',winner=a.pack_evidence(search.args[4]),paid=m.paid))
            return
        if j.state.op=='worklet/cold-search':
            before=m.paid
            kind,state,observation=CR.advance(a,m,j.state)
            if kind=='exhausted':
                self.finish_job(j,'cold rehearsal bound');return
            self.log(dict(status='cold_rehearsal_'+observation.op.split('/')[1],observation=a.pack_evidence(observation),
                          step=state.args[5].atom,step_paid=m.paid-before,paid=m.paid))
            j.state=state
            if kind=='winner':
                j.state=a.call('worklet/cold-deliver',state,a.atom(0))
                self.log(dict(status='cold_candidate_replayed',winner=a.pack_evidence(state.args[4]),paid=m.paid))
            return
        fields=O.need(j.state,'worklet/cold-deliver')
        if len(fields) not in (2,3):raise Invalid('cold delivery shape')
        search,index=fields[:2]
        recipe,needs,proofs,_=CR.winner_parts(a,search)
        k=index.atom
        if k==len(needs.args):
            # Actual ordinary goal offer, with checked TaskRuntime dependencies;
            # original GD.use_parts verifies the consumed recipe and root proof.
            if len(self.goal_choices.offers)<GD.MAX_OFFERS:
                self.try_rule(j,'exists-intro',(recipe.args[1],),goal=(search.args[0],recipe))
                self.log(dict(status='cold_candidate_handed_off',recipe=a.pack_evidence(recipe),paid=m.paid))
            self.finish_job(j);return
        t=needs.args[k]
        if t in self.tasks.unresolved:
            # A newly replayed proof is positive evidence allowing reopening.
            self.tasks.reopen(t);self.fail_scope.pop(t,None)
        kind,value=self._need_task(j,t)
        if kind in ('open','pending'):
            group=self.agenda.groups[t]
            if 'cold-return' not in group.producers:
                self.agenda.spawn(t,'cold-return','producer',a.call('worklet/cold-return',j.key,search,a.atom(k)),j.priority)
            return
        if kind!='solved':
            self.finish_job(j,'cold delivery '+kind);return
        self.log(dict(status='cold_premise_consumed',result=a.pack_evidence(self.tasks.memo[t]),paid=m.paid))
        j.state=a.call('worklet/cold-deliver',search,a.atom(k+1),*fields[2:])

    def cold_return_step(self,j):
        a,m=self.a,self.m
        owner,search,k=O.need(j.state,'worklet/cold-return',3)
        caller=self.agenda.jobs.get(owner)
        if caller is None or (caller.state.op!='worklet/cold-deliver' or caller.state.args[:2]!=(search,k)) or self.tasks.links.get(owner)!=(caller.task,j.task):
            raise Invalid('cold return without consuming task')
        _,needs,proofs,_=CR.winner_parts(a,search)
        if needs.args[k.atom] is not j.task:raise Invalid('foreign cold return request')
        proof=proofs.args[k.atom]
        C.replay(a,m,j.task,proof)
        self.settle(j,proof)

    def occurrence_step(self,j):
        a,m=self.a,self.m
        (status,out,obs),cost=HR.measured(a,m,OI.advance,j.state)
        self.log(dict(status='occurrence_step',outcome=status,observation=a.pack_evidence(obs),step_paid=cost,paid=m.paid))
        if self.config.get('proof_progress_purchases',False) and j.task is self.root_task and obs.op=='hyper/premise-return':
            self.purchase_local=1
        if status in ('active','refused'):j.state=out;return
        if status=='exhausted':self.finish_job(j);return
        if status!='checked':raise Invalid('foreign occurrence outcome')
        self.settle(j,out.args[2],learned=True)
        result=self.tasks.memo[j.task]
        if result.args[2] is not out.args[2]:raise Invalid('occurrence consumer binding')
        self.choices.occurrence_use=a.call('occurrence/use',self.choices.inherited,out)
        self.log(dict(status='occurrence_used',receipt=a.pack_evidence(out),result=a.pack_evidence(result),paid=m.paid))

    def cut_transfer_step(self,j):
        a,m=self.a,self.m
        (status,out,obs),cost=HR.measured(a,m,CI.advance,j.state)
        self.log(dict(status='cut_transfer_step',outcome=status,observation=a.pack_evidence(obs),step_paid=cost,paid=m.paid))
        if status in ('active','refused'):j.state=out;return
        if status=='exhausted':self.finish_job(j);return
        if status!='checked':raise Invalid('foreign cut outcome')
        self.settle(j,out.args[2],learned=True)
        result=self.tasks.memo[j.task]
        if result.args[2] is not out.args[2]:raise Invalid('cut consumer binding')
        self.choices.cut_use=a.call('cut/use',self.choices.inherited,out)
        self.log(dict(status='cut_transfer_used',receipt=a.pack_evidence(out),result=a.pack_evidence(result),paid=m.paid))

    def graph_transfer_step(self,j):
        a,m=self.a,self.m
        (status,out,obs),cost=HR.measured(a,m,GI.advance,j.state)
        self.log(dict(status='graph_transfer_step',outcome=status,observation=a.pack_evidence(obs),step_paid=cost,paid=m.paid))
        if status in ('active','refused'):j.state=out;return
        if status=='exhausted':self.finish_job(j);return
        if status!='checked':raise Invalid('foreign graph outcome')
        self.settle(j,out.args[2],learned=True)
        result=self.tasks.memo[j.task]
        if result.args[2] is not out.args[2]:raise Invalid('graph consumer binding')
        self.choices.graph_use=a.call('graph/use',self.choices.inherited,out)
        self.log(dict(status='graph_transfer_used',receipt=a.pack_evidence(out),result=a.pack_evidence(result),paid=m.paid))

    def proof_transfer_producer(self,j):
        a,m=self.a,self.m
        if self.config.get('hypothesis_program',False):
            self.hypothesis_program_step(j);return
        plans,i=O.need(j.state,'worklet/proof-transfer',2)
        if i.atom>=len(plans.args):self.finish_job(j);return
        plan=plans.args[i.atom];before=m.paid
        try:receipt=(IF if self.config.get('induced_interfaces',False) else DF if self.config.get('durable_fragments',False) else PT).execute(a,m,j.task,self.choices.inherited,plan)
        except Invalid as exc:
            j.state=a.call('worklet/proof-transfer',plans,a.atom(i.atom+1))
            self.log(dict(status='proof_transfer_refused',plan=a.pack_evidence(plan),reason=str(exc),execution_paid=m.paid-before,paid=m.paid));return
        self.consume_transfer(j,receipt,m.paid-before)

    def hypothesis_program_step(self,j):
        a,m=self.a,self.m
        plans,policy,failed,active,spent=O.need(j.state,'worklet/hypothesis-program',5)
        if active is a.atom(None):
            plan=HR.pick(a,m,plans,policy,failed)
            if plan is None:self.finish_job(j);return
            (status,out,observation),cost=HR.measured(a,m,HR.begin,j.task,self.choices.inherited,plan)
            self.log(dict(status='hypothesis_candidate_started',plan=a.pack_evidence(plan),observation=a.pack_evidence(observation),step_paid=cost,paid=m.paid))
        else:
            plan=active.args[0]
            (status,out,observation),cost=HR.measured(a,m,HR.advance,active)
            self.log(dict(status='hypothesis_program_step',observation=a.pack_evidence(observation),step=active.args[7].atom+1,step_paid=cost,paid=m.paid))
        total=spent.atom+cost
        if status=='active':
            j.state=HR.state(a,plans,policy,failed,out,total);return
        if status=='refused':
            bad=a.call('hypothesis/refusal-record',out,a.atom(total))
            j.state=HR.state(a,plans,policy,a.seq(*failed.args,bad),None,0)
            self.log(dict(status='hypothesis_checked_refusal',refusal=a.pack_evidence(bad),paid=m.paid))
            self.log(dict(status='proof_transfer_refused',plan=a.pack_evidence(plan),reason=out.args[3].atom,execution_paid=total,paid=m.paid));return
        if status!='checked':raise Invalid('foreign hypothesis program outcome')
        self.consume_transfer(j,out,total)

    def consume_transfer(self,j,receipt,execution_paid):
        a,m=self.a,self.m
        self.log(dict(status='proof_transfer_replayed',receipt=a.pack_evidence(receipt),execution_paid=execution_paid,paid=m.paid))
        self.settle(j,receipt.args[2],learned=True)
        record=self.tasks.memo[j.task]
        if record.args[2] is not receipt.args[2]:raise Invalid('transfer result binding')
        if self.config.get('induced_interfaces',False):
            self.choices.induced_use=a.call('induction/use',self.choices.inherited,receipt)
        self.log(dict(status='proof_transfer_used',receipt=a.pack_evidence(receipt),result=a.pack_evidence(record),paid=m.paid))

    def primitive(self,j):
        a=self.a;m=self.m;g=self.tasks.goal(j.task)
        if self.agenda.backpressure(j):return
        rules,data=O.need(j.state,'worklet/primitive',2)
        cursor,wcursor,specific,fallback=a.value(data)
        if cursor<len(rules.args):
            admitted=self.try_rule(j,rules.args[cursor].atom,())
            cursor+=1;specific=specific or admitted
        elif g.op=='term/exists':
            # Rehearsed input-to-output constructions offer ordinary proof
            # edges before the syntax cursor; the primitive route remains.
            if wcursor==0:
                for entry,payload in self.choices.candidates(j.task):
                    self.try_rule(j,entry.args[0].atom,payload.args,choice=entry)
            # F3 progressive compositional syntax, unchanged witness source.
            if self.acquisition is not None:self.acquisition.grammar(j,wcursor)
            w=self.growth.get(wcursor)
            # Debt release/deferral events also survive grammar exhaustion.
            for event in self.growth.events:self.log(event)
            self.growth.events.clear()
            if w is None:self.finish_job(j);return
            wcursor+=1
            self.try_rule(j,'exists-intro',(w,))
        elif not specific and not fallback:
            # Preserve F3's single canonical local redex route. This is
            # not exhaustive exploration of all possible redex orders.
            fallback=True
            for rule,payload in Q.propose(a,m,g,()):
                if rule=='elementary-replace' and self.try_rule(j,rule,payload):break
        else:self.finish_job(j);return
        j.state=a.call('worklet/primitive',rules,a.datum((cursor,wcursor,specific,fallback)))

    def context_producer(self,j):
        a=self.a
        if j.state.op=='worklet/context-class-match':
            offer,=O.need(j.state,'worklet/context-class-match',1)
            start=self.m.paid
            p=self.class_matches.admitted(j.task,offer,self.tasks.memo)
            # Each intermediate rewrite uses the existing checked transport
            # rule, not a new trusted class-equality inference.
            plan=offer.args[0]
            for row in plan.args[2].args:
                before,r,path,direction,after=row.args
                self.frontier.append_scoped(before,C.TRANSPORT_RULE,(r.args[0].args[0],path,direction),(r.args[0],after))
            self.settle(j,p)
            result=self.tasks.memo[j.task]
            self.class_matches.consume(j.task,offer,result,self.m.paid-start,self.tasks.memo,p)
            self.log(dict(status='class_match_used',offer=a.pack_evidence(offer),result=a.pack_evidence(result),paid=self.m.paid))
            return
        if self.agenda.backpressure(j):return
        space=self.contexts[self.tasks.context(j.task)];g=self.tasks.goal(j.task)
        i,=O.need(j.state,'worklet/context',1);edges=space.index.get(g,())
        if i.atom<len(edges):
            goal,rule,payload,needs=O.need(edges[i.atom],'context/edge',4)
            self.try_rule(j,rule.atom,payload.args)
            j.state=a.call('worklet/context',a.atom(i.atom+1))
            return
        if not space.advance():
            space.transport_to(g)
            if i.atom>=len(space.index.get(g,())):
                # The existing direct context route gets its normal first
                # opportunity; class matching only uses checked receipts.
                offer=self.class_matches.offer(j.task,self.tasks.memo)
                if offer is None:self.finish_job(j)
                else:
                    j.state=a.call('worklet/context-class-match',offer)
                    self.log(dict(status='class_match_offered',offer=a.pack_evidence(offer),paid=self.m.paid))

    def library_producer(self,j):
        a=self.a;g=self.tasks.goal(j.task)
        if self.agenda.backpressure(j):return
        plans,i=O.need(j.state,'worklet/library',2);i=i.atom
        if plans is a.atom(None):plans=a.seq(*self.learn.candidates(g))
        if i>=len(plans.args) and self.acquisition is not None:
            r=self.acquisition.program(j,plans.args)
            if r is False:
                j.state=a.call('worklet/library',plans,a.atom(i));return
            if r is not None:plans=a.seq(*plans.args,r)
        if i>=len(plans.args):self.finish_job(j);return
        r=plans.args[i]
        self.agenda.spawn(j.task,'learned','program',
                          a.call('worklet/program',r,a.atom(None),a.atom(None)),j.priority)
        j.state=a.call('worklet/library',plans,a.atom(i+1))

    def need(self,j,goal):
        return self.need_task(j,self.tasks.proof_task(goal,self.tasks.context(j.task)))

    def explicit_request(self,t):
        # The B request already contains an executable service/build definition.
        # Dispatch through the same TaskRuntime validation and checked return.
        return t is not None and ((self.config.get('direct_typed_requests',False) and t.op in ('task/service','task/build')) or (self.config.get('unified_completion',False) and t.op==CT.KIND) or (self.config.get('completion_feedback',False) and t.op in CF.KINDS) or (self.config.get('population_feedback',False) and t.op==PF.KIND))

    def handoff_demand(self,j,t):
        if not self.config.get('structural_handoffs',False) or t is None or self.explicit_request(t):return None
        # A proof anchor is a scope carrier, not an additional proof demand.
        anchor=self.tasks.proof_task(self.tasks.goal(j.task),self.tasks.context(j.task))
        return SH.demand(self.a,j,t,anchor)

    def read_demand(self,j,source,position):
        if not self.config.get('structural_handoffs',False):return None
        anchor=self.tasks.proof_task(self.tasks.goal(j.task),self.tasks.context(j.task))
        return SH.observation_demand(self.a,anchor,'separate',(source,self.a.atom(position)))

    def projection_step(self,j,q,expected):
        invoke,name=SH.route(self.a,q,self.tasks)
        kind,r=self._need_task(j,invoke,record=True)
        if kind!='solved':return kind,None,None
        if name is None:value,d=SH.checked(self.a,q,r,self.tasks.memo,expected)
        else:
            value,d=SH.checked_reuse(self.a,q,invoke,r,name,self.tasks.memo,expected)
            self.log(dict(status='structural_strategy_name_reused',consumer=j.kind,
                name=self.a.pack_evidence(name),invocation=self.a.pack_evidence(invoke),
                projection=self.a.pack_evidence(q),paid=self.m.paid))
        return kind,value,d

    def structural_read(self,j,source,position):
        # Same generated definition as a task handoff, but the selected
        # object becomes actual engine control data rather than a request.
        expected=source.children[position]
        q=self.read_demand(j,source,position)
        if q is None:return 'solved',expected
        kind,value,d=self.projection_step(j,q,expected)
        if kind in ('open','pending'):return kind,None
        if kind=='solved':
            self.log(dict(status='structural_strategy_value_used',consumer=j.kind,
                source_kind=source.op or source.kind,value_kind=value.op or value.kind,
                projection=self.a.pack_evidence(q),definition=self.a.pack_evidence(d),
                value=self.a.pack_evidence(value),paid=self.m.paid))
            return kind,value
        self.log(dict(status='structural_strategy_value_bounded',consumer=j.kind,reason=kind,paid=self.m.paid))
        return 'solved',expected

    def need_task(self,j,t,record=False):
        if self.config.get('structural_handoffs',False) and t not in self.tasks.memo:
            if self.explicit_request(t):
                self.m.pay('direct_typed_dispatch')
                if not self.tasks.is_active(t) and t not in self.tasks.unresolved:
                    self.log(dict(status='direct_typed_request_dispatched',consumer=j.kind,task=self.a.pack_evidence(t),paid=self.m.paid))
                return self._need_task(j,t,record)
            q=self.handoff_demand(j,t)
            if q is not None and q is not t:
                kind,value,d=self.projection_step(j,q,t)
                if kind in ('open','pending'):return kind,None
                if kind=='solved':
                    t=value
                    self.log(dict(status='structural_handoff_used',consumer=j.kind,
                        source_kind=q.args[2].args[0].op or q.args[2].args[0].kind,dependency=t.op,
                        definition=self.a.pack_evidence(d),projection=self.a.pack_evidence(q),
                        task=self.a.pack_evidence(t),paid=self.m.paid))
                else:
                    self.log(dict(status='structural_handoff_bounded',consumer=j.kind,reason=kind,paid=self.m.paid))
        return self._need_task(j,t,record)

    def _need_task(self,j,t,record=False):
        a=self.a;m=self.m;goal=self.tasks.goal(t)
        depth=self.agenda.groups[j.task].depth+1
        if depth>self.config['proof_steps'] and t not in self.tasks.memo:
            self.depth_limits+=1;self.log(dict(status='dependency_cutoff',goal=a.pack_evidence(goal),paid=m.paid))
            return 'cutoff',None
        if t in self.tasks.unresolved and t in self.fail_scope:
            previous,revision=self.fail_scope[t]
            if depth<previous or self.revision()>revision:
                self.tasks.reopen(t);del self.fail_scope[t]
        kind,value=self.tasks.request(j.task,t,owner=j.key)
        if kind=='solved':
            self.memo_hits+=1
            if record:return kind,value
            return kind,(self.tasks.support_value(t) if t.op=='task/support' else self.tasks.policy_value(t) if t.op=='task/policy' else self.tasks.portfolio_value(t) if t.op=='task/portfolio' else self.tasks.value_proof(t))
        if kind in ('open','pending'):
            if kind=='open':self.open_group(value,depth,j.priority)
            else:
                self.pending_hits+=1
                leaf=self.tasks.leaf(t) if record else t
                if leaf in self.agenda.groups and depth<self.agenda.groups[leaf].depth:
                    self.agenda.groups[leaf].depth=depth
            self.agenda.suspend(j,t)
            return kind,None
        if kind=='cycle':self.depth_limits+=1
        else:self.duplicates+=1
        return kind,None

    def completion_for_edge(self,j,edge,k,meter):
        needs=edge.args[2].args
        if not self.config.get('completion_proof_routes',False) or j.task.op!='task/prove' or not 1<=k<len(needs)<=DB.MAX_STEPS:return None
        return CT.proof_interface(self.a,meter,j.task,edge,k,self.tasks.memo)

    def edge_step(self,j):
        a=self.a;edge,k=O.need(j.state,'worklet/edge',2);k=k.atom
        rule,payload,needs=O.need(edge,'agenda/edge',3)
        if self.config.get('structural_handoffs',False) and k==0 and rule.atom=='exists-intro' and payload.args[0] in self.growth.origins:
            kind,witness=self.structural_read(j,self.growth.origins[payload.args[0]],3)
            if kind!='solved':return
            payload=a.seq(witness)
            checked=a.seq(*C.checked_premises(a,self.m,j.task,rule.atom,payload.args))
            if checked is not needs:raise Invalid('foreign named witness handoff')
            needs=checked
        if k==len(needs.args):
            children=tuple(self.tasks.value_proof(x) for x in needs.args)
            if any(p is None for p in children):raise Invalid('unbound proof dependency')
            p=C.proof(a,j.task,rule.atom,payload.args,children)
            self.settle(j,p);return
        # The same typed service interface can own the outstanding proof
        # obligations of any partially checked inference. No new proof rule:
        # adoption only advances over exact independently checked receipts.
        q=self.completion_for_edge(j,edge,k,self.m)
        if q is not None and q not in self.tasks.unresolved:
            kind,r=self.need_task(j,q,record=True)
            if kind in ('open','pending'):return
            if kind=='solved':
                progress=CT.checked(a,self.m,q,r,self.tasks.memo)
                if progress.args[2] is a.symbol('complete'):
                    rows=progress.args[1].args
                    if tuple(x.args[0] for x in rows)!=needs.args or any(self.tasks.memo.get(n) is not rr for n,rr in zip(needs.args,rows)):raise Invalid('completion proof continuation differs')
                    self.fragments.discard(j.key);j.state=a.call('worklet/edge',edge,a.atom(len(needs.args)))
                    self.log(dict(status='completion_proof_route_used',task=a.pack_evidence(j.task),progress=a.pack_evidence(r),paid=self.m.paid))
                    return
                # Historical bounded observation is not a negative result.
                # Resume the old consumer normally; a reopened dependency
                # can still settle and be reused by other worklets.
        # A named structural composition is a bounded optional dispatch,
        # not a new proof rule or a way to skip unresolved dependencies.
        if len(needs.args)-k>=2:
            before=self.m.paid
            t=self.fragments.propose(self,j,edge,k)
            if t is not None:
                try:
                    kind,r=self.tasks.request(j.task,t,owner=j.key)
                except Invalid as exc:
                    self.log(dict(status='task_fragment_guard_rejected',reason=str(exc),paid=self.m.paid))
                else:
                    if kind!='solved' or O.need(r,'task/result',3)[0] is not t:
                        raise Invalid('inline fragment did not settle')
                    p=r.args[2]
                    # Rebind grant to the actual continuation before commit.
                    if r.args[1] is not F.binding(a,t,p,self.tasks.memo) or j.state.args!=(edge,a.atom(k)):
                        raise Invalid('foreign fragment continuation grant')
                    end=F.parts(a,t)[7]
                    self.fragments.discard(j.key)
                    j.state=a.call('worklet/edge',edge,a.atom(end))
                    self.memo_hits+=end-k
                    observation=self.fragments.record(t,p,self.m.paid-before)
                    self.log(dict(status='task_fragment_applied',task=a.pack_evidence(t),evidence=a.pack_evidence(observation),
                                  positions=end-k,unique=len(t.args[5].args),paid=self.m.paid,
                                  direct_observed=observation.args[3].atom,grant_paid=observation.args[2].atom))
                    return
        before=self.m.paid;self.m.pay('agenda_need')
        kind,value=self.need_task(j,needs.args[k])
        if kind=='solved':
            j.state=a.call('worklet/edge',edge,a.atom(k+1))
            if 2<=len(needs.args)<=F.WINDOW:
                actual=self.tasks.memo[needs.args[k]]
                if actual.args[2] is not value:raise Invalid('source dependency read mismatch')
                definition=self.fragments.observe(j,edge,k,actual,self.m.paid-before)
                if definition is not None:self.log(dict(status='task_fragment_acquired',definition=a.pack_evidence(definition),paid=self.m.paid))
        elif kind not in ('open','pending'):
            blocked=self.goal_choices.fail(j,k,self.tasks.unresolved)
            if blocked is not None:self.log(dict(status='goal_construction_blocked',evidence=a.pack_evidence(blocked),paid=self.m.paid))
            feedback=self.propose_feedback(j,edge,k,kind)
            revision=self.composed_choices.revise(j,k,self.tasks.memo,self.tasks.unresolved) if not feedback and kind=='unresolved' and 'compose-revision' not in self.agenda.groups[j.task].producers else None
            if revision is not None:
                self.agenda.spawn(j.task,'compose-revision','producer',a.call('worklet/composed-choice',revision,a.atom(0)),j.priority)
                self.log(dict(status='construction_revision_generated',evidence=a.pack_evidence(revision.args[4]),plans=len(revision.args[3].args),paid=self.m.paid))
            self.propose_cut(j,needs.args,k,kind)
            self.propose_repair(j,edge,k,kind)
            self.propose_information(j,edge,k,kind)
            self.finish_job(j,'bounded dependency '+kind)

    def propose_feedback(self,j,edge,k,reason):
        # A concrete bounded debt and checked prefix are the admission
        # event. No broad adapter on every partially checked edge.
        a=self.a;t=j.task
        if not self.config.get('completion_feedback',False) or reason!='unresolved' or t.op!='task/prove' or not 1<=k<len(edge.args[2].args)<=DB.MAX_STEPS:return
        population=self.config.get('population_feedback',False)
        prior=[o for o in self.feedback_origins if o.args[0] is t]
        if population:
            if len(self.feedback_origins)>=PF.MAX_ORIGINS or len(prior)>=PF.MAX_ANCHOR or any(o.args[1] is edge and o.args[2].atom==k for o in prior):return
            # Reserve opportunities for genuinely acquired constructors.
            # Class is actual offer ownership, not a formula/operation tag.
            offers=tuple(self.composed_choices.offers.values())+tuple(self.goal_choices.offers.values())+tuple(self.choices.offers.values())
            acquired=j.key in self.composed_choices.offers or j.key in self.goal_choices.offers or j.key in self.choices.offers
            if not acquired and sum(not any(x.args[0] is t and (x.args[4] if x.op=='goal/offer' else x.args[-1]) is o.args[1] for x in offers) for o in prior)>=2:return
        elif len(self.feedback_origins)>=CF.MAX_ORIGINS or prior:return
        needs=edge.args[2].args
        if self.tasks.unresolved.get(needs[k]) is not a.atom('all available bounded alternatives exhausted') or any(x not in self.tasks.memo for x in needs[:k]):return
        if CF.observed(a,t,edge) not in self.frontier.edges:return
        if not population and not CF.lifts(a,self.m,t,needs[k],tuple(self.tasks.memo[x] for x in needs[:k])):return
        o=CF.origin(a,self.m,t,edge,k,self.tasks.memo);self.feedback_origins.append(o)
        if population:
            self.log(dict(status='population_origin_observed',origin=a.pack_evidence(o),prior=len(prior),paid=self.m.paid))
            if not prior:return  # no premature commitment; ordinary producers remain
            batch=a.seq(*(*prior,o)[-PF.MAX_BATCH:])
            self.agenda.spawn(t,'information','information-demand',a.call('worklet/population-collect',batch,a.seq()),j.priority)
            return True
        none=a.atom(None)
        self.agenda.spawn(t,'information','information-demand',a.call('worklet/completion-feedback',o,none,none,none,a.atom(0)),j.priority)
        self.log(dict(status='completion_feedback_generated',origin=a.pack_evidence(o),paid=self.m.paid))
        return True

    def population_collect(self,j):
        a=self.a;m=self.m;batch,rows=O.need(j.state,'worklet/population-collect',2)
        if len(rows.args)<len(batch.args):
            o=batch.args[len(rows.args)];q=o.args[3]
            kind,r=self._need_task(j,q,record=True)
            if kind in ('pending','open'):return
            if kind!='solved':self.finish_job(j,'population source '+kind);return
            p=CT.checked(a,m,q,r,self.tasks.memo)
            if p.args[2] is a.symbol('complete'):
                self.log(dict(status='population_original_checked',origin=a.pack_evidence(o),receipt=a.pack_evidence(r),paid=m.paid))
                self.settle(j,CF.close(a,m,o,r,self.tasks.memo));return
            j.state=a.call('worklet/population-collect',batch,a.seq(*rows.args,r));return
        q=PF.request(a,j.task,rows.args)
        kind,r=self._need_task(j,q,record=True)
        if kind in ('pending','open'):return
        if kind!='solved':self.finish_job(j,'population profile '+kind);return
        self.log(dict(status='population_comparison_used',batch=a.pack_evidence(batch),result=a.pack_evidence(r),paid=m.paid))
        count=0
        if self.config.get('goal_revision',False):
            space=self.goal_choices.revise(j.task,batch,r,self.tasks.memo,self.frontier if self.config.get('body_feedback',False) else None)
            if space is not None:
                self.agenda.spawn(j.task,'goal-revision','producer',a.call('worklet/goal-choice',space,a.atom(0)),j.priority)
                self.log(dict(status='goal_revision_generated',space=a.pack_evidence(space),population=a.pack_evidence(r),paid=m.paid))
        for proposal in r.args[2].args[7].args:
            o=next((x for x in batch.args if x.args[3] is proposal.args[0].args[0]),None)
            if o is None:raise Invalid('population proposal lacks origin')
            try:fresh=PF.revised(a,m,o,r,proposal,self.tasks.memo)
            except Invalid:continue
            if any(x.args[0] is o and x.args[3] is fresh for x in self.population_launches):continue
            row=a.call('population/launch',o,r,proposal,fresh);self.population_launches.append(row);count+=1
            self.agenda.spawn(j.task,'information','information-demand',a.call('worklet/population-attempt',row,a.atom(None)),j.priority)
            self.log(dict(status='population_revision_launched',launch=a.pack_evidence(row),paid=m.paid))
        # Source/call-tree revision is a competing opportunity now that
        # actual distinct partial interfaces were compared, not a reward
        # for exhausting an irrelevant proof of one early construction.
        if 'compose-revision' not in self.agenda.groups[j.task].producers:
            for o in reversed(batch.args):
                for key,offer in self.composed_choices.retired.items():
                    if offer.args[0] is not j.task or offer.args[7] is not o.args[1]:continue
                    rev=self.composed_choices.revise_key(key,o.args[2].atom,self.tasks.memo,self.tasks.unresolved)
                    if rev is not None:
                        self.agenda.spawn(j.task,'compose-revision','producer',a.call('worklet/composed-choice',rev,a.atom(0)),j.priority)
                        self.log(dict(status='population_constructor_revision',batch=a.pack_evidence(batch),result=a.pack_evidence(r),observation=a.pack_evidence(rev.args[4]),paid=m.paid))
                        self.log(dict(status='construction_revision_generated',evidence=a.pack_evidence(rev.args[4]),plans=len(rev.args[3].args),paid=m.paid))
                        break
                if 'compose-revision' in self.agenda.groups[j.task].producers:break
        self.finish_job(j,None if count else 'population no fresh interface')

    def population_attempt(self,j):
        a=self.a;m=self.m;launch,receipt=O.need(j.state,'worklet/population-attempt',2)
        o,profile,proposal,q=O.need(launch,'population/launch',4)
        if receipt is a.atom(None):
            kind,r=self._need_task(j,q,record=True)
            if kind in ('open','pending'):return
            if kind!='solved' or CT.checked(a,m,q,r,self.tasks.memo).args[2] is not a.symbol('complete'):
                self.log(dict(status='population_revision_bounded',launch=a.pack_evidence(launch),reason=kind,paid=m.paid))
                self.finish_job(j,'population revised task bounded');return
            proof=CF.close(a,m,o,r,self.tasks.memo)
            self.log(dict(status='population_revision_checked',launch=a.pack_evidence(launch),receipt=a.pack_evidence(r),proof=a.pack_evidence(proof),paid=m.paid))
            j.state=a.call('worklet/population-attempt',launch,r);return
        # Learn from an actual completed interface, instead of requiring
        # a synthesized executor before the revised construction runs.
        d=CF.demand(a,j.task,q);kind,r=self._need_task(j,d,record=True)
        if kind in ('open','pending'):return
        if kind=='solved':
            name,checked=CF.acquired(a,d,r,self.tasks.memo)
            if checked is not receipt:raise Invalid('population learned foreign return')
            self.log(dict(status='population_executor_acquired',launch=a.pack_evidence(launch),receipt=a.pack_evidence(receipt),definition=a.pack_evidence(name),synthesis=a.pack_evidence(r),paid=m.paid))
        else:self.log(dict(status='population_executor_bounded',launch=a.pack_evidence(launch),reason=kind,paid=m.paid))
        self.settle(j,CF.close(a,m,o,receipt,self.tasks.memo))

    def feedback_step(self,j):
        a=self.a;m=self.m;none=a.atom(None)
        o,source,info,rep,i=O.need(j.state,'worklet/completion-feedback',5)
        q=o.args[3]
        def save(source,info,rep,i):
            j.state=a.call('worklet/completion-feedback',o,source,info,rep,i)
        if source is none:
            kind,r=self._need_task(j,q,record=True)
            if kind in ('open','pending'):return
            if kind!='solved':self.finish_job(j,'feedback source '+kind);return
            p=CT.checked(a,m,q,r,self.tasks.memo)
            if p.args[2] is a.symbol('complete'):
                self.log(dict(status='completion_feedback_original_checked',origin=a.pack_evidence(o),receipt=a.pack_evidence(r),paid=m.paid))
                self.settle(j,CF.close(a,m,o,r,self.tasks.memo));return
            save(r,none,none,i);return
        if info is none:
            kind,r=self._need_task(j,CF.info_task(a,source),record=True)
            if kind in ('open','pending'):return
            if kind!='solved':self.finish_job(j,'feedback information '+kind);return
            save(source,r,none,i);return
        if rep is none:
            kind,r=self._need_task(j,CF.rep_task(a,info),record=True)
            if kind in ('open','pending'):return
            if kind!='solved':self.finish_job(j,'feedback representation '+kind);return
            save(source,info,r,i);return
        plans=CF.alternatives(a,m,o,source,info,rep,self.tasks.memo)
        if i.atom>=len(plans):
            # Only after actual checked information and representation
            # have exhausted a revised consuming interface may the
            # original acquired constructor's source/call tree be revised.
            # Its ordinary portable CP41 observation is still required.
            if 'compose-revision' not in self.agenda.groups[j.task].producers:
                for key,offer in self.composed_choices.retired.items():
                    if offer.args[0] is j.task and offer.args[7] is o.args[1]:
                        rev=self.composed_choices.revise_key(key,o.args[2].atom,self.tasks.memo,self.tasks.unresolved)
                        if rev is not None:
                            self.agenda.spawn(j.task,'compose-revision','producer',a.call('worklet/composed-choice',rev,a.atom(0)),j.priority)
                            self.log(dict(status='completion_feedback_constructor_revision',origin=a.pack_evidence(o),information=a.pack_evidence(info),representation=a.pack_evidence(rep),observation=a.pack_evidence(rev.args[4]),paid=m.paid))
                            self.log(dict(status='construction_revision_generated',evidence=a.pack_evidence(rev.args[4]),plans=len(rev.args[3].args),paid=m.paid))
                            break
            self.finish_job(j,'feedback alternatives exhausted');return
        fresh=plans[i.atom];d=CF.demand(a,j.task,fresh)
        if not self.tasks.is_active(d) and d not in self.tasks.memo and d not in self.tasks.unresolved:
            self.log(dict(status='completion_feedback_revision',origin=a.pack_evidence(o),source=a.pack_evidence(source),information=a.pack_evidence(info),representation=a.pack_evidence(rep),request=a.pack_evidence(fresh),synthesis=a.pack_evidence(d),paid=m.paid))
        kind,r=self._need_task(j,d,record=True)
        if kind in ('open','pending'):return
        if kind=='solved':
            definition,receipt=CF.acquired(a,d,r,self.tasks.memo)
            p=CT.checked(a,m,fresh,receipt,self.tasks.memo)
            if p.args[2] is a.symbol('complete'):
                proof=CF.close(a,m,o,receipt,self.tasks.memo)
                self.log(dict(status='completion_feedback_proof_checked',origin=a.pack_evidence(o),receipt=a.pack_evidence(receipt),definition=a.pack_evidence(definition),synthesis=a.pack_evidence(r),proof=a.pack_evidence(proof),paid=m.paid))
                self.settle(j,proof);return
        self.log(dict(status='completion_feedback_revision_bounded',origin=a.pack_evidence(o),request=a.pack_evidence(fresh),paid=m.paid))
        save(source,info,rep,a.atom(i.atom+1))

    def propose_repair(self,j,edge,k,reason):
        # One bounded alternative on a real root witness body obstruction,
        # after its membership was checked. No failed child is disproved.
        a=self.a;t=j.task;rule,_,needs=O.need(edge,'agenda/edge',3)
        if self.repair_attempted or t is not self.root_task or j.lane!='primitive' or rule.atom!='exists-intro' or k!=1 or reason!='unresolved':return
        if needs.args[0] not in self.tasks.memo or needs.args[1] not in self.tasks.unresolved:return
        if self.tasks.context(t) is not C.empty(a):return
        self.repair_attempted=True
        try:
            q=TR.request(a,self.m,t,edge,self.tasks.memo[needs.args[0]],self.tasks.unresolved[needs.args[1]],self.growth.pool)
        except Invalid:q=None
        if q is None:
            self.log(dict(status='typed_repair_declined',reason='no bounded typed open syntax from blocked demand',task=a.pack_evidence(t),paid=self.m.paid));return
        self.agenda.spawn(t,'repair','producer',a.call('worklet/repair',q,a.atom(None),a.atom(0)),j.priority)
        self.log(dict(status='typed_repair_task_generated',task=a.pack_evidence(q),blocked=a.pack_evidence(needs.args[1]),paid=self.m.paid))

    def repair_build_step(self,j):
        a=self.a;r=self.tasks.complete_repair(j.task)
        self.log(dict(status='typed_repair_candidates_checked',task=a.pack_evidence(j.task),result=a.pack_evidence(r),count=len(r.args[1].args[0].args),paid=self.m.paid))
        self.close_group(j.task,j);self._wake_completed()

    def repair_step(self,j):
        a=self.a;q,r,i=O.need(j.state,'worklet/repair',3)
        if r is a.atom(None):
            TR.verify_pool(a,self.m,q,self.growth.pool)
            kind,r=self.need_task(j,q,record=True)
            if kind in ('open','pending'):return
            if kind!='solved':self.finish_job(j,'bounded typed repair '+kind);return
            j.state=a.call('worklet/repair',q,r,i);return
        if self.tasks.memo.get(q) is not r:raise Invalid('foreign typed repair record')
        rows,=O.need(r.args[1],'result/repair-candidates',1)
        if i.atom>=len(rows.args):self.finish_job(j);return
        if self.agenda.backpressure(j):return
        candidate=rows.args[i.atom]
        _,_,w=O.need(candidate,'repair/candidate',3)
        j.state=a.call('worklet/repair',q,r,a.atom(i.atom+1))
        # The original generator remains live; don't reoffer an exact term
        # already admitted there. The repair worklet does not alter its pool.
        if w in self.growth.seen:
            self.log(dict(status='typed_repair_exact_repeat',candidate=a.pack_evidence(candidate),paid=self.m.paid));return
        self.log(dict(status='typed_repair_candidate_proposed',candidate=a.pack_evidence(candidate),task=a.pack_evidence(j.task),paid=self.m.paid))
        self.try_rule(j,'exists-intro',(w,))

    def propose_information(self,j,edge,k,reason):
        a=self.a
        q=self.information.observe(self,j,edge,k,reason)
        if q is None:return
        self.agenda.spawn(j.task,'information','information-demand',
                          a.call('worklet/information-demand',q,a.atom(None),a.atom(None),a.atom(0),a.seq(),a.atom(None),a.atom(None)),j.priority)
        self.log(dict(status='information_task_generated',task=a.pack_evidence(q),paid=self.m.paid))

    def complete_profile(self,t):
        a=self.a;m=self.m;result=None
        for source in self.interfaces.candidates(t):
            start=m.paid
            try:result,contract=self.tasks.complete_interface(t,source)
            except IR.Different as exc:
                self.log(dict(status='information_interface_declined',task=a.pack_evidence(t),source=a.pack_evidence(source.args[0]),reason=str(exc),work=m.paid-start,paid=m.paid))
                continue
            row=self.interfaces.consume(contract,source,result,m.paid-start,self.tasks.memo)
            self.log(dict(status='information_interface_used' if t.op=='task/information' else 'representation_interface_used',
                          evidence=a.pack_evidence(row),paid=m.paid))
            break
        if result is None:
            result=self.tasks.complete_information(t) if t.op=='task/information' else self.tasks.complete_representation(t)
        self.interfaces.observe(result,self.tasks.memo)
        return result

    def information_profile_step(self,j):
        if j.task.op==PF.KIND:
            r=self.tasks.complete_population(j.task)
            self.log(dict(status='population_profile_checked',task=self.a.pack_evidence(j.task),result=self.a.pack_evidence(r),paid=self.m.paid))
            self.close_group(j.task,j);self._wake_completed();return
        if j.task.op in CF.KINDS:
            r=self.tasks.complete_feedback(j.task)
            self.log(dict(status='completion_feedback_profile_checked',task=self.a.pack_evidence(j.task),result=self.a.pack_evidence(r),paid=self.m.paid))
            self.close_group(j.task,j);self._wake_completed();return
        a=self.a;r=self.complete_profile(j.task);p=r.args[2]
        root=p.args[2].args[0];cuts=root.args[3].args
        self.log(dict(status='information_profile_checked',task=a.pack_evidence(j.task),profile=a.pack_evidence(p),
                      minimal_supports=len(root.args[2].args),collective_frontiers=sum(len(x.args)>1 for x in cuts),
                      paid=self.m.paid))
        self.close_group(j.task,j);self._wake_completed()

    def representation_profile_step(self,j):
        a=self.a;r=self.complete_profile(j.task);p=r.args[2]
        self.log(dict(status='representation_profile_checked',task=a.pack_evidence(j.task),profile=a.pack_evidence(p),
                      retained=len(p.args[1].args[0].args),forgotten=len(p.args[1].args[1].args),
                      classes=len(p.args[2].args),questions=len(p.args[4].args),paid=self.m.paid))
        self.close_group(j.task,j);self._wake_completed()

    def information_demand_step(self,j):
        if j.state.op=='worklet/population-collect':self.population_collect(j);return
        if j.state.op=='worklet/population-attempt':self.population_attempt(j);return
        if j.state.op=='worklet/completion-feedback':self.feedback_step(j);return
        a=self.a;q,r,plans,i,rows,rep,stage=O.need(j.state,'worklet/information-demand',7);none=a.atom(None)
        if r is none:
            kind,r=self.need_task(j,q,record=True)
            if kind in ('open','pending'):return
            if kind!='solved':self.finish_job(j,'bounded information profile '+kind);return
            p=r.args[2]
            if r.args[1] is not I.binding(a,q,p) or self.tasks.memo.get(q) is not r:raise Invalid('foreign information result')
            j.state=a.call('worklet/information-demand',q,r,none,i,rows,none,none)
            return
        if plans is none:
            # No profile on an empty boundary. Otherwise ask the engine
            # to inspect its own frozen B demand, even if no plan survives.
            if r.args[2].args[1].args:
                t=RP.task(a,r)
                if t not in self.tasks.memo and t not in self.tasks.unresolved and not self.tasks.is_active(t):
                    self.log(dict(status='representation_task_generated',task=a.pack_evidence(t),paid=self.m.paid))
                kind,rep=self.need_task(j,t,record=True)
                if kind in ('open','pending'):return
                if kind!='solved':rep=none
            kind,profile=self.structural_read(j,r,3)
            if kind!='solved':return
            plans=I.plans(a,self.m,q,profile)
            if rep is not none:
                if self.tasks.memo.get(RP.task(a,r)) is not rep:raise Invalid('foreign representation result')
                kind,representation=self.structural_read(j,rep,3)
                if kind!='solved':return
                plans=RP.order_plans(a,self.m,rep,plans,representation)
            j.state=a.call('worklet/information-demand',q,r,plans,i,rows,rep,none)
            self.log(dict(status='information_plans_generated',task=a.pack_evidence(q),plans=a.pack_evidence(plans),paid=self.m.paid))
            return
        if i.atom>=len(plans.args):self.finish_job(j,'bounded information plans exhausted');return
        if not rows.args:
            kind,plan=self.structural_read(j,plans,i.atom)
            if kind!='solved':return
        else:plan=plans.args[i.atom]
        support,reqs=plan.args;k=len(rows.args)
        if k==len(reqs.args):
            # Actual independently proved requests may differ from the
            # incumbent plan, but the same whole collective support must close.
            actual=RB.requests(a,self.m,r,rep,plan,rows.args,self.tasks.memo,self.config.get('structural_reasoning',True))
            proof=I.close_plan(a,self.m,q,actual,rows.args,self.tasks.memo)
            self.log(dict(status='information_route_checked',task=a.pack_evidence(q),plan=a.pack_evidence(plan),paid=self.m.paid))
            self.settle(j,proof);return
        req=reqs.args[k]
        def save(value):
            j.state=a.call('worklet/information-demand',q,r,plans,i,rows,rep,value)
        if self.config.get('structural_reasoning',True) and stage is none:
            d=RB.demand(a,self.m,r,rep,plan,k,self.tasks.memo)
            if d is not None:
                stage=a.call('reasoning/construct',d);save(stage)
                self.log(dict(status='structural_reasoning_demand',task=a.pack_evidence(q),plan=a.pack_evidence(plan),
                              request=a.pack_evidence(d),assessments=a.pack_evidence(RB.assessments(a,self.m,r,support.args[k],self.tasks.memo)),paid=self.m.paid))
        if stage.op=='reasoning/construct':
            d,=stage.args
            kind,record=self.need_task(j,d,record=True)
            if kind in ('open','pending'):return
            if kind=='solved':
                proposed=RB.chosen(a,d,record,self.tasks.memo)
                save(a.call('reasoning/selected',d,record,proposed))
                self.log(dict(status='structural_reasoning_selected',task=a.pack_evidence(q),
                              synthesis=a.pack_evidence(record),request=a.pack_evidence(proposed),paid=self.m.paid))
            else:
                save(a.call('reasoning/fallback',d,a.symbol(kind)))
                self.log(dict(status='structural_reasoning_fallback',task=a.pack_evidence(q),reason=kind,paid=self.m.paid))
            return
        if stage.op=='reasoning/selected':
            _,_,req=stage.args
        kind,result=self.need_task(j,req,record=True)
        self.log(dict(status='information_debt_request',task=a.pack_evidence(q),request=a.pack_evidence(req),dependency_status=kind,paid=self.m.paid))
        if rep is not none and (question:=RP.question_for(self.m,rep,support.args[k])) is not None:
            self.log(dict(status='representation_question_consumed',task=a.pack_evidence(rep.args[0]),question=a.pack_evidence(question),
                          request=a.pack_evidence(req),dependency_status=kind,paid=self.m.paid))
        if kind in ('open','pending'):return
        if kind=='solved':
            I.record_proof(a,self.m,support.args[k],req,result,self.tasks.memo)
            j.state=a.call('worklet/information-demand',q,r,plans,i,a.seq(*rows.args,result),rep,none);return
        if stage.op=='reasoning/selected' and req is not reqs.args[k]:
            save(a.call('reasoning/fallback',stage.args[0],a.symbol(kind)))
            self.log(dict(status='structural_reasoning_fallback',task=a.pack_evidence(q),reason=kind,paid=self.m.paid))
            return
        self.log(dict(status='information_plan_bounded_failure',task=a.pack_evidence(q),plan=a.pack_evidence(plan),reason=kind,paid=self.m.paid))
        j.state=a.call('worklet/information-demand',q,r,plans,a.atom(i.atom+1),a.seq(),rep,none)

    def propose_cut(self,j,needs,k,reason):
        """V17/V18 root-relative obstruction -> one bounded optional cut.

        Use an already checked sibling of a blocked actual inference, never
        a supplied mathematical lemma or a guessed answer. No recursive
        proliferation yet; only one probe in a scoped root search.
        """
        a=self.a;t=j.task
        if self.cut_attempted or t is not self.root_task or t.op!='task/prove':
            return
        c=self.tasks.context(t);given,_=C.parts(a,c)
        lift=None
        for n in needs[:k]:
            self.m.pay('cut_sibling_scan')
            if n.op=='task/prove' and n in self.tasks.memo and self.tasks.context(n) is c and self.tasks.goal(n) not in given and n is not t:
                lift=n;break
        if lift is None:return
        self.cut_attempted=True
        family=tuple(dict.fromkeys(n for n in needs if n is not t))
        support=S.request(a,t,self.frontier.snapshot(),family)
        ret=C.return_task(a,t,lift)
        self.agenda.spawn(t,'cut','cut',a.call('worklet/cut',support,ret,a.atom(False)),j.priority)
        self.log(dict(status='cut_proposed_from_blocked_edge',task=a.pack_evidence(t),blocked=a.pack_evidence(needs[k]),
                      reason=reason,lift=a.pack_evidence(lift),support=a.pack_evidence(support),return_task=a.pack_evidence(ret),paid=self.m.paid))

    def support_step(self,j):
        p=self.tasks.complete_support(j.task)
        self.log(dict(status='support_profile_checked',task=self.a.pack_evidence(j.task),profile=self.a.pack_evidence(p),paid=self.m.paid))
        self.close_group(j.task,j);self._wake_completed()
        if j.task is self.root_task:
            if self.tasks.result(self.task) is None or self.tasks.active:raise Invalid('support root not bound')
            self.certificate=p;self.status='evidence_candidate'

    def cut_step(self,j):
        a=self.a;support,ret,stage=O.need(j.state,'worklet/cut',3)
        if stage is a.atom(False):
            kind,p=self.need_task(j,support)
            if kind in ('open','pending'):return
            if kind!='solved':self.finish_job(j,'bounded support '+kind);return
            # A positive graph witness is a real alternative. An absent
            # graph route merely motivates a trial, never proves necessity.
            baseline=p.args[1]
            if baseline.args[3].atom=='observed-witness':
                self.log(dict(status='observed_route_reused',task=a.pack_evidence(j.task),paid=self.m.paid))
                self.settle(j,baseline.args[4]);return
            j.state=a.call('worklet/cut',support,ret,a.atom(True))
            self.log(dict(status='cut_trial_after_observed_gap',task=a.pack_evidence(j.task),return_task=a.pack_evidence(ret),paid=self.m.paid))
            return
        if stage is not a.atom(True):raise Invalid('cut continuation stage')
        kind,p=self.need_task(j,ret)
        if kind in ('open','pending'):return
        if kind!='solved':self.finish_job(j,'bounded cut '+kind);return
        C.replay(a,self.m,ret,p)
        self.settle(j,p)

    def completion_step(self,j):
        a=self.a;t=j.task;rows,=O.need(j.state,'worklet/completion',1)
        if rows.kind!='tuple':raise Invalid('completion continuation registers')
        try:q=CT.next_request(a,self.m,t,rows.args,self.tasks.memo)
        except Invalid as exc:self.finish_job(j,'completion guard '+str(exc));return
        # Explicit checked task-interface requests do not need another
        # synthesized projection of the exact request descriptor.
        if self.config.get('population_feedback',False) and any(o.args[3] is t for o in self.feedback_origins) and q in self.tasks.unresolved:
            kind,r='unresolved',None
        else:kind,r=self._need_task(j,q,record=True)
        if kind in ('open','pending'):return
        if kind=='solved' and q is not t.args[1]:
            j.state=a.call('worklet/completion',a.seq(*rows.args,r))
            self.log(dict(status='completion_register_checked',task=a.pack_evidence(t),register=len(rows.args),result=a.pack_evidence(r),paid=self.m.paid))
            return
        if kind=='solved':record=self.tasks.complete_progress(t,rows.args,record=r)
        elif kind=='unresolved' and q in self.tasks.unresolved:
            record=self.tasks.complete_progress(t,rows.args,debt=q,reason=self.tasks.unresolved[q])
        else:self.finish_job(j,'completion bounded dependency '+kind);return
        self.log(dict(status='task_completion_checked',task=a.pack_evidence(t),result=a.pack_evidence(record),outcome=record.args[2].args[2].atom,checked_prefix=len(rows.args),paid=self.m.paid))
        self.close_group(t,j);self._wake_completed()
        if t is self.root_task:
            bound=self.tasks.result(self.task)
            if bound is None or self.tasks.active:raise Invalid('completion root not fully settled')
            self.certificate=bound.args[2];self.status='evidence_candidate'

    def build_step(self,j):
        if j.task.op==CT.KIND:self.completion_step(j);return
        a=self.a;t=j.task;offer=None
        if j.state.op=='worklet/service-contract':
            offer,rows=O.need(j.state,'worklet/service-contract',2)
        else:rows,=O.need(j.state,'worklet/build',1)
        if rows.kind!='tuple':raise Invalid('construction state registers')
        if offer is not None:
            try:
                q=self.services.next_request(t,offer,rows.args,self.tasks.memo)
                if q is None:SL.verify_result(a,self.m,t,offer.args[1],rows.args,self.tasks.memo)
            except Invalid as exc:
                self.services.refuse(offer)
                self.log(dict(status='service_contract_refused',offer=a.pack_evidence(offer),reason=str(exc),paid=self.m.paid))
                j.state=a.call('worklet/build',rows)
                return
        try:
            if offer is None:q=DB.next_request(a,self.m,t,rows.args,self.tasks.memo)
        except Invalid as exc:
            self.finish_job(j,'construction guard '+str(exc));return
        if q is None:
            try:r=self.tasks.complete_build(t,rows.args)
            except Invalid as exc:
                self.finish_job(j,'construction result guard '+str(exc));return
            if t.op=='task/service':
                self.log(dict(status='structural_service_checked',task=a.pack_evidence(t),definition=a.pack_evidence(t.args[1]),result=a.pack_evidence(r),paid=self.m.paid))
                if offer is not None:
                    self.services.consume(offer,r,self.tasks.memo)
                    self.log(dict(status='service_contract_used',offer=a.pack_evidence(offer),result=a.pack_evidence(r),paid=self.m.paid))
                else:
                    entry=self.services.observe(r,self.tasks.memo)
                    if entry is not None:self.log(dict(status='service_contract_acquired',entry=a.pack_evidence(entry),paid=self.m.paid))
            else:self.log(dict(status='dependent_construction_checked',task=a.pack_evidence(t),result=a.pack_evidence(r),paid=self.m.paid))
            self.close_group(t,j);self._wake_completed()
            if t is self.root_task:
                bound=self.tasks.result(self.task)
                if bound is None or self.tasks.active:raise Invalid('structural root not fully settled')
                self.certificate=bound.args[2];self.status='evidence_candidate'
            return
        # The archived dependent return scope constructor is invoked only
        # from already checked exact registers, before the child opens.
        expr=DB.parts(a,t)[1][len(rows.args)]
        if expr.op in ('build/return-request','build/checked-return') and q not in self.tasks.memo and not self.tasks.is_active(q):
            first=DB.resolve(a,self.m,expr.args[1],rows.args,self.tasks.memo)
            ret=expr.args[0] if expr.op=='build/return-request' else DB.resolve(a,self.m,expr.args[0],rows.args,self.tasks.memo)
            self.log(dict(status='dependent_return_generated',task=a.pack_evidence(ret),lift_result=a.pack_evidence(first),
                          return_task=a.pack_evidence(q),paid=self.m.paid))
        kind,r=self.need_task(j,q,record=True)
        if kind=='solved':
            prefix=a.seq(*rows.args,r)
            j.state=a.call('worklet/build',prefix) if offer is None else a.call('worklet/service-contract',offer,prefix)
            self.log(dict(status='construction_register_checked',task=a.pack_evidence(t),register=len(rows.args),result=a.pack_evidence(r),paid=self.m.paid))
            if offer is not None:self.log(dict(status='service_contract_dependency_checked',offer=a.pack_evidence(offer),request=a.pack_evidence(q),register=len(rows.args),paid=self.m.paid))
        elif kind not in ('open','pending'):
            if offer is not None:
                self.services.refuse(offer)
                self.log(dict(status='service_contract_refused',offer=a.pack_evidence(offer),reason='bounded dependency '+kind,paid=self.m.paid))
                j.state=a.call('worklet/build',rows)
            else:self.finish_job(j,'bounded construction dependency '+kind)

    def strategy_request_step(self,j):
        a=self.a;b=self.strategy_episode
        t,=O.need(j.state,'worklet/strategy-request',1)
        if j.key is not b.coordinator or t is not b.request:raise Invalid('foreign strategy coordinator')
        kind,r=self.need_task(j,t,record=True)
        if kind in ('open','pending'):return
        if kind=='solved':
            _,_,_,_,report,definition,transfer,compose,inv=O.need(r.args[2],'evidence/strategy-search',9)
            b.report=report;b.install(r.args[1].args[0])
            self.log(dict(status='recursive_strategy_definition_used',definition=a.pack_evidence(definition),task=a.pack_evidence(t),transfer=a.pack_evidence(transfer),composition=a.pack_evidence(compose),invocation=a.pack_evidence(inv),paid=self.m.paid))
            b.record_selection(self)
        else:self.log(dict(status='strategy_recursive_bounded',reason=kind,paid=self.m.paid))
        b.coordinator=None;self.finish_job(j)

    def strategy_node_step(self,j):
        a=self.a;t=j.task;rows,=O.need(j.state,'worklet/strategy-node',1)
        if t.op==ST.KINDS[2]:
            if rows.args:raise Invalid('strategy arm cursor')
            q=None
        else:q=ST.next_request(a,t,rows.args,self.tasks.memo)
        if q is not None:
            kind,r=self.need_task(j,q,record=True)
            if kind=='solved':j.state=a.call('worklet/strategy-node',a.seq(*rows.args,r))
            elif kind not in ('open','pending'):self.finish_job(j,'bounded strategy dependency '+kind)
            return
        r=self.tasks.complete_strategy(t)
        self.log(dict(status='strategy_task_checked',task_kind=t.op,task=a.pack_evidence(t),result=a.pack_evidence(r),paid=self.m.paid))
        self.close_group(t,j);self._wake_completed()

    def construction_policy_step(self,j):
        a=self.a;t=j.task;rows,=O.need(j.state,'worklet/construction-policy',1);before=self.m.paid
        base,candidate=t.args[5:7]
        if len(rows.args)<2:
            arm=(base,candidate)[len(rows.args)]
            row=self.tasks.construction_policy_arm(t,arm)
            j.state=a.call('worklet/construction-policy',a.seq(*rows.args,row))
            self.log(dict(status='construction_policy_trial',task=a.pack_evidence(t),report=a.pack_evidence(row),paid=self.m.paid,slice_paid=self.m.paid-before))
            return
        r=self.tasks.complete_construction_policy(t,rows.args)
        composition=self.tasks.memo.reports.get(r)
        if composition is not None:self.log(dict(status='construction_strategy_composed',evidence=a.pack_evidence(composition),paid=self.m.paid))
        self.log(dict(status='construction_policy_checked',task=a.pack_evidence(t),result=a.pack_evidence(r),
                      reason=r.args[2].args[3].atom,economics=a.pack_evidence(SP.economics(a,r.args[2])),paid=self.m.paid,slice_paid=self.m.paid-before))
        self.close_group(t,j);self._wake_completed()

    def synthesis_step(self,j):
        a=self.a;t=j.task;before=self.m.paid
        if j.state.op=='worklet/synthesis-policy':
            policy,=O.need(j.state,j.state.op,1)
            if self.strategy_episode.bypass(t):
                j.state=GC.state(a,t,self.tasks.memo)
                return
            kind,r=self.need_task(j,policy,record=True)
            if kind in ('open','pending'):return
            if kind=='solved':
                j.state=GC.frontier_state(a,t,self.tasks.memo,r)
                self.log(dict(status='construction_policy_consumed',task=a.pack_evidence(t),policy=a.pack_evidence(j.state.args[5] if j.state.op=='worklet/synthesis-frontier' else r),
                              selected=j.state.op=='worklet/synthesis-frontier',paid=self.m.paid,activation_paid=self.m.paid-before))
            else:j.state=GC.state(a,t,self.tasks.memo,priced=self.config.get('construction_policy_economics',True))
            return
        cut,origins,defs,i,failures=GC.state_parts(a,t,j.state,self.tasks.memo)
        if i.atom==len(defs.args):
            state=GC.expand_frontier(a,t,j.state,self.tasks.memo)
            if state is not None:
                j.state=state
                self.log(dict(status='construction_policy_rollback',task=a.pack_evidence(t),policy=a.pack_evidence(state.args[5]),paid=self.m.paid,rollback_paid=self.m.paid-before))
                return
            excluded=GC.exclusion(a,t,j.state,self.tasks.memo)
            if excluded is not None:self.log(dict(status='construction_frontier_excluded',task=a.pack_evidence(t),evidence=a.pack_evidence(excluded),paid=self.m.paid))
            self.finish_job(j,'bounded construction alternatives exhausted');return
        d=defs.args[i.atom];q=GC.invocation(a,t,d)
        kind,r=self.need_task(j,q,record=True)
        if kind in ('open','pending'):return
        if kind=='solved':
            try:GC.matches(a,t,O.need(r.args[1],'result/checked-service',1)[0],self.tasks.memo)
            except Invalid:kind='guard'
            else:
                record=self.tasks.complete_synthesis(t,j.state,r)
                self.log(dict(status='synthesis_definition_checked',task=a.pack_evidence(t),result=a.pack_evidence(record),
                              definition=a.pack_evidence(d),candidate=i.atom,alternatives=len(defs.args),paid=self.m.paid))
                self.close_group(t,j);self._wake_completed()
                if t is self.root_task:
                    bound=self.tasks.result(self.task)
                    if bound is None or self.tasks.active:raise Invalid('construction root not fully settled')
                    self.certificate=bound.args[2];self.status='evidence_candidate'
                return
        row=a.call('synth/attempt',q,a.symbol(kind),r if kind=='guard' else a.atom(None))
        self.log(dict(status='synthesis_candidate_bounded',task=a.pack_evidence(t),candidate=i.atom,
                      evidence=a.pack_evidence(row),paid=self.m.paid))
        j.state=GC.advance(a,t,j.state,row,self.tasks.memo)

    def return_step(self,j):
        a=self.a;none=a.atom(None);original,lift=O.need(j.task,'task/return',2)
        if j.state.op=='worklet/return-synthesis':
            demand,=O.need(j.state,'worklet/return-synthesis',1)
            if demand is not GC.return_demand(a,j.task):raise Invalid('foreign return synthesis')
            kind,r=self.need_task(j,demand,record=True)
            if kind in ('open','pending'):return
            if kind=='solved':
                d,source=O.need(r.args[1],'result/synthesis',2)
                if r.args[1] is not GC.binding(a,demand,r.args[2],self.tasks.memo):
                    raise Invalid('unverified synthesis return')
                first,named=O.need(source.args[1],'result/checked-service',1)[0].args
                if self.tasks.memo.get(lift) is not first:raise Invalid('synthesis lift binding')
                # GC.matches checked the exact naming receipt linked to lift;
                # use the existing checked extended-context constructor only.
                second=C.return_request(a,j.task,first)
                j.state=a.call('worklet/return',first,second)
                self.log(dict(status='synthesized_return_generated',task=a.pack_evidence(j.task),source=a.pack_evidence(r),
                              return_task=a.pack_evidence(second),paid=self.m.paid))
            else:
                j.state=a.call('worklet/return-build',DB.return_plan(a,j.task))
                self.log(dict(status='return_synthesis_fallback',task=a.pack_evidence(j.task),outcome=kind,paid=self.m.paid))
            return
        if j.state.op=='worklet/return-build':
            plan,=O.need(j.state,'worklet/return-build',1)
            if plan is not DB.return_plan(a,j.task):raise Invalid('foreign return construction')
            kind,r=self.need_task(j,plan,record=True)
            if kind in ('open','pending'):return
            if kind=='solved':
                _,v,p=O.need(r,'task/result',3)
                if v is not DB.binding(a,self.m,plan,p,self.tasks.memo):raise Invalid('foreign return construction output')
                output,=O.need(v,'result/checked-construction',1)
                first,second,named=output.args
                if self.tasks.memo.get(lift) is not first or self.tasks.memo.get(C.return_request(a,j.task,first)) is not second:
                    raise Invalid('construction proof dependency mismatch')
                cert=C.proof(a,original,C.RETURN_RULE,(self.tasks.goal(lift),),(first.args[2],second.args[2]))
                self.settle(j,cert);return
            # Construction overhead or bounded refusal is not evidence of
            # mathematical impossibility. Try the original checked route.
            j.state=a.call('worklet/return',none,none)
            self.log(dict(status='dependent_construction_fallback',task=a.pack_evidence(j.task),outcome=kind,paid=self.m.paid))
            return
        first,second=O.need(j.state,'worklet/return',2)
        if first is none:
            kind,p=self.need_task(j,lift)
            if kind in ('open','pending'):return
            if kind!='solved':self.finish_job(j,'lift dependency '+kind);return
            first=self.tasks.result(lift);second=C.return_request(a,j.task,first)
            j.state=a.call('worklet/return',first,second)
            self.log(dict(status='dependent_return_generated',task=a.pack_evidence(j.task),lift_result=a.pack_evidence(first),
                          return_task=a.pack_evidence(second),paid=self.m.paid))
            return
        if self.tasks.result(lift) is not first or C.return_request(a,j.task,first) is not second:
            raise Invalid('foreign dependent return continuation')
        kind,p=self.need_task(j,second)
        if kind in ('open','pending'):return
        if kind!='solved':self.finish_job(j,'return dependency '+kind);return
        cert=C.proof(a,original,C.RETURN_RULE,(self.tasks.goal(lift),),(first.args[2],p))
        self.settle(j,cert)

    def program_step(self,j):
        a=self.a;m=self.m;g=self.tasks.goal(j.task);dispatch=self.learn.dispatch
        program,state,dep=O.need(j.state,'worklet/program',3)
        none=a.atom(None)
        try:
            if state is none:
                state=dispatch.start(g,program)
                if state is None:self.finish_job(j,'acquired head mismatch');return
                j.state=a.call('worklet/program',program,state,none);return
            if dep is not none:
                child=O.need(dep,'search/dependency',6)[2]
                kind,proof=self.need(j,child)
                self.log(dict(status='acquired_program_request',name=program.args[0].atom,goal=a.pack_evidence(child),
                              dependency_status=kind,paid=m.paid))
                if kind in ('open','pending'):return
                if kind!='solved':raise Invalid('bounded dependency '+kind)
                action,value=dispatch.fulfill(dep,proof)
            else:action,value=dispatch.advance(state)
            if action=='request':j.state=a.call('worklet/program',program,state,value);return
            if action=='continue':j.state=a.call('worklet/program',program,value,none);return
            if action!='done' or O.need(value,'proof/step',4)[0] is not g:raise Invalid('acquired goal mismatch')
            n=P.checked(a,m,value)
        except (Invalid,V.Mismatch,V.Unbound) as e:
            self.learn.record(program,False);self.learned_rejected+=1
            self.log(dict(status='acquired_program_rejected',name=program.args[0].atom,reason=str(e),paid=m.paid))
            self.finish_job(j,'acquired program rejected');return
        portfolio=self.learn.record(program,True);self.learned_hits+=1
        self.log(dict(status='portfolio_validation',report=portfolio,paid=m.paid))
        self.log(dict(status='acquired_program_replayed',name=program.args[0].atom,proof=a.pack_evidence(value),program_steps=n,paid=m.paid))
        self.settle(j,value,learned=True)

    def recursive_demand_step(self,j):
        a=self.a;q,=O.need(j.state,'worklet/recursive-demand',1)
        kind,r=self.need_task(j,q,record=True)
        if kind in ('open','pending'):return
        if kind!='solved':
            self.recursive.failures.append(q);self.finish_job(j,'bounded recursive demand '+kind);return
        p=R.proof_from(a,q,r,self.tasks.memo)
        if not any(row.args[0].op=='task/recursive-call' for row in r.args[2].args[1].args):
            self.recursive.failures.append(q);self.finish_job(j,'recursive probe reached base only');return
        self.recursive.successes.append(q)
        self.log(dict(status='acquired_recursive_reused',task=a.pack_evidence(q),result=a.pack_evidence(r),paid=self.m.paid))
        self.settle(j,p,learned=True)

    def recursive_call_step(self,j):
        a=self.a;t=j.task;g,e=R.parts(a,t);d=self.learn.dispatch
        inherited=e in self.recursive.inherited.values()
        fields=O.need(j.state,'worklet/recursive-call',4 if inherited else 3)
        state,dep,rows=fields[:3];none=a.atom(None);contract=fields[3] if inherited else none
        def continuation(st,dp,rs):
            return a.call('worklet/recursive-call',st,dp,rs,*((contract,) if inherited else ()))
        try:
            if state is none:
                kind,program=self.structural_read(j,e,2)
                if kind!='solved':return
                state=d.start(g,program)
                if state is None:raise Invalid('recursive head mismatch')
                j.state=continuation(state,none,rows);return
            if dep is not none:
                q=R.contract_route(a,t,contract,dep,rows.args) if inherited else R.route(a,t,dep)
                kind,r=self.need_task(j,q,record=True)
                self.log(dict(status='recursive_self_request' if q.op=='task/recursive-call' else 'recursive_base_request',
                              name=e.args[0].atom,task=a.pack_evidence(t),dependency=a.pack_evidence(q),dependency_status=kind,paid=self.m.paid))
                if kind in ('open','pending'):return
                if kind!='solved':raise Invalid('bounded recursive dependency '+kind)
                p=R.proof_from(a,q,r,self.tasks.memo);rows=a.seq(*rows.args,r)
                action,value=d.fulfill(dep,p)
            else:action,value=d.advance(state)
            if action=='request':
                if inherited and contract is none:
                    contract=R.open_contract(a,t,value)
                    self.log(dict(status='recursive_open_contract_checked',task=a.pack_evidence(t),contract=a.pack_evidence(contract),
                                  obligations=len(contract.args[2].args),paid=self.m.paid))
                j.state=continuation(state,value,rows);return
            if action=='continue':j.state=continuation(value,none,rows);return
            if action!='done':raise Invalid('recursive continuation action')
            result=self.tasks.complete_recursive(t,rows,value)
        except R.ERRORS as ex:
            self.finish_job(j,'recursive invocation rejected: '+str(ex));return
        self.log(dict(status='recursive_invocation_checked',task=a.pack_evidence(t),result=a.pack_evidence(result),
                      self_dependencies=sum(r.args[0].op=='task/recursive-call' for r in rows.args),paid=self.m.paid))
        self.close_group(t,j);self._wake_completed()

    def maybe_meta(self):
        # One bounded opportunity after actual grammar work, not a supplied
        # mathematical task or a recursive optimisation cascade.
        if self.meta_attempted or self.agenda.bias_kind is not None or self.root_task.op!='task/prove' or self.expansions%8:return
        if not self.growth.use_evidence:return
        self.m.pay('meta_trigger_scan',1+len(self.growth.trials))
        if not any(r.args[4].atom=='exact-repeat' for r in self.growth.trials):return
        quota=min(M.MAX_TRIAL,(self.m.cap-self.m.paid)//8)
        if quota<M.MIN_TRIAL:return
        choice=M.opportunity(self)
        if choice is None:return
        candidate,origin=choice;self.meta_attempted=True
        snap=self.snapshot_object()
        t=M.request(self.a,self.root_task,snap,self.agenda.policy,candidate,origin,quota)
        j=self.agenda.spawn(self.root_task,'meta','policy-request',self.a.call('worklet/policy-request',t),0)
        self.meta_job=j.key
        self.log(dict(status='meta_task_generated',task=self.a.pack_evidence(t),candidate=self.a.pack_evidence(candidate),
                      origin=self.a.pack_evidence(origin),paid=self.m.paid))

    def policy_request_step(self,j):
        t,=O.need(j.state,'worklet/policy-request',1)
        kind,p=self.need_task(j,t)
        if kind in ('open','pending'):return
        if kind=='solved':
            kind,chosen=self.structural_read(j,p,4)
            if kind!='solved':return
            self.meta_selection=p
            if chosen is not self.agenda.policy:
                self.meta_incumbent=self.agenda.policy
                self.agenda.install(chosen);self.meta_lease=M.HORIZON;self.meta_used=False
                self.log(dict(status='policy_activated',selection=self.a.pack_evidence(p),lease=self.meta_lease,paid=self.m.paid))
            else:self.log(dict(status='policy_retained',selection=self.a.pack_evidence(p),paid=self.m.paid))
        else:self.log(dict(status='policy_request_unresolved',outcome=kind,paid=self.m.paid))
        self.meta_job=None;self.finish_job(j)

    def policy_trial_step(self,j):
        a=self.a;t=j.task;none=a.atom(None)
        r0,r1=O.need(j.state,'worklet/policy-trial',2)
        root,snap,base,candidate,origin,horizon,quota=M.parts(a,t)
        if r0 is none or r1 is none:
            policy=base if r0 is none else candidate
            r=M.run_trial(self,t,policy)
            j.state=a.call('worklet/policy-trial',r if r0 is none else r0,none if r0 is none else r)
            self.log(dict(status='policy_trial_observed',report=a.pack_evidence(r),branch='incumbent' if policy is base else 'candidate',
                          outcome=r.args[2].atom,steps=r.args[3].atom,clone_paid=r.args[4].atom,
                          search_paid=r.args[5].atom,trial_paid=r.args[6].atom,
                          checked=len(r.args[7].args),worklets=[v.atom for v in r.args[9].args],paid=self.m.paid))
            return
        nodes=self.m.count['scoped_bundle_node'];hits=self.m.count['scoped_bundle_hit']
        p=self.tasks.complete_policy(t,r0,r1)
        self.log(dict(status='policy_task_checked',selection=a.pack_evidence(p),reason=p.args[4].atom,
                      shared_replay_nodes=self.m.count['scoped_bundle_node']-nodes,
                      shared_replay_hits=self.m.count['scoped_bundle_hit']-hits,paid=self.m.paid))
        self.close_group(t,j)

    def begin_portfolio(self,key,entries,quota):
        if self.active is not None or self.meta_attempted or self.meta_job is not None:raise Invalid('portfolio unsafe boundary')
        a=self.a;self.meta_attempted=True
        t=MP.request(a,self.root_task,self.snapshot_object(),key,entries,quota)
        gate=self.acquisition.economics if self.acquisition is not None else None
        if gate is not None and (gate.duplicate(t) or not gate.authorize(t)):return
        j=self.agenda.spawn(self.root_task,'meta','portfolio-request',a.call('worklet/portfolio-request',t),0)
        self.meta_job=j.key
        self.log(dict(status='portfolio_task_generated',task=a.pack_evidence(t),offers=[x.args[0].args[0].atom for x in entries],quota=quota,paid=self.m.paid))

    def portfolio_request_step(self,j):
        t,=O.need(j.state,'worklet/portfolio-request',1)
        kind,p=self.need_task(j,t)
        if kind in ('open','pending'):return
        if kind=='solved':
            if self.acquisition is None:raise Invalid('portfolio missing source custody')
            self.acquisition.apply_experiment(p)
        else:
            if self.acquisition is not None and self.acquisition.economics is not None:self.acquisition.economics.abandon('portfolio request unresolved')
            self.log(dict(status='portfolio_request_unresolved',outcome=kind,paid=self.m.paid))
        self.meta_job=None;self.finish_job(j)

    def portfolio_trial_step(self,j):
        a=self.a;t=j.task;rows,=O.need(j.state,'worklet/portfolio-trial',1)
        n=1<<len(MP.parts(a,t)[4])
        gate=self.acquisition.economics if self.acquisition is not None else None
        if gate is not None and not gate.allow(t.args[5].atom if len(rows.args)<n else 1):
            self.finish_job(j,'economic comparison reservation exhausted');return
        if len(rows.args)<n:
            r=MP.run_trial(self,t,len(rows.args),full_wire=gate is not None)
            j.state=a.call('worklet/portfolio-trial',a.seq(*rows.args,r))
            self.log(dict(status='portfolio_trial_observed',report=a.pack_evidence(r),mask=r.args[1].atom,
                          outcome=r.args[2].atom,steps=r.args[3].atom,clone_paid=r.args[4].atom,
                          activation_paid=r.args[5].atom,search_paid=r.args[6].atom,
                          trial_paid=r.args[7].atom,checked=len(r.args[8].args),paid=self.m.paid))
            return
        p=self.tasks.complete_portfolio(t,rows.args)
        self.log(dict(status='portfolio_task_checked',selection=a.pack_evidence(p),mask=p.args[2].atom,
                      reason=p.args[3].atom,trial_paid=sum(r.args[7].atom for r in rows.args),paid=self.m.paid))
        self.close_group(t,j)

    def after_meta_lease(self,j):
        if j.lane=='meta' or not self.meta_lease:return
        self.meta_lease-=1
        if not self.meta_lease or self.status!='searching':
            self.agenda.install(self.meta_incumbent);self.meta_lease=0
            self.log(dict(status='policy_rollback',policy=self.a.pack_evidence(self.meta_incumbent),
                          reason='bounded lease completed or root terminated',paid=self.m.paid))

    def expand(self):
        if self.status!='searching':return
        # One bounded safe continuation boundary, not an unmetered thread.
        self.strategy_episode.maybe(self)
        self.maybe_meta()
        self.m.pay('agenda_step');self.expansions+=1
        region=self.strategy_episode.region(self);coordinator=self.strategy_episode.coordinator
        if region is None and self.meta_job is not None and self.config.get('structural_handoffs',False):
            coordinator=self.meta_job;region=[self.root_task];seen=set(region)
            todo=[self.tasks.links[coordinator][1]] if coordinator in self.tasks.links else []
            while todo:
                t=todo.pop();self.m.pay('handoff_meta_region')
                if t in seen:continue
                seen.add(t);region.append(t)
                for k in self.tasks.children.get(t,()):
                    self.m.pay('handoff_meta_link');todo.append(self.tasks.links[k][1])
                if t in self.tasks.waiting:todo.append(self.tasks.waiting[t])
        j=self.agenda.take(meta=self.meta_job is not None,region=region,coordinator=coordinator if self.config.get('structural_handoffs',False) else None)
        if j is None:raise Invalid('open agenda has no ready worklet')
        before=self.m.paid;self.active=j.key
        from . import global_purchases as PP
        purchase_family=PP.family(j) if self.agenda.purchases is not None else None
        checked_before=len(self.tasks.memo)
        progress_mode=self.config.get('proof_progress_purchases',False)
        root_dependencies=PP.root_dependencies(self) if progress_mode else ();self.purchase_local=0
        def purchase_step():
            if progress_mode:
                self.m.pay('root_purchase_progress_scan',1+len(root_dependencies))
                checked=int(any(q in self.tasks.memo for q in root_dependencies))
                root=int(self.root_task in self.tasks.memo)
                progress=(checked,root,self.purchase_local)
                self.agenda.after_step(j,before,purchase_family,sum(progress),progress)
            else:self.agenda.after_step(j,before,purchase_family,len(self.tasks.memo)-checked_before)
        if j.lane!='meta' and self.meta_lease and not self.meta_used:
            self.meta_used=True
            self.log(dict(status='policy_applied_to_live_work',policy=self.a.pack_evidence(self.agenda.policy),
                          worklet=j.key.args[0].atom,kind=j.kind,paid=self.m.paid))
        proposal=self.aliases.consider(self,j)
        if proposal is not None:
            self.log(dict(status='equivalent_witness_deferred',task=self.a.pack_evidence(j.task),worklet=j.key.args[0].atom,
                          evidence=self.a.pack_evidence(proposal),paid=self.m.paid))
            purchase_step();self.after_meta_lease(j);self.active=None;return
        if j.kind=='producer':
            if j.lane=='primitive':self.primitive(j)
            elif j.lane=='repair':self.repair_step(j)
            elif j.lane=='proof-transfer':self.proof_transfer_producer(j)
            elif j.lane=='graph-transfer':self.graph_transfer_step(j)
            elif j.lane=='occurrence-search':self.occurrence_step(j)
            elif j.lane=='cut-transfer':self.cut_transfer_step(j)
            elif j.lane=='cold-search':self.cold_search_step(j)
            elif j.lane=='cold-return':self.cold_return_step(j)
            elif j.lane in ('goal','goal-revision'):self.goal_producer(j)
            elif j.lane in ('compose','compose-revision'):self.composition_producer(j)
            elif j.lane=='context':self.context_producer(j)
            else:self.library_producer(j)
        elif j.kind=='edge':self.edge_step(j)
        elif j.kind=='program':self.program_step(j)
        elif j.kind=='recursive-demand':self.recursive_demand_step(j)
        elif j.kind=='recursive-call':self.recursive_call_step(j)
        elif j.kind=='return':self.return_step(j)
        elif j.kind=='build':self.build_step(j)
        elif j.kind=='synthesis':self.synthesis_step(j)
        elif j.kind=='construction-policy':self.construction_policy_step(j)
        elif j.kind=='strategy-request':self.strategy_request_step(j)
        elif j.kind=='strategy-node':self.strategy_node_step(j)
        elif j.kind=='repair-build':self.repair_build_step(j)
        elif j.kind=='support':self.support_step(j)
        elif j.kind=='representation-profile':self.representation_profile_step(j)
        elif j.kind=='information-profile':self.information_profile_step(j)
        elif j.kind=='information-demand':self.information_demand_step(j)
        elif j.kind=='cut':self.cut_step(j)
        elif j.kind=='portfolio-request':self.portfolio_request_step(j)
        elif j.kind=='portfolio-trial':self.portfolio_trial_step(j)
        elif j.kind=='policy-request':self.policy_request_step(j)
        elif j.kind=='policy-trial':self.policy_trial_step(j)
        else:raise Invalid('unknown worklet kind')
        self._wake_completed();purchase_step()
        self.aliases.observe(self,j)
        used=self.growth.record_use(j,self.tasks,self.agenda.policy,self.revision())
        if used is not None:self.log(dict(status='grammar_named_witness_observed',evidence=self.a.pack_evidence(used),paid=self.m.paid))
        self.after_meta_lease(j);self.active=None
        if self.status!='searching' and self.strategy_episode.live is not None:
            self.m.pay('strategy_episode_terminal')
            self.log(dict(status='strategy_episode_terminal',outcome=self.status,live_paid=self.m.paid-self.strategy_episode.live,episode_paid=self.m.paid-self.strategy_episode.begin,paid=self.m.paid))

    def snapshot_object(self):
        # Snapshot serialization must not perturb the live LRU, particularly
        # when historical library keys originate from an unordered set.
        previous=self.a.frozen_export;self.a.frozen_export=True
        try:return self._snapshot_object()
        finally:self.a.frozen_export=previous

    def _snapshot_object(self):
        if self.active is not None:raise Invalid('not a safe agenda boundary')
        a=self.a
        none=a.atom(None)
        meta=a.call('meta/state',a.atom(self.meta_attempted),self.meta_job or none,a.atom(self.meta_lease),
                    self.meta_incumbent or none,self.meta_selection or none,a.atom(self.meta_used))
        return a.call('search/v212-fusion-snapshot',self.task,self.root,self.root_task,
            self.growth.snapshot(),a.call('library/program-bundle',self.learn.snapshot(),self.recursive.snapshot(),*((self.services.snapshot(),) if self.services.has_state() else ()),*((self.choices.snapshot(),) if self.choices.has_state() else ()),*((self.goal_choices.snapshot(),) if self.goal_choices.has_state() else ()),*((self.composed_choices.snapshot(),) if self.composed_choices.has_state() else ()),*((a.call('library/feedback-state',a.seq(*self.feedback_origins),*((a.seq(*self.population_launches),) if self.config.get('population_feedback',False) else ())),) if self.feedback_origins else ())),self.agenda.snapshot(),self.tasks.snapshot(),
            self.frontier.snapshot(),(a.call('evidence/equality-runtime',self.equivalence.snapshot(),self.class_matches.snapshot()) if self.class_matches.has_state() else self.equivalence.snapshot()),
            a.seq(*(a.seq(t,a.datum(d)) for t,d in self.fail_scope.items())),
            a.datum(self.stats()),self.certificate if self.certificate is not None else a.atom(None),a.cache_state(),
            a.seq(*(space.snapshot() for space in self.contexts.values())),(a.call('information/runtime',a.atom(self.cut_attempted),self.information.snapshot(),*((self.interfaces.snapshot(),) if self.interfaces.sources else ())) if self.information.pending or self.information.attempted else a.atom(self.cut_attempted)),self.aliases.snapshot(),meta,self._fragment_snapshot())

    def _fragment_snapshot(self):
        fragments=self.fragments.snapshot();episode=self.strategy_episode.snapshot()
        return fragments if episode is None else self.a.call('strategy/episode-bundle',fragments,episode)

    def snapshot(self):return self.a.pack(self.snapshot_object())

    @classmethod
    def restore(cls,a,m,task,config,wire):
        return cls.restore_object(a,m,task,config,a.unpack(wire))

    @classmethod
    def restore_object(cls,a,m,task,config,s,trusted_recursive=None,trusted_choices=None):
        t,root,root_task,growth,library,agenda,tasks,frontier,equivalence,fail_scope,statistics,cert,cache,contexts,cut,aliases,meta,fragments=O.need(s,'search/v212-fusion-snapshot',18)
        if t is not task:
            raise Invalid('foreign structural checkpoint')
        obj=cls.__new__(cls);obj.a,obj.m,obj.task,obj.config=a,m,task,config;obj.root=root;obj.root_task=root_task
        obj.growth=G.Growth.restore(a,m,root,config['syntax_cost'],config['syntax_terms'],growth)
        bundle=O.need(library,'library/program-bundle')
        if len(bundle) not in (2,3,4,5,6,7):raise Invalid('checkpoint program bundle arity')
        library,recursive=bundle[:2];extras={x.op:x for x in bundle[2:]}
        if len(extras)!=len(bundle)-2 or set(extras)-{'library/service-traces','library/choice-state','library/goal-choice-state','library/composed-choice-state','library/feedback-state'}:raise Invalid('foreign program bundle')
        service_wire=extras.get('library/service-traces');choice_wire=extras.get('library/choice-state');goal_wire=extras.get('library/goal-choice-state');composed_wire=extras.get('library/composed-choice-state')
        obj.learn=L.Programs.restore(a,m,config['library_cap'],library);obj.events=[];obj.acquisition=None
        obj.tasks=TaskRuntime.restore(a,m,config['frontier_states'],obj.log,tasks,config.get('structural_strategy_composition',True),config)
        obj.recursive=R.Book.restore(a,m,recursive,obj.tasks.memo,trusted_recursive)
        obj.services=SL.Book.restore(a,m,config['library_cap'],service_wire,obj.tasks.memo)
        for q in (*obj.tasks.active,*obj.tasks.memo,*obj.tasks.unresolved):
            if q.op=='task/recursive-call' and R.parts(a,q)[1] not in obj.recursive.entries.values():raise Invalid('checkpoint unadmitted recursive task')
        if obj.tasks.leaf(task) is not root_task or obj.tasks.goal(root_task) is not root:
            raise Invalid('checkpoint original task binding')
        obj.contexts={}
        information=None;interface_wire=None
        if cut.op=='information/runtime':
            bundle=O.need(cut,'information/runtime')
            if len(bundle) not in (2,3):raise Invalid('information checkpoint arity')
            cut,information=bundle[:2];interface_wire=bundle[2] if len(bundle)==3 else None
        if type(cut.atom) is not bool:raise Invalid('checkpoint cut flag')
        obj.cut_attempted=cut.atom
        if contexts.kind!='tuple' or len(contexts.args)>config['frontier_states']:raise Invalid('context snapshot cap')
        for row in contexts.args:
            space=CS.Space.restore(a,m,config['frontier_states'],row)
            if space.c in obj.contexts or space.c is C.empty(a):raise Invalid('foreign context space')
            obj.contexts[space.c]=space
        obj.agenda=Worklets.restore(a,m,config['frontier_states'],obj.log,agenda,checked_continuations=config.get('checked_continuations',False),memo=obj.tasks.memo,global_purchases=config.get('global_purchases',False),progress_purchases=config.get('proof_progress_purchases',False))
        obj.goal_choices=GD.Book.restore(a,m,config.get('goal_construction',False),goal_wire,obj.tasks.memo,obj.agenda,config.get('goal_revision',False),config.get('body_feedback',False),config.get('cold_composition',False))
        obj.choices=CL.Book.restore(a,m,config['library_cap'],config.get('construction_learning',False),choice_wire,obj.tasks.memo,obj.agenda,trusted_choices,cert,config.get('durable_fragments',False),config.get('induced_interfaces',False),config.get('graph_interfaces',False),config.get('cut_interfaces',False),config.get('cut_wide',False),config.get('occurrence_interfaces',False),config.get('occurrence_counts',False),config.get('hypergraph_interfaces',False),config.get('hypergraph_batch',False),config.get('hypergraph_programs',False),config.get('hypergraph_proof_reuse',False),config.get('hypergraph_composition',False),config.get('hypergraph_subprogram_reuse',False),config.get('hypergraph_economics',False),config.get('hypergraph_economic_feedback',False),config.get('hypergraph_capabilities',False),config.get('capability_composition',False),config.get('parameterized_interfaces',False),config.get('parameterized_proof_composition',False),config.get('structural_views',False),config.get('learned_views',False))
        obj.composed_choices=CO.Book.restore(a,m,config.get('construction_composition',False),composed_wire,obj.tasks.memo,obj.agenda,obj.choices.entries,config.get('construction_revision',False))
        inherited_entries=CL.catalogue_parts(obj.choices.inherited)[1]
        for entry in obj.choices.entries:
            if entry.op=='definition/choice-origin-single' and entry not in inherited_entries and entry.args[3] not in obj.goal_choices.used.values():raise Invalid('unobserved goal construction origin')
            if entry.op=='definition/choice-origin-induced' and entry not in inherited_entries and entry.args[3] is not obj.choices.induced_use:raise Invalid('unobserved induced construction origin')
            if entry.op=='definition/choice-origin-composed' and entry not in inherited_entries and entry.args[3] not in obj.composed_choices.used.values():raise Invalid('unobserved composed construction origin')
        attempted,job,lease,inc,selection,used=O.need(meta,'meta/state',6);none=a.atom(None)
        if type(attempted.atom) is not bool or type(used.atom) is not bool or type(lease.atom) is not int or not 0<=lease.atom<=M.HORIZON:
            raise Invalid('checkpoint meta state')
        obj.meta_attempted=attempted.atom;obj.meta_job=None if job is none else job
        obj.meta_lease=lease.atom;obj.meta_incumbent=None if inc is none else inc
        obj.meta_selection=None if selection is none else selection;obj.meta_used=used.atom
        if obj.meta_job is not None and (not obj.meta_attempted or obj.meta_job not in obj.agenda.jobs or obj.meta_lease or obj.meta_selection is not None):
            raise Invalid('checkpoint policy coordinator')
        if obj.meta_selection is not None:
            if not obj.meta_attempted:raise Invalid('unattempted policy selection')
            tmeta=obj.meta_selection.args[0]
            if tmeta not in obj.tasks.memo or obj.tasks.memo[tmeta].args[2] is not obj.meta_selection:raise Invalid('checkpoint unbound selection')
        if obj.meta_lease and (obj.meta_incumbent is None or obj.meta_selection is None or obj.meta_selection.args[3] is not obj.agenda.policy
                              or obj.meta_incumbent is not M.parts(a,obj.meta_selection.args[0])[2]):
            raise Invalid('checkpoint policy lease')
        if not obj.meta_lease and (obj.meta_used and obj.meta_incumbent is None or obj.meta_incumbent is not None and obj.agenda.policy is not obj.meta_incumbent):
            raise Invalid('checkpoint policy rollback')
        if obj.meta_job is not None:
            coordinator=obj.agenda.jobs[obj.meta_job]
            if coordinator.kind not in ('policy-request','portfolio-request') or coordinator.lane!='meta' or coordinator.task is not root_task:
                raise Invalid('checkpoint foreign coordinator')
        obj.frontier=ProofFrontier.restore(a,m,config['frontier_states'],frontier)
        if config.get('body_feedback',False):
            from . import body_feedback as BF
            for t0,space in obj.goal_choices.revisions.items():
                if space.args[1].op=='goal/body-demand':BF.live(a,m,t0,space.args[1],obj.tasks.memo,obj.frontier)
        obj.feedback_origins=[];obj.population_launches=[]
        if (wire:=extras.get('library/feedback-state')) is not None:
            population=config.get('population_feedback',False)
            fields=O.need(wire,'library/feedback-state',2 if population else 1);origins=fields[0]
            if not config.get('completion_feedback',False) or origins.kind!='tuple' or not 1<=len(origins.args)<=(PF.MAX_ORIGINS if population else CF.MAX_ORIGINS):raise Invalid('feedback origin cap')
            for o in origins.args:
                t0,*_=CF.origin_parts(a,a,o,obj.tasks.memo,obj.frontier)
                if o in obj.feedback_origins or sum(x.args[0] is t0 for x in obj.feedback_origins)>=(PF.MAX_ANCHOR if population else 1):raise Invalid('duplicate or excessive feedback anchor')
                obj.feedback_origins.append(o)
            if population:
                launched=fields[1]
                if launched.kind!='tuple' or len(launched.args)>PF.MAX_ORIGINS*PF.MAX_PROPOSALS:raise Invalid('population launch cap')
                for row in launched.args:
                    o,r,proposal,q=O.need(row,'population/launch',4)
                    if o not in obj.feedback_origins or any(x.args[0] is o and x.args[3] is q for x in obj.population_launches) or PF.revised(a,a,o,r,proposal,obj.tasks.memo) is not q:raise Invalid('foreign population launch')
                    obj.population_launches.append(row)
        obj.information=I.Book.restore(a,m,information,obj.frontier,obj.tasks.memo) if information is not None else I.Book(a,m)
        obj.interfaces=IR.Book.restore(a,m,interface_wire,obj.tasks.memo)
        for q in (*obj.tasks.active,*obj.tasks.memo,*obj.tasks.unresolved):
            if q.op=='task/information' and q not in obj.information.offers:raise Invalid('checkpoint unadmitted information request')
            if q.op=='task/representation' and not RP.admitted(a,q,obj.tasks.memo,obj.information.offers):raise Invalid('checkpoint unadmitted representation request')
        policies=[q for q in (*obj.tasks.active,*obj.tasks.memo,*obj.tasks.unresolved) if q.op=='task/construction-policy']
        if (policies and not config.get('structural_self_optimization',True)) or len(policies)>SP.MAX_POLICIES:
            raise Invalid('checkpoint construction policy population')
        for q in policies:
            if (len(q.args)==10)!=config.get('construction_policy_economics',True):raise Invalid('checkpoint construction purchase mode')
            SP.parts(a,q,obj.tasks.memo)
        if len(policies)==2 and policies[0].args[3] is policies[1].args[3]:
            a0,a1=sorted(policies,key=lambda q:q.args[2].atom)
            if a0 not in obj.tasks.memo or a1.args[-1] is not obj.tasks.memo[a0]:raise Invalid('checkpoint construction policy chain')
        class_wire=None
        if equivalence.op=='evidence/equality-runtime':equivalence,class_wire=O.need(equivalence,'evidence/equality-runtime',2)
        obj.equivalence=EqualityGraph.restore(a,m,config['frontier_states'],equivalence)
        obj.class_matches=CM.Book.restore(a,m,class_wire,obj.tasks.memo)
        obj.aliases=AliasEvidence.restore(a,m,config['frontier_states'],aliases)
        episode=None
        if fragments.op=='strategy/episode-bundle':fragments,episode=O.need(fragments,'strategy/episode-bundle',2)
        obj.fragments=F.Book.restore(a,m,config['frontier_states'],fragments,obj.tasks,obj.agenda)
        obj.strategy_episode=SE.Book.restore(a,config.get('strategy_episode_width',0),episode,config,obj.tasks.memo)
        if obj.strategy_episode.report is not None or obj.strategy_episode.request is not None:
            prefix=obj.strategy_episode.report.args[0].args[1] if obj.strategy_episode.report is not None else obj.strategy_episode.request.args[1].args[1]
            if prefix.args[0] is not task or any(obj.tasks.memo.get(r.args[0]) is not r for r in prefix.args[6].args[1].args):
                raise Invalid('foreign episode prefix')
        if obj.strategy_episode.coordinator is not None:
            cj=obj.agenda.jobs.get(obj.strategy_episode.coordinator)
            if cj is None or cj.kind!='strategy-request' or cj.task is not root_task or cj.lane!='meta' or obj.meta_job is not None:
                raise Invalid('checkpoint strategy coordinator')
        all_strategy=[q for q in (*obj.tasks.active,*obj.tasks.memo,*obj.tasks.unresolved) if q.op in ST.KINDS]
        if all_strategy and (obj.strategy_episode.request is None or any(q.args[1] is not obj.strategy_episode.request.args[1] for q in all_strategy)):
            raise Invalid('foreign recursive strategy task')
        if any(q.op in ST.KINDS for q in obj.tasks.active) and obj.strategy_episode.coordinator is None:raise Invalid('unowned active strategy')
        obj.fail_scope={r.args[0]:a.value(r.args[1]) for r in fail_scope.args}
        if len(obj.fail_scope)!=len(fail_scope.args) or any(t not in obj.tasks.unresolved or type(row) is not tuple or len(row)!=2 or any(type(x) is not int or x<0 for x in row) for t,row in obj.fail_scope.items()):
            raise Invalid('bounded outcome scope')
        if obj.tasks.completed:raise Invalid('checkpoint contains undelivered completions')
        if obj.tasks.goal(root_task) is not root:raise Invalid('root proof binding')
        if set(obj.agenda.groups)!={t for t in obj.tasks.active if t.op in ('task/prove','task/return','task/support','task/policy','task/portfolio','task/build','task/service','task/repair','task/recursive-call','task/information','task/representation','task/synthesize','task/construction-policy',CT.KIND,*CF.KINDS,PF.KIND,*ST.KINDS)}:
            raise Invalid('checkpoint task/worklet groups mismatch')
        stats=a.value(statistics);obj.repair_attempted=stats['repair_attempted']
        if type(obj.repair_attempted) is not bool:raise Invalid('checkpoint repair flag')
        repair_tasks=[q for q in (*obj.tasks.active,*obj.tasks.memo,*obj.tasks.unresolved) if q.op=='task/repair']
        if len(repair_tasks)>1 or repair_tasks and not obj.repair_attempted:raise Invalid('checkpoint repair demand count')
        for q in repair_tasks:
            if TR.parts(a,None,q,obj.tasks.memo)[0] is not root_task:raise Invalid('checkpoint repair root')
            TR.verify_pool(a,None,q,obj.growth.pool)
        admitted={entry.args[0] for entry in obj.learn.entries}
        for j in obj.agenda.jobs.values():
            link=obj.tasks.links.get(j.key);need=None;extra_needs=[];goal=obj.tasks.goal(j.task)
            if j.kind=='edge':
                edge,k=O.need(j.state,'worklet/edge',2)
                rule,payload,needs=O.need(edge,'agenda/edge',3)
                if j.lane not in ('primitive','context','repair','choice','goal','compose','compose-revision','goal-revision') or rule.kind!='symbol' or rule.atom not in (*Q.HEADS,*C.CONTEXT_RULES,C.TRANSPORT_RULE) or payload.kind!='tuple' or needs.kind!='tuple' or type(k.atom) is not int or not 0<=k.atom<=len(needs.args):
                    raise Invalid('checkpoint inference continuation')
                if j.lane=='choice' and j.key not in obj.choices.offers:raise Invalid('unadmitted choice edge')
                if j.lane in ('goal','goal-revision') and j.key not in obj.goal_choices.offers:raise Invalid('unadmitted goal edge')
                if j.lane in ('compose','compose-revision') and j.key not in obj.composed_choices.offers:raise Invalid('unadmitted composed edge')
                if j.lane=='repair':
                    if j.task is not root_task or rule.atom!='exists-intro' or not repair_tasks or repair_tasks[0] not in obj.tasks.memo:
                        raise Invalid('checkpoint repair edge source')
                    result=obj.tasks.memo[repair_tasks[0]]
                    rows,=O.need(result.args[1],'result/repair-candidates',1)
                    if len(payload.args)!=1 or not any(row.args[2] is payload.args[0] for row in rows.args):
                        raise Invalid('checkpoint foreign repair candidate')
                for sub in needs.args:
                    if sub.op!='task/prove' or obj.tasks.context(sub) is not obj.tasks.context(j.task):
                        raise Invalid('foreign inference scope')
                if k.atom<len(needs.args):
                    need=needs.args[k.atom]
                    progress=obj.completion_for_edge(j,edge,k.atom,a)
                    if progress is not None:extra_needs.append(progress)
                if k.atom==0 and rule.atom=='exists-intro' and payload.args[0] in obj.growth.origins:extra_needs.append(obj.read_demand(j,obj.growth.origins[payload.args[0]],3))
            elif j.kind=='program':
                program,state,dep=O.need(j.state,'worklet/program',3)
                if j.lane!='learned' or program not in admitted:raise Invalid('checkpoint program origin')
                if state is not a.atom(None):
                    g,r,_,_=O.need(state,'search/continuation',4)
                    if g is not goal or r is not program:raise Invalid('checkpoint program continuation')
                if dep is not a.atom(None):
                    nextstate,_,child,_,_,_=O.need(dep,'search/dependency',6)
                    g,r,_,_=O.need(nextstate,'search/continuation',4)
                    if g is not goal or r is not program:raise Invalid('checkpoint program request')
                    need=obj.tasks.proof_task(child)
            elif j.kind=='recursive-demand':
                need,=O.need(j.state,'worklet/recursive-demand',1)
                if j.lane!='recursive' or need not in obj.recursive.offers or need.args[0] is not j.task:
                    raise Invalid('checkpoint recursive demand')
            elif j.kind=='recursive-call':
                _,entry=R.parts(a,j.task)
                inherited=entry in obj.recursive.inherited.values()
                fields=O.need(j.state,'worklet/recursive-call',4 if inherited else 3)
                state,dep,rows=fields[:3]
                if j.lane!='recursive' or j.task.op!='task/recursive-call' or rows.kind!='tuple' or len(rows.args)>8:
                    raise Invalid('checkpoint recursive worklet')
                if state is none:
                    if dep is not none or rows.args or inherited and fields[3] is not none:raise Invalid('checkpoint initial recursive call')
                    extra_needs.append(obj.read_demand(j,entry,2))
                else:
                    g,r,_,_=O.need(state,'search/continuation',4)
                    if g is not goal or r is not entry.args[1]:raise Invalid('checkpoint recursive continuation')
                    if any(obj.tasks.memo.get(row.args[0]) is not row for row in rows.args):raise Invalid('checkpoint recursive registers')
                    R.validate_prefix(a,j.task,state,dep,rows.args,obj.tasks.memo)
                    if inherited:R.verify_open_contract(a,j.task,fields[3],state,dep,rows.args)
                    if dep is not none:need=R.route(a,j.task,dep)
            elif j.kind=='portfolio-request':
                need,=O.need(j.state,'worklet/portfolio-request',1)
                if j.lane!='meta' or j.key is not obj.meta_job or j.task is not root_task or MP.parts(a,need)[0] is not root_task:
                    raise Invalid('checkpoint portfolio request')
            elif j.kind=='portfolio-trial':
                rows,=O.need(j.state,'worklet/portfolio-trial',1)
                if j.lane!='meta' or j.task.op!='task/portfolio' or obj.meta_job is None or j.status=='waiting' or rows.kind!='tuple' or len(rows.args)>1<<len(MP.parts(a,j.task)[4]):
                    raise Invalid('checkpoint portfolio trial')
                for i,r in enumerate(rows.args):MP.trial_parts(a,j.task,r,i)
            elif j.kind=='policy-request':
                need,=O.need(j.state,'worklet/policy-request',1)
                if j.lane!='meta' or j.key is not obj.meta_job or j.task is not root_task or M.parts(a,need)[0] is not root_task:
                    raise Invalid('checkpoint policy request')
                if need in obj.tasks.memo:
                    extra_needs.append(obj.read_demand(j,obj.tasks.memo[need].args[2],4))
            elif j.kind=='policy-trial':
                r0,r1=O.need(j.state,'worklet/policy-trial',2)
                if j.lane!='meta' or j.task.op!='task/policy' or obj.meta_job is None or j.status=='waiting':
                    raise Invalid('checkpoint policy trial')
                _,_,base,candidate,*_=M.parts(a,j.task)
                if r0 is not none:M.trial_parts(a,j.task,r0,base)
                if r1 is not none:
                    if r0 is none:raise Invalid('checkpoint trial order')
                    M.trial_parts(a,j.task,r1,candidate)
            elif j.kind=='information-profile' and j.task.op==PF.KIND:
                if j.lane!='information' or j.state is not a.call('worklet/population-profile') or j.status=='waiting':raise Invalid('checkpoint population profile worklet')
                PF.parts(a,a,j.task,obj.tasks.memo)
            elif j.kind=='information-profile' and j.task.op in CF.KINDS:
                if j.lane!='information' or j.state is not a.call('worklet/completion-profile') or j.status=='waiting':raise Invalid('checkpoint feedback profile worklet')
                CF.parts(a,a,j.task,obj.tasks.memo)
            elif j.kind=='information-profile':
                if j.lane!='information' or j.task not in obj.information.offers or j.state is not a.call('worklet/information-profile') or j.status=='waiting':
                    raise Invalid('checkpoint information profile')
            elif j.kind=='representation-profile':
                if j.lane!='information' or not RP.admitted(a,j.task,obj.tasks.memo,obj.information.offers) or j.state is not a.call('worklet/representation-profile') or j.status=='waiting':
                    raise Invalid('checkpoint representation profile')
            elif j.kind=='information-demand' and j.state.op=='worklet/population-collect':
                batch,rows=O.need(j.state,'worklet/population-collect',2)
                prior=tuple(o for o in obj.feedback_origins if o.args[0] is j.task)
                if j.lane!='information' or not config.get('population_feedback',False) or batch.kind!='tuple' or rows.kind!='tuple' or not 2<=len(batch.args)<=PF.MAX_BATCH or len(rows.args)>len(batch.args) or not any(prior[i:i+len(batch.args)]==batch.args for i in range(len(prior))):raise Invalid('checkpoint population batch')
                for o,r in zip(batch.args,rows.args):
                    if CT.checked(a,a,o.args[3],r,obj.tasks.memo).args[2] is not a.symbol('bounded'):raise Invalid('checkpoint population bounded source')
                need=batch.args[len(rows.args)].args[3] if len(rows.args)<len(batch.args) else PF.request(a,j.task,rows.args)
            elif j.kind=='information-demand' and j.state.op=='worklet/population-attempt':
                row,receipt=O.need(j.state,'worklet/population-attempt',2)
                if j.lane!='information' or row not in obj.population_launches or row.args[0].args[0] is not j.task:raise Invalid('checkpoint population attempt')
                q=row.args[3]
                if receipt is none:need=q
                else:
                    if CT.checked(a,a,q,receipt,obj.tasks.memo).args[2] is not a.symbol('complete'):raise Invalid('checkpoint population complete receipt')
                    need=CF.demand(a,j.task,q)
            elif j.kind=='information-demand' and j.state.op=='worklet/completion-feedback':
                o,source,info,rep,i=O.need(j.state,'worklet/completion-feedback',5)
                if j.lane!='information' or o not in obj.feedback_origins or o.args[0] is not j.task or type(i.atom) is not int or i.atom<0:raise Invalid('checkpoint feedback consumer')
                q=o.args[3]
                if source is none:
                    if info is not none or rep is not none or i.atom:raise Invalid('checkpoint initial feedback stage')
                    need=q
                else:
                    if CT.checked(a,a,q,source,obj.tasks.memo).args[2] is not a.symbol('bounded'):raise Invalid('checkpoint feedback source')
                    iq=CF.info_task(a,source)
                    if info is none:
                        if rep is not none or i.atom:raise Invalid('checkpoint feedback information stage')
                        need=iq
                    elif obj.tasks.memo.get(iq) is not info:raise Invalid('checkpoint feedback information result')
                    else:
                        rq=CF.rep_task(a,info)
                        if rep is none:
                            if i.atom:raise Invalid('checkpoint feedback representation stage')
                            need=rq
                        elif obj.tasks.memo.get(rq) is not rep:raise Invalid('checkpoint feedback representation result')
                        else:
                            plans=CF.alternatives(a,a,o,source,info,rep,obj.tasks.memo)
                            if i.atom>len(plans):raise Invalid('checkpoint feedback cursor')
                            if i.atom<len(plans):need=CF.demand(a,j.task,plans[i.atom])
            elif j.kind=='information-demand':
                q,r,plans,i,rows,rep,stage=O.need(j.state,'worklet/information-demand',7)
                if j.lane!='information' or q not in obj.information.offers or q.args[0] is not j.task or rows.kind!='tuple' or type(i.atom) is not int or i.atom<0:
                    raise Invalid('checkpoint information continuation')
                if r is none:
                    if plans is not none or i.atom or rows.args or rep is not none or stage is not none:raise Invalid('checkpoint initial information state')
                    need=q
                elif plans is none:
                    if obj.tasks.memo.get(q) is not r or i.atom or rows.args or rep is not none or stage is not none:raise Invalid('checkpoint representation request state')
                    if r.args[2].args[1].args:need=RP.task(a,r)
                    if need is None or need in obj.tasks.memo or need in obj.tasks.unresolved:
                        extra_needs.append(obj.read_demand(j,r,3))
                        if need in obj.tasks.memo:extra_needs.append(obj.read_demand(j,obj.tasks.memo[need],3))
                else:
                    if obj.tasks.memo.get(q) is not r:raise Invalid('checkpoint information result identity')
                    expected=I.plans(a,a,q,r.args[2])
                    if rep is not none:
                        if obj.tasks.memo.get(RP.task(a,r)) is not rep:raise Invalid('checkpoint representation result identity')
                        expected=RP.order_plans(a,a,rep,expected)
                    elif r.args[2].args[1].args and RP.task(a,r) in obj.tasks.memo:
                        raise Invalid('checkpoint omitted checked representation result')
                    if expected is not plans or i.atom>len(plans.args):raise Invalid('checkpoint information plan identity')
                    if i.atom==len(plans.args):
                        if rows.args or stage is not none:raise Invalid('checkpoint exhausted information plan')
                    else:
                        sup,reqs=plans.args[i.atom].args
                        if len(rows.args)>len(reqs.args):raise Invalid('checkpoint information cursor')
                        plan=plans.args[i.atom];enabled=config.get('structural_reasoning',True)
                        if not rows.args:extra_needs.append(obj.read_demand(j,plans,i.atom))
                        RB.requests(a,a,r,rep,plan,rows.args,obj.tasks.memo,enabled)
                        k=len(rows.args)
                        if k<len(reqs.args):
                            need=reqs.args[k]
                            if stage is not none:
                                d=RB.demand(a,a,r,rep,plan,k,obj.tasks.memo) if enabled else None
                                if d is None or not stage.args or stage.args[0] is not d:raise Invalid('checkpoint structural demand')
                                if stage.op=='reasoning/construct':
                                    O.need(stage,stage.op,1);need=d
                                elif stage.op=='reasoning/selected':
                                    _,receipt,proposed=O.need(stage,stage.op,3)
                                    if RB.chosen(a,d,receipt,obj.tasks.memo) is not proposed:raise Invalid('checkpoint structural selection')
                                    need=proposed
                                elif stage.op=='reasoning/fallback':
                                    _,reason=O.need(stage,stage.op,2)
                                    if reason.kind!='symbol' or reason.atom not in ('unresolved','cycle','cutoff'):raise Invalid('checkpoint structural fallback')
                                else:raise Invalid('checkpoint structural reasoning state')
                        elif stage is not none:raise Invalid('checkpoint completed debt stage')
            elif j.kind=='support':
                if j.lane!='support' or j.task.op!='task/support' or j.state is not a.call('worklet/support'):
                    raise Invalid('support worklet binding')
            elif j.kind=='cut':
                support,ret,stage=O.need(j.state,'worklet/cut',3)
                if j.lane!='cut' or j.task is not root_task or not obj.cut_attempted or type(stage.atom) is not bool:
                    raise Invalid('cut worklet binding')
                if S.parts(a,support)[0] is not j.task or C.claim_task(a,ret) is not j.task or ret.op!='task/return':
                    raise Invalid('foreign cut worklet')
                if stage.atom and support not in obj.tasks.memo:raise Invalid('cut missing support result')
                need=ret if stage.atom else support
            elif j.kind=='repair-build':
                if j.lane!='repair' or j.task.op!='task/repair' or j.state is not a.call('worklet/repair-build') or j.status=='waiting':raise Invalid('checkpoint repair construction')
                TR.parts(a,None,j.task,obj.tasks.memo)
            elif j.kind=='strategy-request':
                need,=O.need(j.state,'worklet/strategy-request',1)
                if j.lane!='meta' or j.key is not obj.strategy_episode.coordinator or j.task is not root_task or need is not obj.strategy_episode.request:
                    raise Invalid('checkpoint strategy request')
            elif j.kind=='strategy-node':
                rows,=O.need(j.state,'worklet/strategy-node',1)
                if j.lane!='meta' or j.task.op not in ST.KINDS or obj.strategy_episode.coordinator is None or rows.kind!='tuple':raise Invalid('checkpoint strategy node')
                if j.task.op==ST.KINDS[2]:
                    if rows.args or j.status=='waiting':raise Invalid('checkpoint strategy arm state')
                else:need=ST.next_request(a,j.task,rows.args,obj.tasks.memo)
            elif j.kind=='construction-policy':
                if not config.get('structural_self_optimization',True) or j.lane!='return' or j.task.op!='task/construction-policy' or j.status=='waiting':raise Invalid('checkpoint construction policy worklet')
                _,_,_,_,base,candidate,_=SP.parts(a,j.task,obj.tasks.memo)
                rows,=O.need(j.state,'worklet/construction-policy',1)
                if rows.kind!='tuple' or len(rows.args)>2:raise Invalid('checkpoint construction policy rows')
                obj.tasks.restore_construction_policy_arms(j.task,rows.args)
            elif j.kind=='synthesis':
                if j.lane!='return' or j.task.op!='task/synthesize':raise Invalid('checkpoint synthesis worklet')
                if j.state.op=='worklet/synthesis-policy':
                    need,=O.need(j.state,j.state.op,1)
                    if not config.get('structural_self_optimization',True) or not SP.allowed_parent(a,j.task,need,obj.tasks.memo):raise Invalid('checkpoint construction policy demand')
                else:
                    if j.state.op=='worklet/synthesis-frontier' and not config.get('structural_self_optimization',True):raise Invalid('checkpoint construction policy disabled')
                    d=GC.restore_state(a,j.task,j.state,obj.tasks.memo)
                    if d is not None:need=GC.invocation(a,j.task,d)
            elif j.kind=='build' and j.task.op==CT.KIND:
                if j.lane!='return' or not config.get('unified_completion',False):raise Invalid('checkpoint completion worklet')
                rows,=O.need(j.state,'worklet/completion',1)
                if rows.kind!='tuple':raise Invalid('checkpoint completion registers')
                need=CT.next_request(a,None,j.task,rows.args,obj.tasks.memo)
            elif j.kind=='build':
                if j.lane!='return' or j.task.op not in ('task/build','task/service'):raise Invalid('checkpoint construction worklet')
                if j.state.op=='worklet/service-contract':
                    offer,rows=O.need(j.state,'worklet/service-contract',2)
                    if rows.kind!='tuple':raise Invalid('checkpoint service registers')
                    q=obj.services.admit(j.task,offer)
                    DB.prefix(a,None,j.task,rows.args,obj.tasks.memo)
                    DB.prefix(a,None,q,rows.args,obj.tasks.memo)
                    if j.status=='waiting':need=obj.services.next_request(j.task,offer,rows.args,obj.tasks.memo)
                else:
                    rows,=O.need(j.state,'worklet/build',1)
                    if rows.kind!='tuple':raise Invalid('checkpoint construction registers')
                    need=DB.next_request(a,None,j.task,rows.args,obj.tasks.memo)
            elif j.kind=='return':
                if j.lane!='return' or j.task.op!='task/return':raise Invalid('return worklet binding')
                if j.state.op=='worklet/return-synthesis':
                    if not config.get('construction_search',False):raise Invalid('checkpoint construction experiment disabled')
                    need,=O.need(j.state,'worklet/return-synthesis',1)
                    if need is not GC.return_demand(a,j.task):raise Invalid('checkpoint synthesis return demand')
                    if j.status=='waiting' and (link!=(j.task,j.waiting) or (need is not j.waiting and SH.route(a,obj.handoff_demand(j,need),obj.tasks)[0] is not j.waiting)):raise Invalid('checkpoint synthesis return link')
                    if j.status!='waiting' and link is not None:raise Invalid('unblocked synthesis return link')
                    continue
                if j.state.op=='worklet/return-build':
                    need,=O.need(j.state,'worklet/return-build',1)
                    if need is not DB.return_plan(a,j.task):raise Invalid('checkpoint return construction')
                    if j.status=='waiting' and (link!=(j.task,j.waiting) or (need is not j.waiting and SH.route(a,obj.handoff_demand(j,need),obj.tasks)[0] is not j.waiting)):raise Invalid('checkpoint return construction link')
                    if j.status!='waiting' and link is not None:raise Invalid('unblocked return construction link')
                    continue
                first,second=O.need(j.state,'worklet/return',2);lift=j.task.args[1];none=a.atom(None)
                if first is none:
                    if second is not none:raise Invalid('orphan return request')
                    need=lift
                else:
                    if obj.tasks.memo.get(lift) is not first or C.return_request(a,j.task,first) is not second:
                        raise Invalid('checkpoint foreign return')
                    need=second
            elif j.kind=='producer' and j.lane in ('compose','compose-revision'):
                space,i=O.need(j.state,'worklet/composed-choice',2)
                if j.lane!=CO.space_lane(space) or not obj.composed_choices.valid_space(j.task,space) or type(i.atom) is not int or not 0<=i.atom<=len(space.args[3].args):raise Invalid('foreign composition producer')
                if i.atom<len(space.args[3].args):need=obj.composed_choices.plan_at(space,i.atom).args[1]
            elif j.kind=='producer' and j.lane=='repair':
                q,r,i=O.need(j.state,'worklet/repair',3)
                if j.task is not root_task or not obj.repair_attempted or TR.parts(a,None,q,obj.tasks.memo)[0] is not j.task or type(i.atom) is not int or i.atom<0:
                    raise Invalid('checkpoint typed repair producer')
                TR.verify_pool(a,None,q,obj.growth.pool)
                if r is none:
                    if i.atom!=0:raise Invalid('checkpoint repair cursor without result')
                    need=q
                else:
                    if obj.tasks.memo.get(q) is not r:raise Invalid('checkpoint repair result')
                    rows,=O.need(r.args[1],'result/repair-candidates',1)
                    if i.atom>len(rows.args):raise Invalid('checkpoint repair cursor')
            else:
                if j.status=='waiting' and j.lane!='cold-search':raise Invalid('producer cannot await proof')
                if j.lane=='primitive':
                    rs,st=O.need(j.state,'worklet/primitive',2)
                    cursor,wcursor,specific,fallback=a.value(st)
                    if rs.kind!='tuple' or type(cursor) is not int or not 0<=cursor<=len(rs.args) or type(wcursor) is not int or wcursor<0 or type(specific) is not bool or type(fallback) is not bool:
                        raise Invalid('checkpoint primitive producer')
                elif j.lane=='cold-search':
                    if not config.get('cold_acquisition',False) or j.task is not root_task:
                        raise Invalid('checkpoint cold acquisition task')
                    delivery=j.state.op=='worklet/cold-deliver'
                    fields=O.need(j.state,'worklet/cold-deliver') if delivery else (j.state,None)
                    if len(fields) not in (2,3):raise Invalid('checkpoint cold delivery shape')
                    search,k=fields[:2]
                    space=obj.goal_choices.demands.get(j.task)
                    if space is None or obj.proof_plans(j.task).args:
                        raise Invalid('checkpoint cold acquisition origin')
                    compose=config.get('cold_composition',False) and CC.eligible(space)
                    if compose:
                        controller=fields[2] if delivery and len(fields)==3 else j.state
                        inner=CC.validate(a,m,space,controller,config.get('cold_policy',True),config.get('cold_purchase',False))
                        if delivery and (inner is not search or not obj.goal_choices.valid_space(j.task,inner.args[0])):
                            raise Invalid('checkpoint cold composition delivery origin')
                        active=inner.args[4]
                    else:
                        if len(fields)!=2:raise Invalid('checkpoint unexpected cold composition')
                        active=CR.validate(a,m,space,search,config.get('cold_policy',True))
                    if delivery:
                        _,needs,_,_=O.need(active,'cold/winner',4)
                        if type(k.atom) is not int or not 0<=k.atom<=len(needs.args) or any(q not in obj.tasks.memo for q in needs.args[:k.atom]):
                            raise Invalid('checkpoint cold delivery cursor')
                        if k.atom<len(needs.args):need=needs.args[k.atom]
                    elif active.op=='cold/winner' or j.status=='waiting':
                        raise Invalid('checkpoint cold search state')
                elif j.lane=='cold-return':
                    if not config.get('cold_acquisition',False) or j.status=='waiting':raise Invalid('checkpoint cold return mode')
                    owner,search,k=O.need(j.state,'worklet/cold-return',3)
                    caller=obj.agenda.jobs.get(owner)
                    if caller is None or caller.lane!='cold-search' or caller.task is not root_task or (caller.state.op!='worklet/cold-deliver' or caller.state.args[:2]!=(search,k)) or obj.tasks.links.get(owner)!=(root_task,j.task):
                        raise Invalid('checkpoint cold return origin')
                    _,needs,proofs,_=CR.winner_parts(a,search)
                    if type(k.atom) is not int or not 0<=k.atom<len(needs.args) or needs.args[k.atom] is not j.task:
                        raise Invalid('checkpoint cold return binding')
                    C.replay(a,m,j.task,proofs.args[k.atom])
                elif j.lane=='occurrence-search':
                    if not config.get('occurrence_interfaces',False) or j.task is not root_task:raise Invalid('checkpoint occurrence task')
                    OI.validate(a,m,j.task,obj.choices.inherited,j.state,config.get('occurrence_counts',False),config.get('hypergraph_interfaces',False),config.get('hypergraph_batch',False),config.get('hypergraph_programs',False),config.get('hypergraph_proof_reuse',False),config.get('hypergraph_composition',False),config.get('hypergraph_subprogram_reuse',False),config.get('hypergraph_economics',False),config.get('hypergraph_economic_feedback',False),config.get('hypergraph_capabilities',False),config.get('capability_composition',False),config.get('parameterized_interfaces',False),config.get('parameterized_proof_composition',False),config.get('structural_views',False),config.get('learned_views',False))
                elif j.lane=='cut-transfer':
                    if not config.get('cut_interfaces',False) or j.task is not root_task:raise Invalid('checkpoint cut transfer task')
                    CI.validate(a,m,j.task,obj.choices.inherited,j.state,config.get('cut_wide',False))
                elif j.lane=='graph-transfer':
                    if not config.get('graph_interfaces',False) or j.task is not root_task:raise Invalid('checkpoint graph transfer task')
                    GI.validate(a,m,j.task,obj.choices.inherited,j.state)
                elif j.lane=='proof-transfer':
                    if not config.get('proof_transfer',False) or j.task is not root_task:raise Invalid('checkpoint proof transfer task')
                    if config.get('hypothesis_program',False):
                        HR.validate(a,m,j.task,obj.choices.inherited,obj.proof_plans(j.task),j.state,config.get('hypothesis_policy',False))
                    else:
                        ps,i=O.need(j.state,'worklet/proof-transfer',2)
                        if ps is not obj.proof_plans(j.task) or not ps.args or type(i.atom) is not int or not 0<=i.atom<=len(ps.args):raise Invalid('checkpoint proof transfer producer')
                elif j.lane in ('goal','goal-revision'):
                    space,i=O.need(j.state,'worklet/goal-choice',2)
                    if not obj.goal_choices.valid_space(j.task,space) or j.lane!=('goal-revision' if GD.is_revision(space.args[1]) else 'goal') or type(i.atom) is not int or not 0<=i.atom<=len(space.args[2].args):raise Invalid('checkpoint goal producer')
                elif j.lane=='context':
                    space=obj.contexts.get(obj.tasks.context(j.task))
                    if space is None:raise Invalid('context producer checkpoint scope')
                    if j.state.op=='worklet/context-class-match':
                        offer,=O.need(j.state,'worklet/context-class-match',1)
                        obj.class_matches.admitted(j.task,offer,obj.tasks.memo)
                    else:
                        i,=O.need(j.state,'worklet/context',1)
                        if type(i.atom) is not int or not 0<=i.atom<=len(space.index.get(goal,())):
                            raise Invalid('context producer checkpoint')
                else:
                    plans,i=O.need(j.state,'worklet/library',2)
                    if type(i.atom) is not int or i.atom<0 or (plans is not a.atom(None) and (plans.kind!='tuple' or i.atom>len(plans.args) or any(r not in admitted for r in plans.args))):
                        raise Invalid('checkpoint library producer')
            if j.status=='waiting':
                if link!=(j.task,j.waiting) or (need is not j.waiting and j.waiting not in tuple(SH.route(a,q,obj.tasks)[0] for q in extra_needs) and SH.route(a,obj.handoff_demand(j,need),obj.tasks)[0] is not j.waiting):raise Invalid('checkpoint worklet dependency mismatch')
            elif link is not None:raise Invalid('unblocked worklet has task link')
        if any(k not in obj.agenda.jobs for k in obj.tasks.links):raise Invalid('foreign task link')
        d=a.value(statistics)
        obj.expansions=d['expansions'];obj.attempts=d['attempts'];obj.rejected=d['rejected']
        obj.depth_limits=d['depth_limits'];obj.duplicates=d['duplicates'];obj.memo_hits=d['memo_hits']
        obj.learned_hits=d['learned_hits'];obj.learned_rejected=d['learned_rejected'];obj.solved=d['solved']
        obj.failed_count=d['failed_count'];obj.pending_hits=d['shared_pending_hits']
        obj.status=d['status'];obj.certificate=None if cert is a.atom(None) else cert;obj.active=None
        if obj.status not in ('searching','certificate_candidate','evidence_candidate','unresolved'):raise Invalid('unresumable status')
        a.restore_cache(cache,config.get('structural_representation_optimization',True));return obj

    def stats(self):
        out=dict(expansions=self.expansions,attempts=self.attempts,rejected=self.rejected,depth_limits=self.depth_limits,
            duplicates=self.duplicates,memo_hits=self.memo_hits,learned_hits=self.learned_hits,learned_rejected=self.learned_rejected,
            solved=self.solved,failed_count=self.failed_count,grammar_layers=self.grammar_layers,status=self.status,
            frontier=len(self.agenda.groups),retained_obligation_states=self.tasks.count(),
            B_tasks_active=len(self.tasks.active),B_tasks_checked=len(self.tasks.memo),B_tasks_unresolved=len(self.tasks.unresolved),
            worklets_active=len(self.agenda.jobs),worklets_created=self.agenda.created,worklets_suspended=self.agenda.suspended,
            worklets_resumed=self.agenda.resumed,worklets_cancelled=self.agenda.cancelled,worklets_throttled=self.agenda.throttled,
            peak_worklets=self.agenda.peak,shared_pending_hits=self.pending_hits,
            worklet_evidence_retained=len(self.agenda.evidence),worklet_evidence_dropped=self.agenda.evidence_dropped,
            context_spaces=len(self.contexts),context_candidates=sum(len(x.edges) for x in self.contexts.values()),
            observed_inference_edges=len(self.frontier.edges),dropped_inference_edges=self.frontier.dropped,
            equality_aliases=len(self.equivalence.nodes),equality_union_edges=len(self.equivalence.edges),
            recursive_definitions=len(self.recursive.entries),recursive_offers=len(self.recursive.offers),recursive_reuses=len(self.recursive.successes),recursive_failures=len(self.recursive.failures),
            derived_library_size=len(self.learn.entries),grammar_definitions=len(self.growth.defs) if self.growth else 0,
            grammar_invocations=sum(self.growth.used.values()) if self.growth else 0,
            grammar_trial_records=len(self.growth.trials) if self.growth else 0,
            grammar_named_probe_records=len(self.growth.use_evidence) if self.growth else 0,
            alias_prefix_records=len(self.aliases.rows),alias_deferrals=len(self.aliases.deferred),
            repair_attempted=self.repair_attempted,meta_attempted=self.meta_attempted,meta_policy_active=bool(self.meta_lease),meta_lease_remaining=self.meta_lease,
            task_fragment_names=len(self.fragments.names),task_fragment_probes=sum(len(v) for v in self.fragments.probes.values()),
            task_fragment_closed=len(self.fragments.closed))
        if self.composed_choices.enabled:
            out.update(composition_demands=len(self.composed_choices.demands),composition_offers=len(self.composed_choices.offers),composition_uses=len(self.composed_choices.used))
        if self.config.get('population_feedback',False):
            out.update(population_profiles=sum(q.op==PF.KIND for q in self.tasks.memo),population_launches=len(self.population_launches))
        if self.config.get('completion_feedback',False):
            out.update(completion_feedback_origins=len(self.feedback_origins),completion_feedback_information=sum(q.op==CF.INFO for q in self.tasks.memo),completion_feedback_representation=sum(q.op==CF.REP for q in self.tasks.memo))
        if self.composed_choices.revision:
            out.update(composition_revisions=len(self.composed_choices.revisions),revised_composition_offers=sum(o.args[4].op=='compose/revised-index' for o in self.composed_choices.offers.values()),revised_composition_uses=sum(u.args[0].args[4].op=='compose/revised-index' for u in self.composed_choices.used.values()))
        if self.goal_choices.enabled:
            out.update(goal_construction_demands=len(self.goal_choices.demands),goal_construction_offers=len(self.goal_choices.offers),goal_construction_uses=len(self.goal_choices.used),goal_construction_blocked=len(self.goal_choices.blocked))
        if self.choices.enabled:
            out.update(construction_examples=len(self.choices.examples),construction_definitions=len(self.choices.entries),construction_offers=len(self.choices.offers),construction_uses=len(self.choices.used),construction_retired=len(self.choices.retired))
        if self.class_matches.has_state():
            out.update(scoped_equality_links=len(self.class_matches.sources),scoped_equality_scopes=len(self.class_matches.graphs),class_match_offers=len(self.class_matches.offers),class_match_uses=len(self.class_matches.uses),class_match_retired=len(self.class_matches.retired))
        if self.services.has_state():
            out.update(service_examples=len(self.services.examples),service_contracts=len(self.services.entries),service_offers=len(self.services.offers),service_uses=len(self.services.uses),service_refusals=len(self.services.refusals))
        if self.interfaces.sources:
            out.update(interface_sources=len(self.interfaces.sources),interface_uses=len(self.interfaces.uses))
        if self.information.pending or self.information.attempted:
            out.update(information_attempts=len(self.information.attempted),information_offers=len(self.information.offers),information_reports=sum(q.op=='task/information' for q in self.tasks.memo),representation_reports=sum(q.op=='task/representation' for q in self.tasks.memo))
        return out
