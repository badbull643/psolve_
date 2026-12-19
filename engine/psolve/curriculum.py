"""V131/132/175 curriculum: endogenous checked sources, real paired runs.

A session is a data-only B plan with fresh per-branch arenas. No historic
catalogue or answer input. All branch work is charged to one outer meter.
Source receipts are not proof memo entries in a later branch.
"""
from collections import Counter
from . import base_objects as O,base_engine as B,mission as M,scoped_proof as C,proof_rules as Q
from . import discovery as D,program_learning as L,induce_core as I,definition_growth as G,construction_learning as CL,durable_fragments as DF
from . import meta_policy as MP,task_composition as F,acquisition_evidence as AE,selective_activation as SA,meta_economics as EC,recursive_programs as R
from .structural_runtime import RuntimeArena
from .program_kernel import Invalid
from .residual_unified import Stop

SCHEMA='psolver-v212-curriculum'
ROLES=('train','validate','transfer')
MAX_TASKS=16


class LocalStop(Stop):pass
class OuterStop(Stop):pass


class OuterArenaMeter:
    def __init__(self,outer):self.outer=outer
    def pay(self,k,n=1):
        try:self.outer.pay(k,n)
        except Stop as exc:raise OuterStop(str(exc)) from exc


class BranchMeter:
    def __init__(self,outer,cap):
        self.outer,self.cap=outer,cap;self.deadline=outer.deadline
        self.paid=0;self.count=Counter()
    def pay(self,k,n=1):
        if n<0:raise Invalid('negative branch work')
        if self.paid+n>self.cap:raise LocalStop('curriculum branch paid cap')
        try:self.outer.pay('curriculum_branch_'+k,n)
        except Stop as exc:raise OuterStop(str(exc)) from exc
        self.paid+=n;self.count[k]+=n


def global_stop(exc):
    # Meta trial meters can wrap an interruption from this branch.
    while exc is not None:
        if isinstance(exc,OuterStop):return True
        exc=exc.__cause__
    return False


def plan(a,data):
    from .worker import claimable
    if type(data) is not dict or set(data)!= {'schema','tasks','branch_paid_cap','branch_steps'} or data['schema']!=SCHEMA:
        raise Invalid('literal curriculum plan')
    tasks=data['tasks'];cap=data['branch_paid_cap'];steps=data['branch_steps']
    if type(tasks) is not list or not 3<=len(tasks)<=MAX_TASKS or type(cap) is not int or cap<1 or type(steps) is not int or not 1<=steps<=10000:
        raise Invalid('curriculum plan bounds')
    rows=[];seen=set();last=-1;roles=set()
    for row in tasks:
        if type(row) is not dict or set(row)!= {'role','mission'} or row['role'] not in ROLES:raise Invalid('curriculum task schema')
        role=row['role'];idx=ROLES.index(role)
        if idx<last:raise Invalid('curriculum partitions out of order')
        last=idx;roles.add(role)
        d=M.normalize(row['mission'])
        if d['kind']!='evaluate':raise Invalid('curriculum requires closed claim')
        t=B.mission_task(a,d);g,p=O.need(t,'task/evaluate',2)
        q=C.task(a,B.freeze_params(a,g,a.value(p)))
        if not claimable(q.args[0]) or q in seen:raise Invalid('overlapping or outside-format curriculum task')
        seen.add(q);rows.append(a.call('session/assignment',a.symbol(role),q,a.symbol('train' if role=='train' else 'pair'),a.atom(None)))
    if roles!=set(ROLES):raise Invalid('missing curriculum partition')
    return a.call('session/plan',a.seq(*rows),a.atom(cap),a.atom(steps))


def empty_catalogue(a):
    empty=a.seq()
    return a.call('session/catalogue',a.call('library/program-state',empty,empty,empty,empty,a.atom(0),empty),
                  a.call('session/grammar',empty,empty,empty),empty,a.atom(None))


def program_key(learn,p,key):
    a=learn.a;g,r,path,cs=learn.control(p)
    fields=[a.symbol(g.op),r,path,a.atom(len(cs.args))]
    if len(key.args)==9:
        i=key.args[4].atom
        if type(i) is not int or not 0<=i<min(len(cs.args),2):raise Invalid('origin cut position')
        cg,cr,cp,cc=learn.control(cs.args[i]);fields.extend((a.atom(i),a.symbol(cg.op),cr,cp,a.atom(len(cc.args))))
    elif len(key.args)==4:i=None
    else:raise Invalid('origin key shape')
    if key is not a.seq(*fields):raise Invalid('origin key mismatch')
    return i


def grammar_parts(a,grammar):
    fields=O.need(grammar,'session/grammar')
    if len(fields) not in (3,4):raise Invalid('grammar catalogue shape')
    choices=fields[3] if len(fields)==4 else CL.empty(a)
    CL.catalogue_parts(choices)
    return (*fields[:3],choices)

def choice_catalogue(a,cat):return grammar_parts(a,cat.args[1])[3]

def proof_sources(a,program_state,grammar_state,recursive=None):
    entries,examples,stats,keys,vid,portfolios=O.need(program_state,'library/program-state',6)
    origins,gexamples,acquisitions,choices=grammar_parts(a,grammar_state)
    out={}
    for entry in entries.args:
        r,e0,e1,key=O.need(entry,'definition/program-origin',4)
        for ep in (e0,e1):out[O.need(ep,'trace/episode',3)[2]]=None
    for row in examples.args:
        if row.kind!='tuple' or len(row.args)!=2:raise Invalid('program example shape')
        out[row.args[1]]=None
    for origin in origins.args:
        name,body,n,e0,e1=O.need(origin,'definition/grammar-origin-v212',5)
        for ep in (e0,e1):out[O.need(ep,'grammar/example',3)[0]]=None
    for row in gexamples.args:
        if row.kind!='tuple' or len(row.args)!=2:raise Invalid('grammar example shape')
        out[O.need(row.args[1],'grammar/example',3)[0]]=None
    for p in CL.catalogue_parts(choices)[0]:out[p]=None
    if recursive is not None:
        if len(recursive.args[0].args)>R.MAX_NAMES:raise Invalid('recursive publication cap')
        for row in recursive.args[0].args:
            if row.kind!='tuple' or len(row.args)!=2:raise Invalid('recursive publication row')
            k,e=row.args
            for r in R.entry_parts(a,e)[3].args:
                out[O.need(r,'task/result',3)[2]]=None
    return tuple(out)


def recursive_rows(cat):
    recursive=AE.catalogue_parts(cat)[4]
    return None if recursive is None else recursive.args[0]


def check_inherited(a,en,rows):
    if rows is None:
        if en.recursive.inherited:raise Invalid('unearned recursive inheritance')
    elif en.recursive.inherited_rows() is not rows:
        raise Invalid('recursive inheritance differs from verified publication')


def sanitized_program(a,learn):
    # Carry exact immutable origins and source examples, not task-specific
    # portfolio success counts or mutable dispatch/continuation objects.
    return a.call('library/program-state',a.seq(*learn.entries),
        a.seq(*(a.seq(k,v) for k,v in learn.examples.items())),
        a.seq(*(a.seq(r.args[0].args[0],a.atom(0),a.atom(0),a.datum(())) for r in learn.entries)),
        a.seq(*(r.args[3] for r in learn.entries)),a.atom(0),a.seq())


def verify_catalogue(a,m,cat,engine,prior_regions=None):
    ps,gs,receipts,policy,recursive=AE.catalogue_parts(cat)
    entries,examples,stats,keys,vid,portfolios=O.need(ps,'library/program-state',6)
    origins,gexamples,acquisitions,choices=grammar_parts(a,gs)
    if any(x.kind!='tuple' for x in (entries,examples,stats,keys,portfolios,origins,gexamples,acquisitions,receipts)):
        raise Invalid('catalogue containers')
    if len(entries.args)>engine.config['library_cap'] or len(examples.args)>4*engine.config['library_cap'] or len(origins.args)>24 or len(gexamples.args)>96:
        raise Invalid('catalogue cap')
    learned=L.Programs.restore(a,m,engine.config['library_cap'],ps)
    if ps is not sanitized_program(a,learned):raise Invalid('catalogue carries task-specific program state')
    required=proof_sources(a,ps,gs,recursive);source={}
    for row in receipts.args:
        p,owner,ordinal=O.need(row,'session/source-receipt',3)
        O.need(p,'proof/step',4);O.need(owner,'task/prove',2)
        if owner.args[1] is not C.empty(a) or type(ordinal.atom) is not int or ordinal.atom<0 or p in source:raise Invalid('foreign source receipt')
        source[p]=row
    if set(required)!=set(source):raise Invalid('catalogue proof provenance mismatch')
    # Each exact source receipt is checked at its original empty-context
    # claim, now or at prior verified publication; never a task memo result.
    def hit(kind,row):return prior_regions is not None and prior_regions.hit(kind,row)
    C.replay_bundle(a,m,tuple((C.task(a,p.args[0]),p) for p in required if not hit('source',source[p])))
    for row in examples.args:
        k,p=row.args
        if not hit('program_example',row):program_key(learned,p,k)
    for entry in learned.entries:
        if hit('program_origin',entry):continue
        r,e0,e1,key=entry.args;p0=e0.args[2];p1=e1.args[2]
        if p0 is p1:raise Invalid('duplicate learned source')
        i=program_key(learned,p0,key);program_key(learned,p1,key)
        old,c0=learned.cut(p0,i);new,c1=learned.cut(p1,i)
        if old is not e0 or new is not e1 or c0!=c1:raise Invalid('source trace differs from receipt')
        try:
            if I.Infer(a,(e0.args,e1.args),c0).rule() is not r:raise Invalid('foreign induced capability')
            for ep in (e0,e1):I.rehearse(a,r,ep.args)
        except (I.CannotInduce,AssertionError) as exc:raise Invalid('unrehearsable source capability') from exc
    if recursive is not None:
        # Re-induce/rehearse the explicit checked local B contract, without
        # admitting the source proofs into the live task graph.
        R.Book.from_transfer(a,m,recursive.args[0])
    growth=engine.growth;defs={};acq={};ex={}
    for row in origins.args:
        name,body,n,e0,e1=O.need(row,'definition/grammar-origin-v212',5);body=a.value(body)
        if type(n.atom) is not int or n.atom<1:raise Invalid('grammar origin arity')
        if not hit('grammar_origin',row):growth.validate_origin_shape(body,n.atom,e0,e1)
        types=('N',)*n.atom
        if G.infer(body,types,{})!='N' or name.atom!=G.name_of(types,'N',body) or name.atom in defs:raise Invalid('foreign grammar origin')
        defs[name.atom]=dict(inputs=types,output='N',body=G.expanded(body,{}))
    for row in gexamples.args:
        k,ep=row.args;p,t=growth.example_parts(ep)
        if k in ex or not hit('grammar_example',row) and k is not a.datum(G.syntactic_shape(t,m)):raise Invalid('foreign grammar example')
        ex[k]=ep
    for row in acquisitions.args:
        origin,paid=O.need(row,'evidence/grammar-acquisition',2)
        name=origin.args[0].atom
        if origin not in origins.args or name in acq or type(paid.atom) is not int or paid.atom<0:raise Invalid('foreign grammar acquisition')
        acq[name]=row
    if set(acq)!=set(defs):raise Invalid('missing grammar acquisition')
    if choices is not CL.empty(a):
        if not engine.choices.enabled:raise Invalid('construction catalogue disabled')
        CL.verify_catalogue(a,m,choices,engine.config['library_cap'])
    chosen=None
    if policy is not a.atom(None):
        owner,selection=O.need(policy,'session/policy-origin',2)
        t=selection.args[0];root,snap,base,candidate,*_=MP.parts(a,t)
        if not hit('policy_origin',policy):
            MP.binding(a,t,selection)
            if MP.report(a,m,t,selection.args[1],selection.args[2]) is not selection:raise Invalid('unreplayable policy origin')
        if owner is not root or selection.args[3] is not candidate:raise Invalid('foreign transferred policy')
        chosen=candidate
    return learned,defs,ex,acq,chosen


def install(a,m,cat,en):
    learned,defs,examples,acq,chosen=verify_catalogue(a,m,cat,en)
    check_inherited(a,en,recursive_rows(cat))
    if en.choices.inherited is not choice_catalogue(a,cat):raise Invalid('foreign construction activation')
    return activate(a,en,cat.args[1],learned,defs,examples,acq,chosen)

def activate(a,en,grammar,learned,defs,examples,acq,chosen):
    if en.learn.entries or en.growth.defs or en.tasks.memo:raise Invalid('nonfresh transfer branch')
    en.learn=learned;g=en.growth
    g.provenance=list(grammar.args[0].args);g.examples=examples;g.acquisitions=acq;g.defs=defs
    for name,item in defs.items():
        g.ops[name]=len(item['inputs']);g.used[name]=0;g.add_jobs(name)
    en.agenda.groups[en.root_task].revision=en.revision()
    return chosen


def install_checked_projection(a,m,projection,en):
    # Only the session's exact Book lookup authorizes this projection;
    # every rule is still admitted to fresh local dispatch.
    ps,gs,chosen,recursive=AE.activation_parts(projection)
    check_inherited(a,en,None if recursive is None else recursive.args[0])
    learned=L.Programs.restore(a,m,en.config['library_cap'],ps)
    origins,examples,acquisitions,choices=grammar_parts(a,gs)
    if en.choices.inherited is not choices:raise Invalid('foreign construction projection')
    defs={}
    for row in origins.args:
        name,body,n,_,_=O.need(row,'definition/grammar-origin-v212',5)
        body=a.value(body);types=('N',)*n.atom
        if G.infer(body,types,{})!='N' or name.atom!=G.name_of(types,'N',body):raise Invalid('foreign activation grammar')
        defs[name.atom]=dict(inputs=types,output='N',body=G.expanded(body,{}))
    return activate(a,en,gs,learned,defs,dict(r.args for r in examples.args),
                    {r.args[0].args[0].atom:r for r in acquisitions.args},
                    None if chosen is a.atom(None) else chosen)


def publish(a,m,en,prior,ordinal,prior_regions=None):
    if prior_regions is not None and prior_regions.cat is not prior:raise Invalid('foreign acquisition provenance index')
    check_inherited(a,en,recursive_rows(prior))
    recursive=None
    if en.recursive.entries:
        carried=en.recursive.transferable()
        if len(carried.args)>R.MAX_NAMES:raise Invalid('recursive publication cap')
        # New recursive names must be acquired in this branch. A valid
        # mathematical proof alone is not a source-episode receipt.
        for k,e in en.recursive.entries.items():
            if k in en.recursive.inherited:continue
            for record in R.entry_parts(a,e)[3].args:
                if en.tasks.memo.get(record.args[0]) is not record:raise Invalid('unobserved recursive source cannot transfer')
        recursive=a.call('session/recursive',carried)
    ps=sanitized_program(a,en.learn)
    choices=en.choices.catalogue()
    if en.choices.inherited is not choice_catalogue(a,prior):raise Invalid('foreign construction publication lineage')
    gs=a.call('session/grammar',a.seq(*en.growth.provenance),a.seq(*(a.seq(k,v) for k,v in en.growth.examples.items())),a.seq(*en.growth.acquisitions.values()),*((choices,) if choices is not CL.empty(a) else ()))
    known={r.args[0]:r for r in prior.args[2].args};receipts=[]
    actual={r.args[2] for q,r in en.tasks.memo.items() if q.op=='task/prove' and r.args[2].op=='proof/step'}
    if en.status=='certificate_candidate' and en.certificate.op=='proof/step':actual.add(en.certificate)
    for p in proof_sources(a,ps,gs,recursive):
        m.pay('curriculum_origin_lookup')
        if p in known:receipts.append(known[p])
        elif p in actual:receipts.append(a.call('session/source-receipt',p,en.root_task,a.atom(ordinal)))
        else:raise Invalid('unobserved source proof cannot transfer')
    policy=prior.args[3]
    if en.meta_selection is not None and en.meta_used and not en.meta_lease:
        t=en.meta_selection.args[0]
        if en.meta_selection.args[3] is not MP.parts(a,t)[2]:
            if en.tasks.memo[t].args[2] is not en.meta_selection:raise Invalid('unbound policy origin')
            policy=a.call('session/policy-origin',en.root_task,en.meta_selection)
    cat=a.call('session/catalogue',ps,gs,a.seq(*receipts),policy,*((recursive,) if recursive is not None else ()))
    verify_catalogue(a,m,cat,en,prior_regions)
    return cat


def edge_parts(a,m,edge):
    owner,rule,payload,needs=O.need(edge,edge.op,4)
    if edge.op=='evidence/inference':owner=C.task(a,owner);ns=tuple(C.task(a,n) for n in needs.args)
    elif edge.op=='evidence/inference-scoped':ns=needs.args
    else:raise Invalid('foreign practice edge')
    if C.checked_premises(a,m,owner,rule.atom,payload.args)!=ns:raise Invalid('practice edge not checked')
    return owner,ns


def practice_parts(a,m,origin):
    root,edge,n,outcome,path=O.need(origin,'session/practice-origin',5)
    O.need(root,'task/prove',2);O.need(n,'task/prove',2)
    if path.kind!='tuple' or not path.args or path.args[-1] is not edge or n is root or n.args[1] is not C.empty(a) or outcome.kind!='atom' or type(outcome.atom) is not str:
        raise Invalid('practice source binding')
    expected=root
    for i,e in enumerate(path.args):
        owner,needs=edge_parts(a,m,e)
        if owner is not expected:raise Invalid('unrelated practice path')
        expected=n if i+1==len(path.args) else edge_parts(a,m,path.args[i+1])[0]
        if expected not in needs:raise Invalid('missing practice dependency')
    return root,edge,n,outcome,path


def practice(a,m,en,denied):
    from .worker import claimable
    # Root-related actual admitted edge graph only, in observed order.
    todo=[(en.root_task,())];seen=set();index={}
    for edge in en.frontier.edges:
        m.pay('curriculum_practice_index')
        owner,ns=edge_parts(a,m,edge);index.setdefault(owner,[]).append((edge,ns))
    while todo:
        q,path=todo.pop(0)
        if q in seen:continue
        seen.add(q)
        for edge,ns in index.get(q,()):
            m.pay('curriculum_practice_edge_scan')
            for n in ns:
                if n not in seen:todo.append((n,(*path,edge)))
                if n is en.root_task or n in denied or n not in en.tasks.unresolved or n.op!='task/prove' or n.args[1] is not C.empty(a) or not claimable(n.args[0]):continue
                try:M.validate(a.to_term(n.args[0]),{})
                except (ValueError,TypeError):continue
                origin=a.call('session/practice-origin',en.root_task,edge,n,en.tasks.unresolved[n],a.seq(*path,edge))
                practice_parts(a,m,origin);return origin
    return a.atom(None)


def schedule(a,p):
    rows,cap,steps=O.need(p,'session/plan',3);out=[]
    for row in rows.args:
        role,q,mode,origin=O.need(row,'session/assignment',4)
        if role.atom=='train':out.append(row)
        else:
            for arm in ('cold','candidate'):out.append(a.call('session/assignment',role,q,a.symbol(arm),a.atom(None)))
    return out


def select(a,reports):
    validation=[r for r in reports if r.args[0].args[0].atom=='validate']
    if not validation or len(validation)%2:raise Invalid('unpaired validation')
    c0=c1=cost0=cost1=0;safe=True
    for x,y in zip(validation[::2],validation[1::2]):
        if x.args[0].args[1] is not y.args[0].args[1] or x.args[0].args[2].atom!='cold' or y.args[0].args[2].atom!='candidate':raise Invalid('foreign validation pair')
        v0=x.args[1].atom=='certified';v1=y.args[1].atom=='certified'
        c0+=v0;c1+=v1;cost0+=x.args[4].atom;cost1+=y.args[4].atom
        if v0 and not v1:safe=False
    chosen='candidate' if safe and (c1>c0 or c1==c0 and cost1<cost0) else 'cold'
    return a.call('session/validation-selection',a.seq(*validation),a.symbol(chosen),a.datum((c0,c1,cost0,cost1,safe)))


class Curriculum:
    def __init__(self,a,m,config,p,reuse=True,selective=True,portfolio_experiments=True,economic_experiments=True):
        self.a,self.m,self.config=a,m,config;self.plan=p
        self.schedule=schedule(a,p);self.index=0;self.history=[];self.catalogue=empty_catalogue(a)
        self.selection=None;self.active=None;self.b=None;self.bm=None;self.branch_start=None
        self.active_prior=None;self.lease=0;self.base=None;self.setup_paid=0;self.ticks=0;self.events=[]
        if a.m is not None:self.attach_meter()
        self.regions=AE.Book(a,OuterArenaMeter(m),p,config,reuse)
        self.selective=selective;self.selector=None;self.portfolio_experiments=portfolio_experiments and selective;self.economic_experiments=economic_experiments and self.portfolio_experiments

    def attach_meter(self):self.a.m=OuterArenaMeter(self.m)

    @property
    def done(self):return self.index==len(self.schedule) and self.active is None

    def emit(self,status,**kw):
        self.events.append(dict(status=status,branch=self.index,tick=self.ticks,paid=self.m.paid,**kw))

    def flush_engine(self):
        for row in self.active.events:self.emit('curriculum_engine_event',event=row)
        self.active.events.clear()

    def arm_catalogue(self,row):
        return empty_catalogue(self.a) if row.args[2].atom=='cold' else self.catalogue

    def start(self):
        a=self.a;row=self.schedule[self.index];role,q,mode,origin=row.args
        if role.atom=='transfer' and self.selection is None:
            self.selection=select(a,self.history);self.emit('curriculum_validation_selected',selection=a.pack(self.selection),preferred=self.selection.args[1].atom)
        self.branch_start=self.m.paid
        self.active_prior=self.arm_catalogue(row)
        cap=self.plan.args[1].atom;self.bm=BranchMeter(self.m,cap);self.b=RuntimeArena(self.bm)
        b=self.b
        try:
            task=b.unpack(a.pack(q))
            self.active=D.Discovery(b,self.bm,task,self.config)
            # A published recursive name is available before opening the
            # root so its ordinary CP15 demand filter can see the root.
            # Proof receipts are held only in the private origin book.
            carried=recursive_rows(self.active_prior)
            if carried is not None:
                self.active.recursive=R.Book.from_transfer(b,self.bm,b.unpack(a.pack(carried)))
            choices=choice_catalogue(a,self.active_prior)
            if choices is not CL.empty(a):self.active.choices.inherit(b.unpack(a.pack(choices)))
            self.active.initialize()
            record=self.regions.lookup(self.active_prior)
            if record is None:
                cat=b.unpack(a.pack(self.active_prior))
                chosen=install(b,self.bm,cat,self.active)
            elif self.selective and mode.atom=='candidate':
                self.selector=SA.Selector(self,record);self.active.acquisition=self.selector;chosen=None
                self.emit('curriculum_portfolio_dormant',programs=len(self.selector.programs),grammar=len(self.selector.grammar_names),
                          policy=self.selector.policy.kind!='atom',publication=record.args[3].atom)
            else:
                proj=b.unpack(a.pack(record.args[2]))
                chosen=install_checked_projection(b,self.bm,proj,self.active)
                self.emit('curriculum_acquisition_region_reused',publication=record.args[3].atom,
                          programs=len(self.active.learn.entries),grammar=len(self.active.growth.defs))
            self.base=self.active.agenda.policy;self.lease=0
            if chosen is not None:
                self.active.agenda.install(chosen);self.lease=MP.HORIZON
                self.emit('curriculum_policy_lease',policy=b.pack(chosen),lease=self.lease)
            self.emit('curriculum_task_start',role=role.atom,mode=mode.atom,task=a.pack(q),
                      inherited_programs=len(self.active.learn.entries),inherited_grammar=len(self.active.growth.defs),
                      initial_checked_tasks=len(self.active.tasks.memo),initial_fragment_names=len(self.active.fragments.names),
                      inherited_recursive=len(self.active.recursive.inherited),**(dict(inherited_constructions=len(self.active.choices.entries),inherited_construction_examples=len(self.active.choices.examples)) if self.active.choices.enabled else {}))
            self.flush_engine();self.setup_paid=self.bm.paid
        except Stop as exc:
            if global_stop(exc):raise
            self.setup_paid=self.bm.paid
            self.finish('bounded',safe=False,reason=str(exc))

    def release(self):
        if self.lease:
            self.active.agenda.install(self.base);self.lease=0
            self.emit('curriculum_policy_rollback',reason='bounded transferred lease ended')

    def telemetry(self,en,cat,search_paid):
        if en is None:return self.a.datum({})
        entries=cat.args[0].args[0].args;defs=cat.args[1].args[0].args
        names=[r.args[0].args[0].atom for r in entries];gnames=[r.args[0].atom for r in defs]
        return self.a.datum(dict(inherited_programs=len(names),inherited_grammar=len(gnames),
            program_hits=sum(v for n,v in en.learn.hits.items() if n.atom in names),program_rejections=sum(v for n,v in en.learn.failures.items() if n.atom in names),
            grammar_generated=sum(en.growth.used.get(n,0) for n in gnames),
            grammar_used=sum(r.args[0].args[0].atom in gnames for r in en.growth.use_evidence.values()),
            prior_policy_proposed=cat.args[3].kind!='atom',setup_paid=self.setup_paid,search_paid=search_paid,
            **(dict(composition_demands=len(en.composed_choices.demands),composition_offers=len(en.composed_choices.offers),composition_uses=len(en.composed_choices.used)) if en.composed_choices.enabled else {}),
            **(dict(goal_construction_demands=len(en.goal_choices.demands),goal_construction_offers=len(en.goal_choices.offers),goal_construction_uses=len(en.goal_choices.used),goal_construction_blocked=len(en.goal_choices.blocked)) if en.goal_choices.enabled else {}),
            **(dict(fragment_bundles=len(en.choices.bundles),inherited_fragment_bundles=len(DF.catalogue_bundles(en.choices.inherited))) if en.choices.durable else {}),
            **(dict(construction_definitions=len(en.choices.entries),construction_offers=len(en.choices.offers),construction_uses=len(en.choices.used),construction_inherited_uses=sum(z.args[0].args[1] in CL.catalogue_parts(en.choices.inherited)[1] for z in en.choices.used.values())) if en.choices.enabled else {}),
            **(dict(inherited_recursive=len(en.recursive.inherited),recursive_offers=sum(q.args[1] in en.recursive.inherited.values() for q in en.recursive.offers),
                    recursive_hits=sum(q.args[1] in en.recursive.inherited.values() for q in en.recursive.successes),
                    recursive_failures=sum(q.args[1] in en.recursive.inherited.values() for q in en.recursive.failures)) if en.recursive.inherited else {}),
            **(dict(name_observations=self.selector.telemetry(),dormant_programs=len(names)-len([r for r in self.selector.observed if r.args[0].atom=='program'])) if self.selector is not None else {})))

    def finish(self,status,safe,reason=''):
        a=self.a;b=self.b;en=self.active;bm=self.bm;row=self.schedule[self.index];role,q,mode,_=row.args
        if self.selector is not None:
            self.selector.after_experiment(force=True)
            self.flush_engine()
        before=self.active_prior;after=self.catalogue;cert=a.atom(None);origin=a.atom(None);proposals=a.seq();telemetry=a.datum({})
        search_paid=max(0,bm.paid-self.setup_paid)
        separate=self.config.get('proof_transfer',False)
        verified=False;replay_paid=0;acquisition_paid=0;acquisition_start=None
        if safe:
            try:
                self.release()
                telemetry=self.telemetry(en,before,search_paid)
                if status=='certified':
                    before_replay=bm.paid
                    C.replay(b,bm,en.root_task,en.certificate)
                    cert=a.unpack(b.pack(en.certificate))
                    replay_paid=bm.paid-before_replay;verified=True
                    if separate:
                        acquisition_start=bm.paid
                        en.acquire_root_choices()
                        telemetry=self.telemetry(en,before,search_paid)
                if self.selector is not None and self.selector.economics is not None:
                    proposals=self.selector.economics.records()
                if role.atom in ('train','practice'):
                    if status=='certified' and en.certificate.op=='proof/step':
                        en.learn.observe(en.certificate);en.growth.observe(en.certificate)
                    cat=b.unpack(a.pack(before))
                    region=self.regions.lookup(before)
                    index=None if region is None else AE.PriorRegions(b,bm,cat)
                    candidate=publish(b,bm,en,cat,self.index,index)
                    after=a.unpack(b.pack(candidate))
                    proposals=a.unpack(b.pack(b.seq(*en.fragments.names.values(),en.meta_selection or b.atom(None),
                        *(e for k,e in en.recursive.entries.items() if k not in en.recursive.inherited))))
                    if role.atom=='train' and not any(r.args[0].atom=='practice' for r in self.schedule):
                        denied={b.unpack(a.pack(r.args[1])) for r in self.schedule}
                        origin=a.unpack(b.pack(practice(b,bm,en,denied)))
            except Stop as exc:
                if global_stop(exc):raise
                # A local publication or replay cutoff does not authorize
                # a new catalogue or an unverified claim.
                if separate and verified:
                    reason='post-certificate acquisition bounded: '+str(exc)
                    after=self.catalogue;origin=a.atom(None);proposals=a.seq()
                else:
                    status='bounded';reason=str(exc);cert=a.atom(None);after=self.catalogue;origin=a.atom(None);proposals=a.seq()
        if separate and safe:
            if acquisition_start is not None:acquisition_paid=bm.paid-acquisition_start
            telemetry=a.datum(dict(a.value(telemetry),certificate_replay_paid=replay_paid,post_certificate_paid=acquisition_paid))
        if en is not None:self.flush_engine()
        if role.atom in ('train','practice'):
            if after is not self.catalogue:
                self.regions.publish_checked(after,self.index)
                if self.regions.enabled:self.emit('curriculum_acquisition_region_published',publication=self.index,
                    programs=len(after.args[0].args[0].args),grammar=len(after.args[1].args[0].args),receipts=len(after.args[2].args))
            self.catalogue=after
        else:after=self.catalogue
        expansions=0 if en is None else en.expansions
        cost=self.m.paid-self.branch_start
        if not safe:telemetry=a.datum(dict(setup_paid=self.setup_paid,search_paid=search_paid))
        r=a.call('session/report',row,a.symbol(status),cert,a.atom(bm.paid),a.atom(cost),a.atom(expansions),
                 before,after,telemetry,origin,proposals,a.atom(reason))
        self.history.append(r)
        self.emit('curriculum_task_finished',role=role.atom,mode=mode.atom,outcome=status,report=a.pack(r),
                  branch_paid=bm.paid,total_branch_paid=cost,telemetry=a.value(telemetry))
        if origin is not a.atom(None):
            parent,edge,n,outcome,path=practice_parts(a,self.m,origin)
            assigned=a.call('session/assignment',a.symbol('practice'),n,a.symbol('train'),origin)
            self.schedule.insert(self.index+1,assigned)
            self.emit('curriculum_practice_generated',task=a.pack(n),origin=a.pack(origin))
        self.index+=1;self.active=None;self.b=None;self.bm=None;self.active_prior=None;self.branch_start=None;self.base=None;self.lease=0;self.setup_paid=0;self.selector=None

    def advance(self):
        if self.done:return
        self.m.pay('curriculum_transition');self.ticks+=1
        if self.active is None:self.start();return
        en=self.active
        if en.status!='searching':
            self.finish('certified' if en.status=='certificate_candidate' else 'bounded',safe=True);return
        if en.expansions>=self.plan.args[2].atom:
            self.finish('bounded',safe=True,reason='branch transition cap');return
        try:
            if self.selector is not None:
                self.selector.maybe_experiment()
                self.selector.maybe_policy()
            lease_before=self.lease
            en.expand()
            if self.selector is not None:self.selector.after_experiment()
            if lease_before==MP.HORIZON:
                work=next((e for e in en.events if e['status']=='worklet_slice'),None)
                if work is not None:self.emit('curriculum_policy_used',policy=self.b.pack(en.agenda.policy),worklet=work)
            if self.lease:
                self.lease-=1
                if not self.lease or en.status!='searching':
                    # release needs a positive counter; use direct rollback
                    en.agenda.install(self.base);self.lease=0
                    self.emit('curriculum_policy_rollback',reason='bounded transferred lease ended')
            self.flush_engine()
        except Stop as exc:
            if global_stop(exc):raise
            self.finish('bounded',safe=False,reason=str(exc))

    def snapshot(self):
        a=self.a;none=a.atom(None);active=none
        if self.active is not None:
            b=self.b;old=b.m;b.m=None
            try:
                state=a.unpack(b.pack(self.active.snapshot_object()))
                active=a.call('session/active',state,a.atom(self.bm.paid),a.datum(dict(self.bm.count)),a.atom(self.branch_start),
                              self.active_prior,a.atom(self.lease),a.unpack(b.pack(self.base)),a.atom(self.setup_paid))
            finally:b.m=old
        return a.call('session/state',self.plan,a.seq(*self.schedule),a.atom(self.index),a.seq(*self.history),self.catalogue,
                      self.selection or none,active,a.atom(self.ticks),
                      a.call('session/economic-cache' if self.economic_experiments else 'session/portfolio-cache' if self.portfolio_experiments else 'session/selective-cache',a.cache_state(),self.regions.snapshot(),self.selector.snapshot() if self.selector is not None else none)
                      if self.selective else a.call('session/retained-cache',a.cache_state(),self.regions.snapshot()))

    @classmethod
    def restore(cls,a,m,config,p,s,reuse=True,selective=True,portfolio_experiments=True,economic_experiments=True):
        plan0,rows,index,history,cat,selection,active,ticks,cache=O.need(s,'session/state',9)
        if plan0 is not p or rows.kind!='tuple' or history.kind!='tuple' or type(index.atom) is not int or index.atom!=len(history.args) or not 0<=index.atom<=len(rows.args) or type(ticks.atom) is not int or ticks.atom<0:
            raise Invalid('session checkpoint identity')
        o=cls(a,m,config,p,reuse,selective,portfolio_experiments,economic_experiments);none=a.atom(None);expected=schedule(a,p);prior=empty_catalogue(a);practiced=False;publication=None
        if selective:arena_cache,region_state,selector_state=O.need(cache,'session/economic-cache' if o.economic_experiments else 'session/portfolio-cache' if o.portfolio_experiments else 'session/selective-cache',3)
        else:arena_cache,region_state=O.need(cache,'session/retained-cache',2);selector_state=none
        for i,r in enumerate(history.args):
            assignment,status,cert,bpaid,cost,steps,old,new,telemetry,origin,proposals,reason=O.need(r,'session/report',12)
            if i>=len(expected) or assignment is not expected[i] or status.atom not in ('certified','bounded') or any(type(v.atom) is not int or v.atom<0 for v in (bpaid,cost,steps)) or bpaid.atom>cost.atom or bpaid.atom>p.args[1].atom:
                raise Invalid('foreign session report')
            role,q,mode,_=assignment.args
            if old is not (empty_catalogue(a) if mode.atom=='cold' else prior):raise Invalid('foreign catalogue lineage')
            if role.atom not in ('train','practice') and new is not prior:raise Invalid('evaluation changed catalogue')
            if role.atom not in ('train','practice'):
                if o.economic_experiments and mode.atom=='candidate':EC.validate_records(a,proposals,old,q,cost.atom,m,history.args[:i])
                elif proposals.kind!='tuple' or proposals.args:raise Invalid('foreign evaluation proposals')
            if status.atom=='certified':C.replay(a,m,q,cert)
            elif cert is not none:raise Invalid('bounded branch certificate')
            old_receipts=set(prior.args[2].args)
            for receipt in new.args[2].args:
                p0,owner,ordinal=O.need(receipt,'session/source-receipt',3)
                if receipt not in old_receipts and (role.atom not in ('train','practice') or owner is not q or ordinal.atom!=i):raise Invalid('foreign curriculum receipt')
            oldx,olde=CL.catalogue_parts(choice_catalogue(a,prior));newx,newe=CL.catalogue_parts(choice_catalogue(a,new))
            oldb=DF.catalogue_bundles(choice_catalogue(a,prior));newb=DF.catalogue_bundles(choice_catalogue(a,new))
            if any((b.op=='definition/induced-bundle')!=config.get('induced_interfaces',False) for b in newb):raise Invalid('foreign curriculum interface mode')
            CL.check_cut_mode(newe,config.get('cut_interfaces',False),config.get('cut_wide',False))
            CL.check_occurrence_mode(newe,config.get('occurrence_interfaces',False),config.get('occurrence_counts',False),config.get('hypergraph_interfaces',False),config.get('hypergraph_batch',False),config.get('hypergraph_programs',False),config.get('hypergraph_proof_reuse',False),config.get('hypergraph_composition',False),config.get('hypergraph_subprogram_reuse',False),config.get('hypergraph_economics',False),config.get('hypergraph_economic_feedback',False),config.get('hypergraph_capabilities',False),config.get('capability_composition',False),config.get('parameterized_interfaces',False),config.get('parameterized_proof_composition',False),config.get('structural_views',False),config.get('learned_views',False))
            if not config.get('graph_interfaces',False) and any(e.op=='definition/choice-origin-graph' for e in newe):raise Invalid('foreign curriculum graph mode')
            if newb[:len(oldb)]!=oldb or (newb and not config.get('durable_fragments',False)) or any(b.args[0] not in newe[len(olde):] for b in newb[len(oldb):]):raise Invalid('fragment history lineage')
            if newx[:len(oldx)]!=oldx or newe[:len(olde)]!=olde:raise Invalid('changed construction catalogue lineage')
            if newx[len(oldx):]:
                if role.atom not in ('train','practice') or status.atom!='certified':raise Invalid('unearned construction examples')
                seen=set();todo=[cert]
                while todo:
                    proof=todo.pop();m.pay('construction_lineage_visit')
                    if proof in seen:continue
                    seen.add(proof);todo.extend(proof.args[3].args)
                if any(p0 not in seen or not any(r0.args[0] is p0 for r0 in new.args[2].args) for p0 in newx[len(oldx):]):raise Invalid('construction source not in certified episode')
            prev_rec=recursive_rows(prior);new_rec=recursive_rows(new)
            if prev_rec is not None or new_rec is not None:
                prev_dict={} if prev_rec is None else dict(row.args for row in prev_rec.args)
                new_dict={} if new_rec is None else dict(row.args for row in new_rec.args)
                if (prev_rec is not None and len(prev_dict)!=len(prev_rec.args)) or (new_rec is not None and len(new_dict)!=len(new_rec.args)):raise Invalid('duplicate recursive publication')
                if any(new_dict.get(k) is not e for k,e in prev_dict.items()):raise Invalid('recursive catalogue lost or changed an inherited origin')
                for k,e in new_dict.items():
                    if k not in prev_dict:
                        if role.atom not in ('train','practice') or e not in proposals.args:raise Invalid('unearned recursive publication lineage')
                        for record in R.entry_parts(a,e)[3].args:
                            if not any(receipt.args[0] is record.args[2] for receipt in new.args[2].args):raise Invalid('recursive source receipt missing')
            if new.args[3] is not prior.args[3]:
                owner,chosen=O.need(new.args[3],'session/policy-origin',2)
                if role.atom not in ('train','practice') or owner is not q or chosen not in proposals.args:raise Invalid('foreign policy lineage')
            if new is not prior:publication=i
            prior=new
            if origin is not none:
                parent,edge,n,outcome,path=practice_parts(a,m,origin)
                if practiced or role.atom!='train' or parent is not q or n in {x.args[1] for x in expected}:raise Invalid('foreign practice lineage')
                practiced=True;expected.insert(i+1,a.call('session/assignment',a.symbol('practice'),n,a.symbol('train'),origin))
        if list(rows.args)!=expected or cat is not prior:raise Invalid('session schedule or catalogue mismatch')
        if selection is not none:
            if selection is not select(a,history.args):raise Invalid('foreign validation selection')
        elif any(r.args[0].args[0].atom=='transfer' for r in history.args):raise Invalid('unselected transfer')
        o.schedule=expected;o.index=index.atom;o.history=list(history.args);o.catalogue=cat;o.selection=None if selection is none else selection;o.ticks=ticks.atom
        scratch=RuntimeArena(None);checkcat=scratch.unpack(a.pack(cat));v=BranchMeter(m,p.args[1].atom)
        target=scratch.unpack(a.pack(expected[0].args[1]));checker=D.Discovery(scratch,v,target,config);checker.initialize()
        verify_catalogue(scratch,v,checkcat,checker)
        o.regions.restore_checked(region_state,cat,publication)
        if active is not none:
            if o.index>=len(expected):raise Invalid('active terminal session')
            state,paid,counts,start,prior,lease,base,setup=O.need(active,'session/active',8)
            if prior is not o.arm_catalogue(expected[o.index]) or type(paid.atom) is not int or not 0<=paid.atom<=p.args[1].atom or type(start.atom) is not int or start.atom<0 or type(lease.atom) is not int or not 0<=lease.atom<=MP.HORIZON or type(setup.atom) is not int or not 0<=setup.atom<=paid.atom:
                raise Invalid('foreign active branch')
            bm=BranchMeter(m,p.args[1].atom);b=RuntimeArena(None)
            bstate=b.unpack(a.pack(state));task=b.unpack(a.pack(expected[o.index].args[1]))
            inherited=recursive_rows(prior)
            trusted=None if inherited is None else b.unpack(a.pack(inherited))
            choices=choice_catalogue(a,prior);trusted_choices=None if choices is CL.empty(a) else b.unpack(a.pack(choices))
            en=D.Discovery.restore_object(b,bm,task,config,bstate,trusted,trusted_choices)
            count=a.value(counts)
            if type(count) is not dict or any(type(x) is not int or x<0 for x in count.values()) or sum(count.values())!=paid.atom:raise Invalid('branch ledger mismatch')
            base0=b.unpack(a.pack(base));prior0=b.unpack(a.pack(prior))
            # Independently revalidate active acquired objects against
            # carried receipts plus the current checked local task graph.
            heads=b.heads.copy();wires=b.wires.copy()
            publish(b,bm,en,prior0,o.index)
            b.heads=heads;b.wires=wires
            bm.paid=paid.atom;bm.count=Counter(count)
            o.active=en;o.b=b;o.bm=bm;o.branch_start=start.atom;o.active_prior=prior;o.lease=lease.atom;o.base=base0;o.setup_paid=setup.atom
            if expected[o.index].args[0].atom=='transfer' and o.selection is None:raise Invalid('unselected active transfer')
            if o.lease:
                policy=prior0.args[3]
                if policy is b.atom(None) or en.agenda.policy is not policy.args[1].args[3] or en.agenda.policy is o.base or en.meta_lease:
                    raise Invalid('foreign transferred lease')
            wants=selective and expected[o.index].args[2].atom=='candidate' and o.regions.record is not None and o.regions.record.args[1] is prior
            if wants:
                o.selector=SA.Selector(o,o.regions.record,restoring=True)
                o.selector.restore_checked(selector_state);en.acquisition=o.selector
            elif selector_state is not none:raise Invalid('foreign selective activation state')
            b.m=bm
        elif selector_state is not none:raise Invalid('inactive selective activation state')
        a.restore_cache(arena_cache);return o
