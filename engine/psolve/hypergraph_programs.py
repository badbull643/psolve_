"""CP57: typed compound incidence programs and checked joint interfaces.

No CP56 measurement-template invocation. The finite language composes
edge incidence, constructor reachability, exact occurrence-set operations,
folds of incidence units and numeric constructor combinations. The
same AST is portable between graphs with corresponding structural anchors.
Numeric subresults are ordinary checked local kernel returns.
"""
from fractions import Fraction
from . import base_objects as O,scoped_proof as C,proof_rules as Q
from . import elementary as E,hypergraph_interfaces as HI
from .program_kernel import Invalid

MAX_PROGRAMS=24
MAX_PROGRAM_ATTEMPTS=192
MAX_PORTS=40
MAX_SET=32
MAX_AST=32
MAX_DEPTH=9
MAX_IDENTITIES=3
MAX_INTERFACES=12
SET_HEADS=('intersection','union','difference')

def seeds(a,m,hg):
    rows=hg.args[2].args
    identities=[e for e in rows if e.args[0].atom=='identity']
    root=[e for e in rows if e.args[0].atom=='constructor' and e.args[3].args[0] is a.datum((3,))]
    m.pay('gp_seed_scan',len(rows))
    if len(root)!=1:raise Invalid('gp root constructor')
    inc=tuple(a.call('gp/incident',e.args[0],e.args[3].args[0]) for e in (*identities[:MAX_IDENTITIES],root[0]))
    regions=tuple(a.call('gp/reach',v.args[0]) for v in root[0].args[2].args)
    return inc,regions

def join(a,h,x,y):return a.call('gp/set',a.symbol(h),x,y)
def fold(a,h,x):return a.call('gp/fold',h,x)
def combine(a,h,x,y):return a.call('gp/scalar',h,x,y)
def wrap(a,x):return a.call('choice/hyper-program',x)

def programs(a,m,hg):
    """Bounded typed synthesis streams, with no evaluation-guided answer test."""
    inc,regions=seeds(a,m,hg);hs=HI.reducers(a)
    def direct():
        for h in hs:
            for x in (*inc,*regions):yield fold(a,h,x)
    def joined():
        for h in hs:
            for op in SET_HEADS:
                for x in inc:
                    for y in regions:yield fold(a,h,join(a,op,x,y))
    def paired():
        # Compose independently generated region programs on outputs of a
        # single ordered dependency vector. All set and numeric heads
        # compete, in grammar order; no equation head or orientation test.
        for h in hs:
            for op in SET_HEADS:
                for x in inc:
                    for i in range(len(regions)):
                        for j in range(i+1,len(regions)):
                            l=fold(a,h,join(a,op,x,regions[i]))
                            r=fold(a,h,join(a,op,x,regions[j]))
                            for k in hs:
                                yield combine(a,k,l,r)
                                yield combine(a,k,r,l)
    streams=[iter(direct()),iter(joined()),iter(paired())];seen=set()
    while streams:
        active=[]
        for it in streams:
            try:p=next(it)
            except StopIteration:continue
            m.pay('gp_synthesize')
            active.append(it)
            if p not in seen:seen.add(p);yield wrap(a,p)
        streams=active

def evaluator(a,m,hg,expose=False):
    inc,regions=seeds(a,m,hg);admitted=set((*inc,*regions));hs=HI.reducers(a)
    vertices=hg.args[1].args;pos={v.args[0]:v for v in vertices}
    edges=hg.args[2].args
    deps={e.args[3]:e.args[2].args for e in edges if e.args[0].atom=='constructor'}
    memo={};visits=0
    def local(h,x,y):
        term=a.call(h.atom,x,y)
        pl,ns=Q.local_prepare(a,m,term,a.symbol('elementary-replace'),a.datum(())).args
        if len(ns.args)!=1 or pl.args[1] is not ns.args[0]:raise Invalid('gp local return')
        return a.call('gp/reduction',term,pl,ns.args[0])
    def run(p,depth=0):
        nonlocal visits
        m.pay('gp_program_visit')
        if depth>MAX_DEPTH:raise Invalid('gp depth bound')
        if p in memo:
            m.pay('gp_program_memo_hit')
            return memo[p]
        visits+=1
        # Batch memo may be shared between source programs. Per-program
        # syntactic bound is separately checked below; this is a total cap.
        if visits>4096:raise Invalid('gp evaluation space bound')
        children=();detail=a.seq()
        if p.op=='gp/incident':
            fam,anchor=O.need(p,p.op,2)
            if p not in admitted:raise Invalid('gp foreign incidence anchor')
            matching=[]
            for e in edges:
                m.pay('gp_incidence_scan')
                if e.args[0] is fam and e.args[3].args[0] is anchor:matching.append(e)
            if len(matching)!=1:raise Invalid('gp incidence selection')
            detail=matching[0];result=detail.args[2]
        elif p.op=='gp/reach':
            anchor,=O.need(p,p.op,1)
            if anchor not in pos or (p not in admitted and len(anchor.args)<=2):raise Invalid('gp foreign reach anchor')
            todo=[pos[anchor]];seen=set();used=[]
            while todo:
                v=todo.pop();m.pay('gp_reach_visit')
                if v in seen:continue
                seen.add(v);used.append(v);todo.extend(reversed(deps.get(v,())))
                if len(seen)>MAX_SET:raise Invalid('gp reach bound')
            result=a.seq(*used);detail=pos[anchor]
        elif p.op=='gp/bind':
            from . import parameterized_interfaces as PI
            body,kind=PI.check_binding(a,m,hg,p,run,depth)
            children=(run(body,depth+1),);result=children[0].args[1];detail=p.args[0]
            if (result.kind=='tuple')!=(kind=='set'):raise Invalid('pi invocation output contract')
        elif p.op=='gp/invoke':
            from . import hypergraph_capabilities as HC
            detail,=O.need(p,p.op,1);body,kind=HC.inspect(a,m,detail)
            children=(run(body,depth+1),);result=children[0].args[1]
            if (result.kind=='tuple')!=(kind=='set'):raise Invalid('hc invocation output contract')
        elif p.op=='gp/set':
            h,l,r=O.need(p,p.op,3);children=(run(l,depth+1),run(r,depth+1))
            x,y=(c.args[1] for c in children)
            if h.atom not in SET_HEADS or x.kind!='tuple' or y.kind!='tuple':raise Invalid('gp set type')
            xs,ys=set(x.args),set(y.args)
            if not (xs|ys)<=set(vertices):raise Invalid('gp foreign vertex')
            z=xs&ys if h.atom=='intersection' else xs|ys if h.atom=='union' else xs-ys
            m.pay('gp_set_incidence',len(xs)+len(ys)+len(vertices))
            result=a.seq(*(v for v in vertices if v in z))
        elif p.op=='gp/fold':
            h,x=O.need(p,p.op,2);children=(run(x,depth+1),);vs=children[0].args[1]
            if h not in hs or vs.kind!='tuple' or not 1<=len(vs.args)<=MAX_SET or len(set(vs.args))!=len(vs.args) or not set(vs.args)<=set(vertices):
                raise Invalid('gp fold type or empty tail')
            unit=Q.const(a,1);result=unit;trace=[]
            for v in vs.args[1:]:
                m.pay('gp_fold_token');r=local(h,result,unit);trace.append(r);result=r.args[2]
            detail=a.seq(*trace)
        elif p.op=='gp/scalar':
            h,l,r=O.need(p,p.op,3);children=(run(l,depth+1),run(r,depth+1))
            x,y=(c.args[1] for c in children)
            if h not in hs or not C.numeric_syntax(a,m,x) or not C.numeric_syntax(a,m,y):raise Invalid('gp scalar type')
            detail=local(h,x,y);result=detail.args[2]
        else:raise Invalid('gp unknown typed instruction')
        if result.kind=='tuple' and (len(result.args)>MAX_SET or len(set(result.args))!=len(result.args)):raise Invalid('gp incidence result bound')
        rec=a.call('gp/value',p,result,a.seq(*children),detail);memo[p]=rec;return rec
    def measure(code):
        p,=O.need(code,'choice/hyper-program',1)
        count=0
        def check(q,d):
            nonlocal count
            count+=1;m.pay('gp_ast_check')
            if count>MAX_AST or d>MAX_DEPTH:raise Invalid('gp AST bound')
            if q.op in ('gp/incident','gp/reach'):return
            if q.op=='gp/bind':
                from . import parameterized_interfaces as PI
                body,_=PI.materialize(a,m,q);check(body,d+1);return
            if q.op=='gp/invoke':
                from . import hypergraph_capabilities as HC
                body,_=HC.inspect(a,m,O.need(q,q.op,1)[0]);check(body,d+1);return
            if q.op=='gp/fold':check(O.need(q,q.op,2)[1],d+1);return
            if q.op in ('gp/set','gp/scalar'):
                _,l,r=O.need(q,q.op,3);check(l,d+1);check(r,d+1);return
            raise Invalid('gp AST instruction')
        check(p,0)
        rec=run(p)
        if not C.numeric_syntax(a,m,rec.args[1]):raise Invalid('gp nonnumeric output')
        return a.call('gp/measurement',code,hg,rec,rec.args[1])
    return (measure,run) if expose else measure

def measure(a,m,hg,code):return evaluator(a,m,hg)(code)

def resolve(a,m,g,code):return measure(a,m,HI.graph(a,m,C.task(a,g)),code).args[3]

def sources(a,m,cat):
    from . import construction_learning as CL,occurrence_interfaces as OI
    _,entries=CL.catalogue_parts(cat)
    seen=set()
    for e in entries:
        m.pay('gp_origin_scan')
        if e.op!='definition/choice-origin-occurrence':continue
        receipt=e.args[3].args[1];f=receipt.args[1]
        if len(f.args) not in (9,10,11):continue
        for p in OI.leaves(a,receipt.args[3].args[0]):
            if p.op=='choice/hyper-program' and p not in seen:
                seen.add(p);yield p,e

def signature(a,n):
    ins=E.SIGNATURES.get(n.op[5:]) if n.op else None
    if ins is None or len(n.args)!=len(ins[0]) or not all(x.op=='term/const' for x in n.args):return None
    return a.call('gp/return-signature',n.children[0],a.datum(ins))

def interfaces(a,m,cat):
    """Induce joint request interfaces from consumed ordinary proof chains.
    Source values are evidence, not target payloads. Bind a signature only
    when two or more consecutive source steps rewrite the exact same redex.
    """
    from . import construction_learning as CL,hypothesis_runtime as HR
    _,entries=CL.catalogue_parts(cat);out=[];seen=set()
    for e in entries:
        m.pay('gp_interface_origin')
        if e.op!='definition/choice-origin-occurrence':continue
        root=e.args[2];todo=[(C.task(a,root.args[0]),root)]
        while todo:
            t,p=todo.pop();m.pay('gp_interface_proof_visit')
            rule,pl,ch=C.proof_parts(a,t,p);ns,cost=HR.measured(a,m,C.checked_premises,t,rule.atom,pl.args)
            if len(ns)!=len(ch.args):raise Invalid('gp interface proof arity')
            todo.extend(reversed(tuple(zip(ns,ch.args))))
            if rule.atom!='elementary-replace':continue
            selected=Q.at(t.args[0],a.value(pl.args[0]));sig=signature(a,selected)
            if sig is None or sig in seen:continue
            chain=[p];q=ch.args[0];qt=ns[0];price=cost
            while len(chain)<16:
                m.pay('gp_interface_chain')
                rr,pp,cc=C.proof_parts(a,qt,q)
                if rr.atom!='elementary-replace' or Q.at(qt.args[0],a.value(pp.args[0])) is not selected:break
                ds,extra=HR.measured(a,m,C.checked_premises,qt,rr.atom,pp.args);price+=extra
                if len(ds)!=1 or len(cc.args)!=1:raise Invalid('gp interface chain arity')
                chain.append(q);q,qt=cc.args[0],ds[0]
            if len(chain)>=2:
                seen.add(sig);out.append(a.call('gp/proof-interface',sig,e,a.seq(*chain),a.atom(price)))
                if len(out)>=MAX_INTERFACES:return ranked(a,m,out)
    return ranked(a,m,out)

def ranked(a,m,rows):
    m.pay('gp_interface_quote_rank',len(rows))
    return a.seq(*sorted(rows,key=lambda x:(Fraction(x.args[3].atom,len(x.args[2].args)),-len(x.args[2].args))))

def proof_requests(a,m,f,t):
    if len(f.args)!=9 or not f.args[8].args:return ()
    g,c=C.goal_context(a,t)
    if c is not C.empty(a):raise Invalid('gp interface scope')
    matching={}
    for path,part in Q.sites(g):
        m.pay('gp_interface_target_site')
        sig=signature(a,part)
        if sig is not None:matching.setdefault((sig,part),[]).append(path)
    out=[]
    for x in f.args[8].args:
        sig,_,chain,price=x.args
        for (s,part),paths in matching.items():
            m.pay('gp_interface_target_bind')
            if s is sig and len(paths)>=2:
                req=a.call('cold/request',t,a.symbol('elementary-replace'),a.datum(paths[0]))
                out.append((req,x))
                if len(out)>=MAX_INTERFACES:return tuple(out)
    return tuple(out)

def frontier(a,m,t,batch,cat,reuse,composition=False,learning=False,economics=False,stage=0,feedback=False,capabilities=False,capability_composition=False,parameterized=False,proof_composition=False):
    hg=HI.graph(a,m,t);groups=[];ports=[];receipts=[]
    focus_edge=next(e for e in hg.args[2].args if e.args[0].atom=='identity' and e.args[3].args[0] is a.datum((1,)))
    sides={v.args[0].args[1].atom for v in focus_edge.args[2].args}
    literals=[v for v in hg.args[1].args if v.args[1].op=='term/const']
    for v in sorted(literals,key=lambda v:(v.args[0].args[1].atom in sides,tuple(x.atom for x in v.args[0].args))):
        p,n,_=v.args;role='open-literal' if p.args[1].atom in sides else 'closed-literal'
        ports.append(a.call('occurrence/source',a.call('choice/project',p),n,a.symbol(role)))
    for e in hg.args[2].args:
        if e.args[0].atom=='identity' and e.args[3].args[2].atom:
            v=e.args[3];groups.append(a.call('occurrence/group',v.args[0],v.args[1],a.seq(*(u.args[0] for u in e.args[2].args))))
    if composition:
        from . import hypergraph_composition as GC
        if economics:
            from . import hypergraph_economics as EC
            from . import hypergraph_capabilities as HC
            if capability_composition:
                from . import capability_composition as CC
                acquired,profiles=CC.selection(a,m,cat)
                parameter_interfaces=bindings=trials=()
                if parameterized and stage==1:
                    from . import parameterized_interfaces as PI
                    measurements,trace,parameter_interfaces,bindings=PI.measurements(a,m,hg,cat)
                elif stage==(2 if parameterized else 1):measurements,trace,trials=CC.compose(a,m,hg,cat,acquired)
                else:measurements,trace=EC.measurements(a,m,hg,cat,max(0,stage-(2 if parameterized else 1)),acquired)
                if parameterized:parameter_stage=a.call('pi/stage',a.seq(*parameter_interfaces),a.seq(*bindings))
                composed=a.call('hc/stage',a.seq(*profiles),a.seq(*trials))
            else:
                acquired=HC.acquire(a,m,cat) if capabilities else ()
                measurements,trace=EC.measurements(a,m,hg,cat,stage,acquired)
        else:measurements,trace=GC.synthesize(a,m,hg,cat,learning)
        for r in measurements:
            ports.append(a.call('occurrence/source',r.args[0],r.args[3],a.symbol('program-measure')))
        if proof_composition:
            pc_rows=pc_calls=()
            if stage==1:
                from . import proof_composition as PC
                extras,pc_rows,pc_calls=PC.offer(a,m,hg,cat,parameter_interfaces,ports)
                ports.extend(extras)
            pc_stage=a.call('pc/stage',a.seq(*pc_rows),a.seq(*pc_calls))
        if len(ports)>MAX_PORTS:raise Invalid('gc port bound')
        return a.call('occurrence/frontier',t,a.seq(*groups),a.seq(*ports),a.atom(False),hg,a.atom(batch),a.seq(*measurements),a.atom(False),a.seq(),trace,*((a.call('ec/stage',a.atom(stage),a.atom(feedback),*((a.seq(*acquired),) if capabilities else ()),*((composed,) if capability_composition else ()),*((parameter_stage,) if parameterized else ()),*((pc_stage,) if proof_composition else ())),) if economics else ()))
    run=evaluator(a,m,hg);seen=set()
    def offer(code):
        if code in seen:return
        seen.add(code)
        try:r=run(code)
        except Invalid:return
        ports.append(a.call('occurrence/source',code,r.args[3],a.symbol('program-measure')))
        receipts.append(r)
    for code,_ in sources(a,m,cat):
        offer(code)
        if len(receipts)>=MAX_PROGRAMS:break
    for i,code in enumerate(programs(a,m,hg)):
        if i>=MAX_PROGRAM_ATTEMPTS or len(receipts)>=MAX_PROGRAMS:break
        offer(code)
    if len(ports)>MAX_PORTS:raise Invalid('gp port bound')
    return a.call('occurrence/frontier',t,a.seq(*groups),a.seq(*ports),a.atom(False),hg,a.atom(batch),a.seq(*receipts),a.atom(reuse),interfaces(a,m,cat) if reuse else a.seq())
