"""CP53: induce finite typed construction/proof DAGs from consumed receipts.

Alignment is a structural hypothesis, never a commutativity or inverse law.
All target local results and every root premise are checked by the unchanged
kernel. Constants from the source proof are not target conclusions.
"""
from itertools import permutations
from . import base_objects as O, scoped_proof as C, proof_rules as Q
from . import goal_construction as GD, construction_learning as CL, elementary as E
from .program_kernel import Invalid

MAX_NODES=128
MAX_ALIGNMENTS=32
MAX_PLANS=24
MAX_SLICES=256
CREDIT=65536


def compile_origin(a,m,e):
    if e.op not in ('definition/choice-origin-single','definition/choice-origin-graph'):raise Invalid('graph requires consumed construction')
    _,_,p,use=O.need(e,e.op,4)
    if e.op=='definition/choice-origin-single':
        if CL.single_origin(a,m,p,use) is not e:raise Invalid('graph source origin')
        t,code,_=GD.use_parts(a,m,use)
    else:
        cat,receipt=O.need(use,'graph/use',2)
        ex,es=CL.catalogue_parts(cat)
        from . import durable_fragments as DF
        if CL.graph_origin(a,m,p,use,ex,es,DF.catalogue_bundles(cat)) is not e:raise Invalid('graph transfer source origin')
        t,_,_,code,_,_=receipt.args[0].args
    d=GD.proof_demand(a,m,t)
    return compile_checked(a,m,e,t,code,d)

def compile_checked(a,m,e,t,code,d,source_cap=GD.MAX_SEEDS):
    # Internal builder: callers must re-admit the consumed origin first.
    p=e.args[2]
    if d is None:raise Invalid('graph source demand')
    if GD.verify_code(a,m,d,code,widen=True,source_cap=source_cap) is not p.args[2].args[0]:raise Invalid('graph source recipe')
    _,seeds,_,_=GD.parts(a,m,d,source_cap)
    rec=[];ri={}
    def recipe(x):
        if x in ri:return ri[x]
        m.pay('graph_recipe_node')
        if x.op=='choice/project':
            path,=O.need(x,x.op,1)
            r=next((z for z in seeds if z.args[0] is path),None)
            if r is None:raise Invalid('graph unbound source')
            node=a.call('graph/register',*r.args)
        else:
            k,children=O.need(x,'choice/make',2);h,=O.need(children.args[0],'choice/head',1)
            if k.atom!='apply':raise Invalid('graph constructor kind')
            ids=[recipe(y) for y in children.args[1:]]
            node=a.call('graph/constructor',k,h,a.datum(tuple(ids)))
        i=len(rec);rec.append(node);ri[x]=i;return i
    root=recipe(code)
    rows=[];seen={};visits=0
    def proof(q,p):
        nonlocal visits
        visits+=1;m.pay('graph_proof_visit')
        if visits>MAX_NODES:raise Invalid('graph source proof bound')
        if (q,p) in seen:return seen[q,p]
        if q.args[1] is not C.empty(a):raise Invalid('graph source scope')
        rule,pl,children=C.proof_parts(a,q,p)
        ns=C.checked_premises(a,m,q,rule.atom,pl.args)
        if len(ns)!=len(children.args):raise Invalid('graph source missing premise')
        if rule.atom=='exists-intro' and q is not t:raise Invalid('graph nested choice')
        if rule.atom not in Q.HEADS:raise Invalid('graph unsupported source rule')
        if rule.atom not in ('exists-intro','elementary-replace') and pl.args:raise Invalid('graph unsupported source payload')
        ids=tuple(proof(n,c) for n,c in zip(ns,children.args))
        path=pl.args[0] if rule.atom=='elementary-replace' else a.datum(())
        i=len(rows);rows.append(a.call('graph/proof-node',q,rule,path,a.datum(ids),p));seen[q,p]=i;return i
    r=proof(t,p)
    return a.call('definition/interface-graph',e,d,a.seq(*rec),a.atom(root),a.seq(*rows),a.atom(r))


def align(m,s,t,limit=MAX_ALIGNMENTS):
    """Enumerate path correspondences of the observed syntax shapes only.

    Leaves are not compared numerically. Applied elementary heads may
    exchange argument positions as competing *syntax* alignments. No
    rearrangement of a proposition is asserted or performed.
    """
    visits=0
    def go(x,y,sp,tp,depth):
        nonlocal visits
        visits+=1;m.pay('graph_alignment_visit')
        if visits>4096 or depth>GD.MAX_DEPTH:return
        if x.op!=y.op or len(x.args)!=len(y.args):return
        if x.op=='term/const':
            # None and booleans have distinct structural roles; arithmetic
            # literal values are intentionally never compared.
            u,v=x.args[0],y.args[0]
            if (u.kind=='atom' and u.atom is None)!=(v.kind=='atom' and v.atom is None):return
            if (u.kind=='atom' and type(u.atom) is bool)!=(v.kind=='atom' and type(v.atom) is bool):return
            yield {sp:tp};return
        if x.kind!='apply' or x.op=='term/var':
            yield {sp:tp};return
        n=len(x.args);orders=[tuple(range(n))]
        if x.op.startswith('term/') and x.op[5:] in E.SIGNATURES and n==2:orders.append((1,0))
        for order in orders:
            def children(i,partial):
                if i==n:yield partial;return
                j=order[i]
                for z in go(x.args[i],y.args[j],(*sp,i),(*tp,j),depth+1):
                    yield from children(i+1,{**partial,**z})
            yield from children(0,{sp:tp})
    out=[]
    for mapping in go(s,t,(),(),0):
        out.append(mapping)
        if len(out)>=limit:break
    return out


def bind(a,m,graph,d,mapping):
    _,sd,nodes,root,_,_=graph.args
    _,seeds,_,_=GD.parts(a,m,d)
    admitted={(a.value(q.args[0]),q.args[1]):q for q in seeds}
    regs=[];values=[]
    for node in nodes.args:
        m.pay('graph_recipe_bind')
        if node.op=='graph/register':
            path,ty=node.args;raw=a.value(path)
            if raw[0]!=3:raise Invalid('graph source outside body')
            body=tuple(x-1 for x in raw[1:])
            if body not in mapping:raise Invalid('graph projection absent')
            key=((3,*(x+1 for x in mapping[body])),ty)
            row=admitted.get(key)
            if row is None:raise Invalid('graph target register type')
            regs.append(a.call('graph/binding',path,row.args[0],ty))
            values.append(a.call('choice/project',row.args[0]))
        else:
            k,h,ids=O.need(node,'graph/constructor',3)
            values.append(a.call('choice/make',k,a.seq(a.call('choice/head',h),*(values[i] for i in a.value(ids)))))
    code=values[root.atom];w=GD.verify_code(a,m,d,code,widen=True)
    return code,w,a.seq(*regs)


def plans(a,m,t,cat,only=None):
    d=GD.proof_demand(a,m,t)
    if d is None:return a.seq()
    from . import durable_fragments as DF
    _,entries=CL.catalogue_parts(cat)
    linear={b.args[0] for b in DF.catalogue_bundles(cat)}
    out=[];seen=set()
    for e in entries:
        if e.op not in ('definition/choice-origin-single','definition/choice-origin-graph') or (only is not None and e is not only) or e in linear or e.args[2].args[0] is t.args[0]:continue
        try:
            # Cheap structural gate precedes full admission.
            sg=e.args[2].args[0];tg=t.args[0]
            if not align(m,sg.args[1],tg.args[1],1):continue
            maps=align(m,sg.args[2],tg.args[2])
            if not maps:continue
            g=compile_origin(a,m,e)
            for mapping in maps:
                try:code,w,regs=bind(a,m,g,d,mapping)
                except Invalid:continue
                if (e,code) in seen:continue
                seen.add((e,code));out.append(a.call('graph/plan',t,g,d,code,w,regs))
                if len(out)>=MAX_PLANS:return a.seq(*out)
        except Invalid:continue
    return a.seq(*out)


def frame(a,i,q):return a.call('graph/request',a.atom(i),q)
def initial(a,ps):return a.call('worklet/graph-transfer',ps,a.atom(0),a.seq(),a.seq(),a.seq(),a.atom(0))


def advance(a,m,s):
    ps,i,stack,memo,failed,steps=O.need(s,'worklet/graph-transfer',6)
    if i.atom>=len(ps.args):return 'exhausted',s,a.atom(None)
    plan=ps.args[i.atom];t,g,d,code,w,regs=plan.args;nodes=g.args[4].args
    def state(st,mm=memo.args,bad=failed.args,index=i.atom,n=steps.atom+1):
        return a.call(s.op,ps,a.atom(index),a.seq(*st),a.seq(*mm),a.seq(*bad),a.atom(n))
    def refuse(request,reason):
        obs=a.call('graph/refusal',plan,request,a.atom(reason))
        return 'refused',state((),(),(*failed.args,obs),i.atom+1,0),obs
    if steps.atom>=MAX_SLICES:return refuse(s,'graph slice bound')
    if not stack.args:
        req=frame(a,g.args[5].atom,t)
        return 'active',state((req,)),a.call('graph/start',plan,req)
    f=stack.args[-1];idx,q=f.args[:2];source,rule,path,edges,p=nodes[idx.atom].args
    if q.args[1] is not C.empty(a):return refuse(f,'graph foreign scope')
    if f.op=='graph/request':
        old=next((r for r in memo.args if r.args[:2]==(idx,q)),None)
        if old is not None:
            return 'active',state((*stack.args[:-1],a.call('graph/ready',idx,q,old.args[2]))),a.call('graph/shared-return',f,old)
        try:
            if rule.atom=='exists-intro':
                if q is not t:raise Invalid('graph foreign root')
                pl=a.seq(w)
            elif rule.atom=='elementary-replace':
                paths=align(m,source.args[0],q.args[0])
                site=a.value(path);choices=[]
                for mapping in paths:
                    if site in mapping and mapping[site] not in choices:choices.append(mapping[site])
                pl=None
                for pos in choices:
                    try:pl=Q.local_prepare(a,m,q.args[0],rule,a.datum(pos)).args[0];break
                    except Invalid:continue
                if pl is None:raise Invalid('graph unresolved local request')
            else:pl=a.seq()
            needs=C.checked_premises(a,m,q,rule.atom,pl.args)
            if len(needs)!=len(edges.args):raise Invalid('graph dependency arity')
        except Invalid as exc:return refuse(f,str(exc))
        checked=a.call('graph/checked-request',idx,q,pl,a.seq(*needs),a.seq())
        return 'active',state((*stack.args[:-1],checked)),checked
    if f.op=='graph/ready':
        result=f.args[2]
        if len(stack.args)==1:
            if q is not t:raise Invalid('graph root binding')
            C.replay(a,m,t,result.args[2])
            receipt=a.call('graph/execution',plan,memo,result.args[2])
            return 'checked',receipt,a.call('graph/root-return',f,receipt)
        parent=stack.args[-2];pi,pq,pl,needs,done=parent.args
        k=len(done.args)
        if needs.args[k] is not q or nodes[pi.atom].args[3].args[k] is not idx:raise Invalid('graph foreign child return')
        nxt=a.call(parent.op,pi,pq,pl,needs,a.seq(*done.args,result))
        return 'active',state((*stack.args[:-2],nxt)),a.call('graph/dependency-return',parent,result)
    _,_,pl,needs,done=O.need(f,'graph/checked-request',5)
    k=len(done.args)
    if k<len(needs.args):
        req=frame(a,edges.args[k].atom,needs.args[k])
        return 'active',state((*stack.args,req)),a.call('graph/dependency-request',f,req)
    try:
        if C.checked_premises(a,m,q,rule.atom,pl.args)!=needs.args or tuple(r.args[0] for r in done.args)!=needs.args:raise Invalid('graph return binding')
        proof=C.proof(a,q,rule.atom,pl.args,tuple(r.args[2] for r in done.args))
        result=a.call('task/result',q,C.result_value(a,q),proof)
    except Invalid as exc:return refuse(f,str(exc))
    row=a.call('graph/memo',idx,q,result)
    return 'active',state((*stack.args[:-1],a.call('graph/ready',idx,q,result)),(*memo.args,row)),a.call('graph/checked-return',f,row)


def validate(a,m,t,cat,target):
    ps=plans(a,m,t,cat)
    if target.args[0] is not ps or not ps.args:raise Invalid('checkpoint graph plans')
    s=initial(a,ps)
    for _ in range((MAX_SLICES+2)*len(ps.args)+1):
        if s is target:return s
        kind,s,_=advance(a,m,s)
        if kind in ('checked','exhausted'):break
    raise Invalid('checkpoint graph prefix')

def execute(a,m,t,cat,plan):
    source=plan.args[1].args[0]
    if plan not in plans(a,m,t,cat,source).args:raise Invalid('graph foreign plan')
    state=initial(a,a.seq(plan))
    for _ in range(MAX_SLICES+2):
        status,state,obs=advance(a,m,state)
        if status=='checked':return state
        if status!='active':raise Invalid('graph source execution refused')
    raise Invalid('graph execution bound')
