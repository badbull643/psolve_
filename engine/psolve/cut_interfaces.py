"""CP54: checked source-graph cuts and typed port composition.

No inverse operation is specified here. Cut bodies, local proof rules and
their dependency order come from consumed certificates. The supplied live
adapter still identifies a single open occurrence and typed syntax sources.
Alignment hypotheses may fail; only a checked original root can settle.
"""
from itertools import permutations
from . import base_objects as O, scoped_proof as C, proof_rules as Q
from . import goal_construction as GD, construction_learning as CL
from . import graph_interfaces as GI, induced_interfaces as IF, elementary as E
from .program_kernel import Invalid

WIDE=6
MAX_PLANS=24
MAX_CUTS=48
MAX_SLICES=320
MAX_MATCHES=256
CREDIT=65536

def demand(a,m,t,wide):
    return GD.proof_demand(a,m,t,WIDE if wide else GD.MAX_SEEDS,wide)

def raw(a,path):return a.datum((3,*(i+1 for i in path)))

def spine(a,m,d,cap):
    g,seeds,_,ty=GD.parts(a,m,d,cap)
    focus,_,body=g.args
    holes=IF.sites(m,body,focus)
    if len(holes)!=1:raise Invalid('cut requires single focus occurrence')
    hole=holes[0]
    if not 2<=len(hole)<=cap:raise Invalid('cut focus depth')
    rows=[]
    for i,pos in enumerate(hole):
        path=hole[:i];node=Q.at(body,path)
        if len(node.args)!=2 or pos not in (0,1) or node.op[5:] not in E.SIGNATURES:raise Invalid('cut binary context')
        port=raw(a,(*path,1-pos))
        # Each boundary port is the exact typed occurrence. No numeric
        # conclusions cross the interface; literal-only ports in CP54.
        if a.call('goal/source',port,ty) not in seeds or GD.at(g,a.value(port)).op!='term/const':
            raise Invalid('cut unresolved literal port')
        rows.append(a.call('cut/context',node.children[0],a.atom(pos),port,a.datum(path)))
    return rows[0],tuple(rows[1:]),hole

def source_graph(a,m,e):
    if e.op in ('definition/choice-origin-single','definition/choice-origin-graph'):
        return GI.compile_origin(a,m,e)
    if e.op=='definition/choice-origin-cut':
        cat,receipt=O.need(e.args[3],'cut/use',2)
        ex,es=CL.catalogue_parts(cat)
        from . import durable_fragments as DF
        if CL.cut_origin(a,m,e.args[2],e.args[3],ex,es,DF.catalogue_bundles(cat)) is not e:raise Invalid('cut source origin')
        p=receipt.args[0];t,d,code=p.args[:3]
        return GI.compile_checked(a,m,e,t,code,d,WIDE if p.args[7].atom else GD.MAX_SEEDS)
    raise Invalid('cut requires consumed graph-compatible construction')

def code_children(node):
    if node.op!='choice/make' or node.args[0].atom!='apply' or len(node.args[1].args)!=3:raise Invalid('cut binary constructor')
    return node.args[1].args[1:]

def code_sites(m,code,path=()):
    m.pay('cut_code_visit')
    yield path,code
    if code.op!='choice/project':
        for i,ch in enumerate(code_children(code)):yield from code_sites(m,ch,(*path,i))

def trace(a,m,g,index,stop):
    nodes=g.args[4].args;rows={}
    for _ in range(GI.MAX_NODES):
        m.pay('cut_trace_visit')
        node=nodes[index];_,rule,site,edges,_=node.args
        if rule.atom==stop:return rows,index
        if rule.atom!='elementary-replace' or len(edges.args)!=1:raise Invalid('cut source trace')
        path=a.value(site)
        if path in rows:raise Invalid('cut repeated source redex')
        rows[path]=index;index=edges.args[0].atom
    raise Invalid('cut trace bound')

def compile_origin(a,m,e):
    g=source_graph(a,m,e);d=g.args[1];cap=WIDE if len(d.args[1].args)>GD.MAX_SEEDS else GD.MAX_SEEDS
    relation,layers,hole=spine(a,m,d,cap)
    root=g.args[4].args[g.args[5].atom];edges=root.args[3]
    if root.args[1].atom!='exists-intro' or len(edges.args)!=2:raise Invalid('cut source root')
    mr,member=trace(a,m,g,edges.args[0].atom,'integer-member')
    br,truth=trace(a,m,g,edges.args[1].atom,'truth')
    if () not in br:raise Invalid('cut source relation')
    code=e.args[1].args[1].args[1].args[0]
    sites=dict(code_sites(m,code))
    hits=[p for p,n in sites.items() if n.op=='choice/project' and n.args[0] is relation.args[2]]
    if len(hits)!=1:raise Invalid('cut input projection')
    portpath=hits[0];cuts=[];cursor=0;seen_m=set();seen_b=set()
    # Walk from initial result projection outwards through observed recipe
    # dependencies. A sibling subtree can consume several forward contexts.
    for depth in range(len(portpath)-1,-1,-1):
        prefix=portpath[:depth];pos=portpath[depth];node=sites[prefix]
        sibling=code_children(node)[1-pos]
        support=[x.args[0] for _,x in code_sites(m,sibling) if x.op=='choice/project']
        window=layers[cursor:cursor+len(support)]
        if not support or len(window)!=len(support) or set(support)!={r.args[2] for r in window}:raise Invalid('cut nonconsecutive dependency')
        index={r.args[2]:i for i,r in enumerate(window)}
        # Preserve nested sibling constructor nodes, abstract only actual
        # projection registers and the incoming result's exact port.
        def abstract(n):
            if n.op=='choice/project':
                if n.args[0] not in index:raise Invalid('cut foreign projection')
                return a.call('cut/port',a.atom(index[n.args[0]]))
            k,ch=n.args;return a.call('choice/make',k,a.seq(ch.args[0],*(abstract(x) for x in ch.args[1:])))
        k,ch=node.args;xs=[None,None];xs[pos]=a.call('cut/input');xs[1-pos]=abstract(sibling)
        template=a.call('choice/make',k,a.seq(ch.args[0],*xs))
        selected=[prefix,*[(*prefix,1-pos,*p) for p,n in code_sites(m,sibling) if n.op!='choice/project']]
        # Each constructor operation is witnessed by both original premise
        # traces. Preserve observed order, not an inferred numerical value.
        def schedule(rows,base,seen):
            paths={(*base,*p):p[len(prefix):] for p in selected}
            if not set(paths)<=set(rows):raise Invalid('cut unchecked constructor')
            out=[]
            for p,i in rows.items():
                if p not in paths:continue
                seen.add(p);out.append(a.call('cut/site',a.datum(paths[p]),a.atom(i)))
            return a.seq(*out)
        ms=schedule(mr,(0,),seen_m);bs=schedule(br,hole,seen_b)
        forward=[]
        for r in window:
            p=a.value(r.args[3])
            if p not in br:raise Invalid('cut unchecked forward context')
            seen_b.add(p);forward.append(a.atom(br[p]))
        cuts.append(a.call('definition/graph-cut',g,relation.args[0],a.seq(*window),template,a.atom(pos),ms,bs,a.seq(*forward)))
        cursor+=len(window)
    if cursor!=len(layers) or seen_m!=set(mr) or seen_b|{()}!=set(br):raise Invalid('cut incomplete observed trace')
    return a.call('definition/cut-bundle',g,a.seq(*cuts),a.atom(member),a.atom(br[()]),a.atom(truth))

def instantiate(a,m,template,code,window):
    m.pay('cut_port_bind')
    if template.op=='cut/input':return code
    if template.op=='cut/port':
        i=template.args[0].atom
        return a.call('choice/project',window[i].args[2])
    k,ch=O.need(template,'choice/make',2)
    return a.call('choice/make',k,a.seq(ch.args[0],*(instantiate(a,m,x,code,window) for x in ch.args[1:])))

def build_nodes(a,m,chosen,body_bundle,member_bundle,hole):
    """Rewire actual source rule/return controls into a new proof DAG.
    Nodes include exact source graph and node index; target paths and
    child indices are newly bound. No target result is precomputed.
    """
    nodes=[];cache={}
    def node(g,i,path,children):
        m.pay('cut_graph_link')
        src=g.args[4].args[i]
        n=a.call('cut/proof-node',g,a.atom(i),a.datum(path),a.datum(tuple(children)))
        if n in cache:return cache[n]
        j=len(nodes);nodes.append(n);cache[n]=j;return j
    def copy(g,i):
        src=g.args[4].args[i];rule,path,edges=src.args[1:4]
        return node(g,i,a.value(path),[copy(g,k.atom) for k in edges.args])
    mg,_,mi,_,_=member_bundle.args
    member=copy(mg,mi.atom)
    bg,_,_,ri,ti=body_bundle.args
    body=node(bg,ri.atom,(),(copy(bg,ti.atom),))
    # Source windows cover outer-to-inner context positions. Forward
    # premise checks reduce inner-to-outer after witness reconstruction.
    fwd=[];ms=[];bs=[]
    for cut,window in chosen:
        g,_,_,_,pos,mem,bod,f=cut.args
        pos=pos.atom
        ms=[(sg,i,(pos,*p)) for sg,i,p in ms]+[(g,r.args[1].atom,a.value(r.args[0])) for r in mem.args]
        bs=[(sg,i,(pos,*p)) for sg,i,p in bs]+[(g,r.args[1].atom,a.value(r.args[0])) for r in bod.args]
        fwd.extend((g,i.atom,a.value(r.args[3])) for i,r in zip(f.args,window))
    for g,i,p in sorted(fwd,key=lambda r:len(r[2])):body=node(g,i,p,(body,))
    for g,i,p in reversed(bs):body=node(g,i,(*hole,*p),(body,))
    for g,i,p in reversed(ms):member=node(g,i,(0,*p),(member,))
    root=node(bg,bg.args[5].atom,(),(member,body))
    return a.seq(*nodes),a.atom(root)

def plans(a,m,t,cat,wide=False):
    d=demand(a,m,t,wide)
    if d is None:return a.seq()
    cap=WIDE if wide else GD.MAX_SEEDS
    try:relation,layers,hole=spine(a,m,d,cap)
    except Invalid:return a.seq()
    _,entries=CL.catalogue_parts(cat);bundles=[];pool=[]
    for e in entries:
        if e.args[2].args[0] is t.args[0]:continue
        if e.op not in ('definition/choice-origin-single','definition/choice-origin-graph','definition/choice-origin-cut'):continue
        try:b=compile_origin(a,m,e)
        except Invalid:continue
        sg=b.args[0].args[1].args[0]
        # Leave entire matching topologies to CP53, not this producer.
        if GI.align(m,sg.args[1],t.args[0].args[1],1) and GI.align(m,sg.args[2],t.args[0].args[2],1):return a.seq()
        bundles.append(b)
        pool.extend(c for c in b.args[1].args if c.args[1] is relation.args[0])
        if len(pool)>=MAX_CUTS:break
    if not pool:return a.seq()
    members=[b for b in bundles if GI.align(m,b.args[0].args[1].args[0].args[1],t.args[0].args[1],1)]
    bodies=[b for b in bundles if b.args[1].args and b.args[1].args[0].args[1] is relation.args[0]]
    if not members or not bodies:return a.seq()
    # Enumerate bounded complete port connections; exact operand position
    # is evidence, not an algebraic law. Wrong hypotheses can be refused.
    found=[];visits=0
    def go(i,code,used,penalty):
        nonlocal visits
        if visits>=MAX_MATCHES:return
        visits+=1;m.pay('cut_alignment_trial')
        if i==len(layers):
            if len(used)>=2:found.append((penalty,len(used),code,used))
            return
        for cut in pool:
            window=layers[i:i+len(cut.args[2].args)]
            if len(window)!=len(cut.args[2].args):continue
            old=cut.args[2].args
            for aligned in permutations(window):
                m.pay('cut_alignment_match')
                if any(x.args[0] is not y.args[0] for x,y in zip(old,aligned)):continue
                p=penalty+sum(x.args[1] is not y.args[1] for x,y in zip(old,aligned))
                go(i+len(window),instantiate(a,m,cut.args[3],code,aligned),(*used,(cut,aligned)),p)
    go(0,a.call('choice/project',relation.args[2]),(),0)
    result=[];seen=set()
    for _,_,code,chosen in sorted(found,key=lambda x:x[:2]):
        if code in seen:continue
        try:w=GD.verify_code(a,m,d,code,widen=True,source_cap=cap)
        except Invalid:continue
        seen.add(code)
        nodes,root=build_nodes(a,m,chosen,bodies[0],members[0],hole)
        links=a.seq(*(a.call('cut/link',c,a.seq(*win)) for c,win in chosen))
        result.append(a.call('cut/plan',t,d,code,w,links,nodes,root,a.atom(wide)))
        if len(result)>=MAX_PLANS:break
    return a.seq(*result)

def initial(a,ps):return a.call('worklet/cut-transfer',ps,a.atom(0),a.seq(),a.seq(),a.seq(),a.atom(0))
def request(a,i,q):return a.call('cut/request',i,q)

def advance(a,m,s):
    ps,i,stack,memo,failed,steps=O.need(s,'worklet/cut-transfer',6)
    if i.atom>=len(ps.args):return 'exhausted',s,a.atom(None)
    p=ps.args[i.atom];t,d,code,w,links,nodes,root,wide=p.args
    def state(st,mm=memo.args,bad=failed.args,index=i.atom,n=steps.atom+1):
        return a.call(s.op,ps,a.atom(index),a.seq(*st),a.seq(*mm),a.seq(*bad),a.atom(n))
    def refuse(req,reason):
        obs=a.call('cut/refusal',p,req,a.atom(reason))
        return 'refused',state((),(),(*failed.args,obs),i.atom+1,0),obs
    if steps.atom>=MAX_SLICES:return refuse(s,'cut slice bound')
    if not stack.args:
        req=request(a,root,t);return 'active',state((req,)),a.call('cut/start',p,req)
    f=stack.args[-1];idx,q=f.args[:2];g,j,path,edges=nodes.args[idx.atom].args
    src=g.args[4].args[j.atom];rule=src.args[1]
    if q.args[1] is not C.empty(a):return refuse(f,'cut foreign scope')
    if f.op=='cut/request':
        old=next((r for r in memo.args if r.args[:2]==(idx,q)),None)
        if old is not None:return 'active',state((*stack.args[:-1],a.call('cut/ready',idx,q,old.args[2]))),a.call('cut/shared-return',f,old)
        try:
            if rule.atom=='exists-intro':
                if q is not t:raise Invalid('cut foreign root')
                pl=a.seq(w)
            elif rule.atom=='elementary-replace':
                # Rebound site must have the exact observed local head.
                observed=Q.at(src.args[0].args[0],a.value(src.args[2]))
                selected=Q.at(q.args[0],a.value(path))
                if observed.children[0] is not selected.children[0]:raise Invalid('cut local head mismatch')
                pl=Q.local_prepare(a,m,q.args[0],rule,path).args[0]
            else:pl=a.seq()
            needs=C.checked_premises(a,m,q,rule.atom,pl.args)
            if len(needs)!=len(edges.args):raise Invalid('cut dependency arity')
        except Invalid as exc:return refuse(f,str(exc))
        checked=a.call('cut/checked-request',idx,q,pl,a.seq(*needs),a.seq())
        return 'active',state((*stack.args[:-1],checked)),checked
    if f.op=='cut/ready':
        result=f.args[2]
        if len(stack.args)==1:
            if q is not t:raise Invalid('cut root binding')
            C.replay(a,m,t,result.args[2])
            receipt=a.call('cut/execution',p,memo,result.args[2])
            return 'checked',receipt,a.call('cut/root-return',f,receipt)
        parent=stack.args[-2];pi,pq,pl,needs,done=parent.args;k=len(done.args)
        if needs.args[k] is not q or nodes.args[pi.atom].args[3].args[k] is not idx:raise Invalid('cut foreign child return')
        nxt=a.call(parent.op,pi,pq,pl,needs,a.seq(*done.args,result))
        return 'active',state((*stack.args[:-2],nxt)),a.call('cut/dependency-return',parent,result)
    _,_,pl,needs,done=O.need(f,'cut/checked-request',5)
    k=len(done.args)
    if k<len(needs.args):
        req=request(a,edges.args[k],needs.args[k])
        return 'active',state((*stack.args,req)),a.call('cut/dependency-request',f,req)
    if C.checked_premises(a,m,q,rule.atom,pl.args)!=needs.args or tuple(r.args[0] for r in done.args)!=needs.args:raise Invalid('cut return binding')
    proof=C.proof(a,q,rule.atom,pl.args,tuple(r.args[2] for r in done.args))
    result=a.call('task/result',q,C.result_value(a,q),proof)
    row=a.call('cut/memo',idx,q,result)
    return 'active',state((*stack.args[:-1],a.call('cut/ready',idx,q,result)),(*memo.args,row)),a.call('cut/checked-return',f,row)

def validate(a,m,t,cat,target,wide):
    ps=plans(a,m,t,cat,wide)
    if target.args[0] is not ps or not ps.args:raise Invalid('checkpoint cut plans')
    s=initial(a,ps)
    for _ in range((MAX_SLICES+2)*len(ps.args)+1):
        if s is target:return s
        kind,s,_=advance(a,m,s)
        if kind in ('checked','exhausted'):break
    raise Invalid('checkpoint cut prefix')

def execute(a,m,t,cat,plan):
    if plan not in plans(a,m,t,cat,plan.args[7].atom).args:raise Invalid('cut foreign plan')
    s=initial(a,a.seq(plan))
    for _ in range(MAX_SLICES+2):
        kind,s,_=advance(a,m,s)
        if kind=='checked':return s
        if kind!='active':raise Invalid('cut execution refused')
    raise Invalid('cut execution bound')
