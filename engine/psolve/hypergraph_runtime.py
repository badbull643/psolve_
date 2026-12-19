"""CP56: checked multi-site rewrite hyperedges and shared return registers.

One bounded resumable worklet step checks a local dependency hyperedge or
returns a standard proof. Equal closed redexes share a prepared result,
but each occurrence's lifted premise is checked by the unchanged kernel.
The final proof is the original ordinary root, never a new hypergraph axiom.
"""
from . import base_objects as O, scoped_proof as C, proof_rules as Q
from . import cold_runtime as CR
from .program_kernel import Invalid

MAX_SLICES=4096
MAX_TRIAL=48
MAX_EXTENDED=96
MAX_DEPTH=48
MAX_FANOUT=16
MAX_RETURNS=64

def frame(a,t):
    return a.call('hyper/frame',t,a.seq(),a.seq())

def attempt(a,recipe,needs,done,frames,cache,z,limit):
    return a.call('hyper/attempt',recipe,needs,a.seq(*done),a.seq(*frames),a.seq(*cache),a.atom(z),a.atom(limit))

def state(a,space,i,active,n):
    return a.call('worklet/hyper-search',space,a.atom(i),active,a.atom(n))

def initial(a,space):return state(a,space,0,a.atom(None),0)

def edge(a,t,rule,pl,needs):
    return a.call('hyper/proof-edge',t,rule,pl,a.seq(*needs))

def prepare(a,m,t,req,cache):
    _,r,path=req.args;g,c=C.goal_context(a,t)
    if c is not C.empty(a):raise Invalid('hyper-return scope')
    if r.atom!='elementary-replace':
        pl,sub=Q.local_prepare(a,m,g,r,path).args
        return (edge(a,t,r,pl,tuple(C.task(a,u,c) for u in sub.args)),),cache,a.atom(None),False
    p=a.value(path);selected=Q.at(g,p);hit=None
    for row in cache:
        m.pay('hyper_return_lookup')
        if row.args[:2]==(selected,c):hit=row;break
    if hit is None:
        pl,sub=Q.local_prepare(a,m,g,r,path).args
        result=pl.args[1]
        hit=a.call('hyper/return',selected,c,result,t,req,pl,sub)
        stored=(*cache,hit) if len(cache)<MAX_RETURNS else cache
        first=tuple(C.task(a,u,c) for u in sub.args)
        reused=False
    else:
        result=hit.args[2];stored=cache;pl=a.seq(path,result)
        first=C.checked_premises(a,m,t,r.atom,pl.args)
        reused=True
    if len(first)!=1:raise Invalid('hyper rewrite dependency arity')
    es=[edge(a,t,r,pl,first)];current=first[0]
    # Exact identity fan-out: paths are disjoint because immutable syntax
    # cannot contain itself; every placement consumes its own checked edge.
    paths=[]
    for where,n in Q.sites(g):
        m.pay('hyper_fanout_scan')
        if n is selected and where!=p:
            paths.append(where)
            if len(paths)>=MAX_FANOUT-1:break
    for where in paths:
        if Q.at(current.args[0],where) is not selected:raise Invalid('hyper placement changed')
        payload=a.seq(a.datum(where),result)
        needs=C.checked_premises(a,m,current,r.atom,payload.args)
        if len(needs)!=1:raise Invalid('hyper fanout arity')
        es.append(edge(a,current,r,payload,needs));current=needs[0]
    return tuple(es),stored,hit,reused

def advance(a,m,s):
    space,ix,active,step=O.need(s,'worklet/hyper-search',4)
    i=ix.atom;n=step.atom+1;none=a.atom(None);t,_,recipes=space.args
    if i>=len(recipes.args) or n>MAX_SLICES:return 'exhausted',s,none
    def out(kind,act,obs,index=i):
        return kind,state(a,space,index,act,n),obs
    if active is none:
        recipe=recipes.args[i]
        needs=a.seq(*C.checked_premises(a,m,t,'exists-intro',(recipe.args[1],)))
        if not needs.args:raise Invalid('hyper empty root needs')
        return out('active',attempt(a,recipe,needs,(),(frame(a,needs.args[0]),),(),0,MAX_TRIAL),
                   a.call('hyper/start',t,recipe,needs))
    recipe,needs,done,stack,ret,steps,limit=O.need(active,'hyper/attempt',7)
    fs=stack.args;cache=ret.args;results=done.args;z=steps.atom+1
    cur,edges,children=fs[-1].args
    def act(frames=fs,rs=results,cs=cache,b=limit.atom):
        return attempt(a,recipe,needs,rs,frames,cs,z,b)
    def refuse(obs):return out('refused',none,a.call('hyper/refusal',recipe,cur,obs),i+1)
    if len(fs)>MAX_DEPTH:return refuse(a.symbol('depth-bound'))
    if z>limit.atom:
        # Purchase only after actual completed root premise and a live
        # admitted chain. One fixed ceiling; observed progress, not a
        # mathematical confidence score or learned global allocation.
        if limit.atom==MAX_TRIAL and results and any(f.args[1].args for f in fs):
            m.pay('hyper_continuation_purchase')
            return out('active',act(b=MAX_EXTENDED),a.call('hyper/purchase',recipe,done,stack,a.atom(MAX_EXTENDED)))
        return refuse(a.symbol('slice-bound'))
    if not edges.args:
        refused=[]
        def choices():
            offered=set()
            if len(space.args[1].args)==9:
                from . import hypergraph_programs as GP
                for req,interface in GP.proof_requests(a,m,space.args[1],cur):
                    offered.add(req);yield req,interface
            for req in CR.requests(a,m,cur,a.seq(),False).args:
                if req not in offered:yield req,none
        for req,interface in choices():
            try:es,cs,shared,hit=prepare(a,m,cur,req,cache)
            except Invalid as exc:
                refused.append(a.call('hyper/request-refused',req,a.atom(str(exc))));continue
            deps=es[-1].args[3].args
            if any(q in tuple(f.args[0] for f in fs) for q in deps):return refuse(a.symbol('cycle'))
            updated=a.call('hyper/frame',cur,a.seq(*es),a.seq())
            newfs=(*fs[:-1],updated,*((frame(a,deps[0]),) if deps else ()))
            return out('active',act(frames=newfs,cs=cs),
                 a.call('hyper/admitted',req,a.seq(*refused),a.seq(*es),shared,a.atom(hit),*((interface,) if interface is not none else ())))
        return refuse(a.seq(*refused))
    deps=edges.args[-1].args[3].args
    if len(children.args)!=len(deps):raise Invalid('hyper incomplete return vector')
    ps=children.args
    # Reconstitute the original proof chain in exact reverse dependency order.
    for e in reversed(edges.args):
        q,r,pl,ds=e.args
        if len(ps)!=len(ds.args):raise Invalid('hyper proof arity')
        ps=(C.proof(a,q,r.atom,pl.args,ps),)
    proof=ps[0]
    if len(fs)>1:
        parent,pe,pr=fs[-2].args;needed=pe.args[-1].args[3].args
        if needed[len(pr.args)] is not cur:raise Invalid('hyper foreign return')
        pr=a.seq(*pr.args,proof);pf=a.call('hyper/frame',parent,pe,pr)
        nextfs=(*fs[:-2],pf,*((frame(a,needed[len(pr.args)]),) if len(pr.args)<len(needed) else ()))
        return out('active',act(frames=nextfs),a.call('hyper/local-return',cur,proof))
    if cur is not needs.args[len(results)]:raise Invalid('hyper foreign premise')
    results=(*results,proof)
    if len(results)==len(needs.args):
        root=C.proof(a,t,'exists-intro',(recipe.args[1],),results);C.replay(a,m,t,root)
        return 'checked',a.call('occurrence/execution',t,space.args[1],root,recipe),a.call('hyper/winner',recipe,needs,root)
    return out('active',act(frames=(frame(a,needs.args[len(results)]),),rs=results),a.call('hyper/premise-return',cur,proof))

def validate(a,m,space,s):
    sp,_,_,n=O.need(s,'worklet/hyper-search',4)
    if sp is not space or type(n.atom) is not int or not 0<=n.atom<=MAX_SLICES:raise Invalid('hyper checkpoint bound')
    cur=initial(a,space)
    for _ in range(n.atom):
        st,cur,_=advance(a,m,cur)
        if st not in ('active','refused'):raise Invalid('hyper checkpoint past terminal')
    if cur is not s:raise Invalid('hyper checkpoint changed prefix')
