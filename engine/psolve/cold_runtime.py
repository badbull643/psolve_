"""CP51: cold rehearsal of ordinary typed construction candidates.

No inherited fragment, path matcher, inverse table, domain loop or evaluator.
The existing goal space supplies syntax; the original kernel supplies each
local inference. Rehearsal learns admission frequencies and observed
premise refusal per explicitly metered kernel unit. Refusal is local to
one attempt, never a negative theorem. Only fully replayed premise proofs
can be returned to the ordinary consuming TaskRuntime edge.
"""
from fractions import Fraction
from . import base_objects as O, scoped_proof as C, proof_rules as Q
from . import elementary as E, goal_construction as GD
from .program_kernel import Invalid
from .hypothesis_runtime import Count

MAX_SLICES=4096
MAX_TRIAL=48
MAX_DEPTH=16
MAX_REQUESTS=32
MAX_FEATURES=64
MAX_CREDIT=262144


def credit(space):
    # Supplied bounded scheduling opportunity, not a learned cost guarantee.
    return min(MAX_CREDIT,2048*len(space.args[2].args))


def initial(a,space,learn=True):
    return a.call('worklet/cold-search',space,a.atom(0),a.seq(),a.seq(),a.atom(None),a.atom(0),a.atom(learn))


def feature(a,t,rule,path):
    g=t.args[0]
    selected=Q.at(g,a.value(path)) if rule.atom=='elementary-replace' else g
    return a.call('cold/control',g.children[0],rule,path,selected.children[0])


def lookup(rows,key):
    for row in rows.args:
        if row.args[0] is key:return row.args[1:]
    return ()


def update(a,m,rows,key,*deltas):
    m.pay('cold_observation_update',1+len(rows.args))
    old=lookup(rows,key)
    if not old and len(rows.args)>=MAX_FEATURES:return rows
    vals=tuple((old[i].atom if old else 0)+x for i,x in enumerate(deltas))
    row=a.seq(key,*(a.atom(x) for x in vals))
    return a.seq(*(row if r.args[0] is key else r for r in rows.args),*((row,) if not old else ()))


def requests(a,m,t,controls,learn):
    g,c=C.goal_context(a,t)
    if c is not C.empty(a):raise Invalid('cold rehearsal scope')
    rows=[]
    for name,head in Q.HEADS.items():
        m.pay('cold_rule_choice')
        if name=='exists-intro' or isinstance(head,list) and head[0]!=g.op:continue
        if name=='elementary-replace':
            for path,part in Q.sites(g):
                m.pay('cold_site_choice')
                if part.op[5:] not in E.SIGNATURES or not all(u.op=='term/const' for u in part.args):continue
                rows.append((a.symbol(name),a.datum(path)))
                if len(rows)>=MAX_REQUESTS:break
        else:rows.append((a.symbol(name),a.datum(())))
        if len(rows)>=MAX_REQUESTS:break
    ranked=[]
    for i,(rule,path) in enumerate(rows):
        m.pay('cold_control_rank')
        k=feature(a,t,rule,path);old=lookup(controls,k)
        ranked.append((-(old[0].atom if old and learn else 0),i,a.call('cold/request',t,rule,path)))
    return a.seq(*(r[2] for r in sorted(ranked,key=lambda r:r[:2])))


def frame(a,m,t,controls,learn):
    return a.call('cold/frame',t,requests(a,m,t,controls,learn),a.atom(0),a.atom(None),a.seq())


def rank_premises(a,m,needs,stats,learn):
    rows=[]
    for i,t in enumerate(needs.args):
        m.pay('cold_premise_rank')
        old=lookup(stats,t.args[0].children[0])
        # Prefer the measured refusal per explicitly metered kernel unit.
        # Unobserved shapes tie in original premise order.
        score=Fraction(old[0].atom,max(1,old[2].atom)) if old else Fraction(0)
        rows.append((-score if learn else 0,i))
    return a.seq(*(a.atom(i) for _,i in sorted(rows)))


def attempt(a,recipe,needs,order,done,stack,price,slices):
    return a.call('cold/attempt',recipe,needs,order,a.seq(*done),a.seq(*stack),a.atom(price),a.atom(slices))


def state(a,space,cursor,controls,stats,active,steps,learn):
    return a.call('worklet/cold-search',space,a.atom(cursor),controls,stats,active,a.atom(steps),a.atom(learn))


def advance(a,m,s):
    """One local inference request or checked return; exact evidence emitted."""
    space,ix,controls,stats,active,step,policy=O.need(s,'worklet/cold-search',7)
    learn=policy.atom
    i=ix.atom;n=step.atom+1;none=a.atom(None);t,_,recipes=space.args
    if active.op=='cold/winner' or n>MAX_SLICES or i>=len(recipes.args):
        return 'exhausted',s,none
    def out(kind,act,obs,index=i):
        return kind,state(a,space,index,controls,stats,act,n,learn),obs
    if active is none:
        recipe=recipes.args[i]
        needs=a.seq(*C.checked_premises(a,m,t,'exists-intro',(recipe.args[1],)))
        order=rank_premises(a,m,needs,stats,learn)
        if not order.args:raise Invalid('cold empty root premise set')
        stack=(frame(a,m,needs.args[order.args[0].atom],controls,learn),)
        return out('active',attempt(a,recipe,needs,order,(),stack,0,0),
                   a.call('cold/start',t,recipe,a.atom(i),needs,order))
    recipe,needs,order,done,stack,price,slices=O.need(active,'cold/attempt',7)
    p=price.atom;z=slices.atom+1;frames=stack.args;results=done.args
    root_need=needs.args[order.args[len(results)].atom]
    current,queue,cur,edge,children=frames[-1].args
    def refused(req,reason):
        nonlocal stats
        stats=update(a,m,stats,root_need.args[0].children[0],1,0,p)
        return out('refused',none,a.call('cold/refusal',recipe,root_need,req,a.atom(reason),
                                        stack,done,a.atom(p)),i+1)
    if z>MAX_TRIAL or len(frames)>MAX_DEPTH:
        return refused(a.call('cold/bound',current),'local rehearsal bound')
    if edge is none:
        if cur.atom>=len(queue.args):
            return refused(a.call('cold/exhausted',current),'no admitted local continuation')
        req=queue.args[cur.atom];_,rule,path=req.args
        meter=Count(m)
        try:
            prepared=Q.local_prepare(a,meter,current.args[0],rule,path)
        except Invalid as exc:
            p+=meter.paid
            updated=a.call('cold/frame',current,queue,a.atom(cur.atom+1),none,children)
            return out('active',attempt(a,recipe,needs,order,results,(*frames[:-1],updated),p,z),
                       a.call('cold/request-refused',req,a.atom(str(exc)),a.atom(meter.paid)))
        p+=meter.paid
        # This is a checked inference interface, not yet a checked theorem.
        payload,sub=prepared.args
        sub=a.seq(*(C.task(a,g,C.empty(a)) for g in sub.args))
        if any(x in tuple(f.args[0] for f in frames) for x in sub.args):
            return refused(req,'cyclic local continuation')
        controls=update(a,m,controls,feature(a,current,rule,path),1)
        edge=a.call('agenda/edge',rule,payload,sub)
        updated=a.call('cold/frame',current,queue,cur,edge,children)
        fs=(*frames[:-1],updated)
        if sub.args:fs=(*fs,frame(a,m,sub.args[0],controls,learn))
        return out('active',attempt(a,recipe,needs,order,results,fs,p,z),
                   a.call('cold/request-admitted',req,edge,a.atom(meter.paid)))
    rule,payload,sub=edge.args
    if len(children.args)!=len(sub.args):raise Invalid('cold incomplete local frame')
    proof=C.proof(a,current,rule.atom,payload.args,children.args)
    if len(frames)>1:
        parent,pq,pc,pe,pr=frames[-2].args
        if pe is none or pe.args[2].args[len(pr.args)] is not current:raise Invalid('cold child return')
        pr=a.seq(*pr.args,proof);updated=a.call('cold/frame',parent,pq,pc,pe,pr)
        fs=(*frames[:-2],updated)
        if len(pr.args)<len(pe.args[2].args):fs=(*fs,frame(a,m,pe.args[2].args[len(pr.args)],controls,learn))
        return out('active',attempt(a,recipe,needs,order,results,fs,p,z),
                   a.call('cold/local-return',current,proof))
    # Replay the actual complete premise, even though every step was checked.
    C.replay(a,m,current,proof)
    if current is not root_need:raise Invalid('cold foreign premise return')
    stats=update(a,m,stats,current.args[0].children[0],0,1,p)
    results=(*results,a.seq(current,proof))
    obs=a.call('cold/premise-return',recipe,current,proof,a.atom(p))
    if len(results)==len(needs.args):
        bytask=dict(r.args for r in results)
        # Preserve original kernel premise order, independent of rehearsal order.
        proofs=a.seq(*(bytask[q] for q in needs.args))
        root=C.proof(a,t,'exists-intro',(recipe.args[1],),proofs.args)
        C.replay(a,m,t,root)
        winner=a.call('cold/winner',recipe,needs,proofs,root)
        return out('winner',winner,obs)
    fs=(frame(a,m,needs.args[order.args[len(results)].atom],controls,learn),)
    return out('active',attempt(a,recipe,needs,order,results,fs,0,z),obs)


def validate(a,m,space,s,learn):
    """Replay the exact deterministic search prefix, never trust saved controls."""
    fields=O.need(s,'worklet/cold-search',7)
    if fields[0] is not space or fields[6] is not a.atom(learn) or type(fields[5].atom) is not int or not 0<=fields[5].atom<=MAX_SLICES:
        raise Invalid('cold checkpoint scope or bound')
    cur=initial(a,space,learn)
    for _ in range(fields[5].atom):
        kind,cur,_=advance(a,m,cur)
        if kind=='exhausted':raise Invalid('cold checkpoint beyond search')
    if cur is not s:raise Invalid('cold checkpoint changed search prefix')
    return cur.args[4]


def winner_parts(a,s):
    win=s.args[4]
    return O.need(win,'cold/winner',4)
