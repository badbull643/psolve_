"""V17 recursive AND/OR obligation profiles on *observed B proof edges*.

Open frontier leaves are requests, not hypotheses admitted into a proof.
The scenario bits index subsets of these exact requests, never assignments
to mathematical variables. No semantic consequence/finite-domain oracle.
"""
from . import base_objects as O, scoped_proof as C, support_tasks as S, proof_rules as Q
from .program_kernel import Invalid

MAX_EDGES=64
MAX_NODES=64
MAX_BOUNDARY=6
MAX_SOURCES=8
MAX_PENDING=16
MAX_OFFERS=2
MAX_PLANS=2

def edge_parts(a,e):
    g,r,p,ns=O.need(e,e.op,4)
    if r.kind!='symbol' or p.kind!='tuple' or ns.kind!='tuple':raise Invalid('information edge shape')
    if e.op=='evidence/inference':
        return C.task(a,g),r,p,tuple(C.task(a,n) for n in ns.args)
    if e.op=='evidence/inference-scoped':
        return g,r,p,ns.args
    raise Invalid('information foreign edge')

def slice_graph(a,m,anchor,graph):
    es,dropped=O.need(graph,'evidence/observed-graph',2)
    if es.kind!='tuple' or type(dropped.atom) is not int or dropped.atom<0:raise Invalid('information graph')
    index={}
    for e in es.args:
        m.pay('information_slice_scan')
        t,r,p,ns=edge_parts(a,e)
        index.setdefault(t,[]).append((e,ns))
    nodes={anchor:None};selected=set();todo=[anchor]
    while todo:
        t=todo.pop()
        for e,ns in index.get(t,()):
            m.pay('information_slice_edge',1+len(ns));selected.add(e)
            if len(selected)>MAX_EDGES:return None
            for n in ns:
                if n not in nodes:
                    nodes[n]=None;todo.append(n)
                    if len(nodes)>MAX_NODES:return None
    boundary=tuple(t for t in nodes if t is not anchor and t not in index)
    if len(boundary)>MAX_BOUNDARY:return None
    return a.call('evidence/observed-graph',a.seq(*(e for e in es.args if e in selected)),dropped),tuple(nodes),boundary

def row_parts(a,row,anchor,edges):
    edge,k,reason=O.need(row,'information/blocked',3)
    if edge not in edges or type(k.atom) is not int or reason.kind!='atom' or reason.atom!='all available bounded alternatives exhausted':
        raise Invalid('information blocked receipt')
    t,r,p,needs=edge_parts(a,edge)
    if t is not anchor or not 0<=k.atom<len(needs):raise Invalid('information blocked scope')
    return needs[k.atom]

def parts(a,t):
    anchor,graph,blocked,sources,failed=O.need(t,'task/information',5)
    O.need(anchor,'task/prove',2);C.validate_task(a,anchor)
    edges,dropped=O.need(graph,'evidence/observed-graph',2)
    if edges.kind!='tuple' or not 2<=len(edges.args)<=MAX_EDGES or len(set(edges.args))!=len(edges.args) or type(dropped.atom) is not int or dropped.atom<0:
        raise Invalid('information graph cap')
    if blocked.kind!='tuple' or len(blocked.args)!=2:
        raise Invalid('information requires distinct observed routes')
    ends=tuple(row_parts(a,r,anchor,edges.args) for r in blocked.args)
    left,right=(row.args[0] for row in blocked.args)
    same=left.args[1] is right.args[1]
    distinct_choices=same and left.args[1].atom=='exists-intro' and left.args[2] is not right.args[2]
    if (same and not distinct_choices) or ends[0] is ends[1]:raise Invalid('information identical blocked control or task')
    if sources.kind!='tuple' or len(sources.args)>MAX_SOURCES or failed.kind!='tuple' or len(failed.args)>MAX_BOUNDARY or len(set(failed.args))!=len(failed.args):
        raise Invalid('information source cap')
    for r in sources.args:
        q,v,p=O.need(r,'task/result',3)
        if q.op!='task/prove' or v is not C.result_value(a,q):raise Invalid('information source result')
    return anchor,graph,blocked,sources,failed,ends

def verify_sources(a,m,t,memo):
    anchor,graph,blocked,sources,failed,ends=parts(a,t)
    s=slice_graph(a,m,anchor,graph)
    if s is None or s[0] is not graph:raise Invalid('information graph not exact root slice')
    _,nodes,boundary=s
    if not set(failed.args)<=set(boundary):raise Invalid('information failed leaves')
    seen=set()
    for r in sources.args:
        q,v,p=r.args
        if q in seen or q not in nodes or q is anchor or memo.get(q) is not r:raise Invalid('information source not actual checked result')
        seen.add(q);C.replay(a,m,q,p)
    if seen.intersection(failed.args):raise Invalid('checked source marked failed')
    return nodes,tuple(q for q in boundary if q not in seen)

def family(a,boundary,mask):
    return a.seq(*(q for i,q in enumerate(boundary) if mask&(1<<i)))

def goal_profile(a,m,q,boundary,bits):
    n=1<<len(boundary);full=n-1
    supports=[];cuts=[]
    for mask in range(n):
        m.pay('information_family_test',1+len(boundary))
        if bits&(1<<mask) and all(not (bits&(1<<(mask^(1<<i)))) for i in range(len(boundary)) if mask&(1<<i)):
            supports.append(mask)
        # Minimal banned families. Require positive open baseline; no
        # inference from its absence. Never label banning the queried task.
        if mask and q not in boundary and bits&(1<<full) and not bits&(1<<(full^mask)) and all(bits&(1<<((full^mask)|(1<<i))) for i in range(len(boundary)) if mask&(1<<i)):
            cuts.append(mask)
    sort=lambda xs:sorted(xs,key=lambda z:(z.bit_count(),z))
    label='observed-checked-route' if bits&1 else 'open-boundary' if q in boundary else 'conditional-route' if bits&(1<<full) else 'no-observed-route'
    return a.call('information/goal-profile',q,a.symbol(label),a.seq(*(family(a,boundary,z) for z in sort(supports))),a.seq(*(family(a,boundary,z) for z in sort(cuts))))

def transport_links(a,m,boundary,sources):
    # Checked equality plus an exact V121 site transport between two
    # *different* demanded representations is evidence of a bridge, not
    # permission to merge their tasks or reuse either truth value.
    out=[]
    for record in sources:
        eq,c=C.goal_context(a,record.args[0])
        if eq.op!='term/eq':continue
        for left in boundary:
            g,d=C.goal_context(a,left)
            if d is not c:continue
            for path,part in Q.sites(g):
                m.pay('information_transport_site')
                if not path:continue
                for direction in (0,1):
                    if eq.args[direction] is not part:continue
                    try:alt=C.transport(a,m,g,eq,path,direction)
                    except Invalid:continue
                    right=C.task(a,alt,c)
                    if right is left or right not in boundary:continue
                    link=a.call('information/transport-link',record,left,right,a.datum(path),a.atom(direction))
                    if link not in out:out.append(link)
                    if len(out)>=MAX_SOURCES:return tuple(out)
    return tuple(out)

def compute(a,m,t,memo):
    anchor,graph,blocked,sources,failed,ends=parts(a,t)
    nodes,boundary=verify_sources(a,m,t,memo)
    legal=tuple(S.legal_edges(a,m,graph))
    n=1<<len(boundary);universe=(1<<n)-1;have=dict.fromkeys(nodes,0)
    heads={q for q,r,p,ns in legal}
    for r in sources.args:
        if r.args[0] not in heads:have[r.args[0]]=universe
    for i,q in enumerate(boundary):
        for mask in range(n):
            m.pay('information_open_scenario')
            if mask&(1<<i):have[q]|=1<<mask
    # V17.batch, generalized only over admitted exact proof-task edges.
    # Charge every structural scenario and premise in the vector pass.
    for _ in range(len(nodes)+1):
        changed=False
        for q,r,p,needs in legal:
            m.pay('information_scenario_edge',n*(1+len(needs)))
            bits=universe
            for x in needs:bits&=have[x]
            new=have[q]|bits
            if new!=have[q]:have[q]=new;changed=True
        if not changed:break
    else:raise Invalid('information closure bound')
    profiles=tuple(goal_profile(a,m,q,boundary,have[q]) for q in dict.fromkeys((anchor,*ends)))
    routes=[]
    for row in blocked.args:
        edge=row.args[0];_,_,_,ns=edge_parts(a,edge);bits=universe
        for q in ns:m.pay('information_route_contrast',n);bits&=have[q]
        routes.append(bits)
    contrast=a.call('information/route-contrast',blocked,a.seq(*(a.atom(z) for z in routes)),
                    a.symbol('no-observed-alternative' if not any(routes) else 'same-observed-debt' if routes[0]==routes[1] else 'different-observed-debt'))
    return a.call('evidence/open-information',t,a.seq(*boundary),a.seq(*profiles),contrast,a.seq(*transport_links(a,m,boundary,sources.args)))

def binding(a,t,p):
    bound,boundary,profiles,contrast,links=O.need(p,'evidence/open-information',5)
    if bound is not t or profiles.kind!='tuple' or not profiles.args or profiles.args[0].args[0] is not t.args[0] or boundary.kind!='tuple' or links.kind!='tuple':
        raise Invalid('foreign open-information result')
    return a.call('result/observed-open-information',p)

def plans(a,m,t,p):
    binding(a,t,p)
    anchor,graph,blocked,sources,failed,ends=parts(a,t)
    supports=p.args[2].args[0].args[2].args
    out=[]
    for support in supports:
        reqs=[];fresh=False
        for q in support.args:
            m.pay('information_plan_leaf')
            g,c=C.goal_context(a,q);chosen=q
            if q not in failed.args:fresh=True
            else:
                candidates=[]
                given,_=C.parts(a,c)
                for r in sources.args:
                    lift=r.args[0];h,d=C.goal_context(a,lift)
                    m.pay('information_lift_candidate')
                    if d is not c or h is g or h in given or h.op=='term/const':continue
                    linked=any(x.args[0] is r and q in x.args[1:3] for x in p.args[4].args)
                    candidates.append((0 if linked else 1 if h.op==g.op else 2,lift))
                if candidates:
                    lift=min(candidates,key=lambda z:z[0])[1]
                    chosen=C.return_task(a,q,lift);fresh=True
            reqs.append(chosen)
        # No repeated known bounded failure-only route. Empty support means
        # independently reconstruct a fully observed actual proof.
        if not fresh and support.args:continue
        out.append(a.call('information/plan',support,a.seq(*reqs)))
        if len(out)>=MAX_PLANS:break
    return a.seq(*out)

def record_proof(a,m,q,request,r,memo):
    if memo.get(request) is not r:raise Invalid('foreign information dependency')
    bound,v,p=O.need(r,'task/result',3)
    if bound is not request or C.claim_task(a,request) is not q or v is not C.result_value(a,request):raise Invalid('information dependency binding')
    C.replay(a,m,request,p)
    return p

def close_plan(a,m,t,plan,records,memo):
    anchor,graph,blocked,sources,failed,ends=parts(a,t)
    support,reqs=O.need(plan,'information/plan',2)
    if len(records)!=len(reqs.args) or len(support.args)!=len(reqs.args):raise Invalid('information unbound debt')
    proofs={q:record_proof(a,m,q,req,r,memo) for q,req,r in zip(support.args,reqs.args,records)}
    # No open source admitted here: every seed is an actual checked proof.
    legal=tuple(S.legal_edges(a,m,graph));heads={q for q,r,p,ns in legal}
    for r in sources.args:
        q=r.args[0]
        if q not in heads:proofs[q]=record_proof(a,m,q,q,r,memo)
    while True:
        changed=False
        for q,r,p,ns in legal:
            m.pay('information_checked_route',1+len(ns))
            if q in proofs or any(x not in proofs for x in ns):continue
            proofs[q]=C.proof(a,q,r,p,tuple(proofs[x] for x in ns));changed=True
        if anchor in proofs:
            C.replay(a,m,anchor,proofs[anchor]);return proofs[anchor]
        if not changed:raise Invalid('information plan failed to reconstruct checked root')

class Book:
    def __init__(self,a,m):
        self.a,self.m=a,m;self.pending={};self.offers=[];self.attempted=[]
    def observe(self,e,j,edge,k,reason):
        a=self.a;m=self.m;t=j.task
        if len(self.attempted)>=MAX_OFFERS or t in self.attempted or t.op!='task/prove' or j.lane not in ('primitive','context','compose','compose-revision') or reason!='unresolved' or any(q.args[0] is t for q in self.offers):return None
        r,p,needs=O.need(edge,'agenda/edge',3)
        # Compare distinct inference controls, not successive witness
        # instances or orders of a single local replacement. Those have
        # their own grammar, repair and equivalence economics. This cheap
        # applicability test uses the actually declared head table.
        if j.lane in ('compose','compose-revision') and r.atom!='exists-intro':return None
        if j.lane=='primitive':
            head=Q.HEADS.get(r.atom)
            if not isinstance(head,list) or sum(isinstance(h,list) and h[0]==head[0] for h in Q.HEADS.values())<2:return None
        old=self.pending.get(t)
        if old is None and j.lane=='context':
            # Context producers need an actual competing edge; unlike
            # primitive head tables they have no static alternative menu.
            jobs=e.agenda.groups[t].jobs
            m.pay('information_competing_control',len(jobs))
            if not any(w.kind=='edge' and w is not j and w.lane==j.lane and w.state.args[0].args[0] is not r
                       and w.state.args[0].args[0].atom!='elementary-replace' for w in (e.agenda.jobs[x] for x in jobs)):
                return None
        elif old is not None and old.args[0].args[1] is r:
            if j.lane not in ('compose','compose-revision') or r.atom!='exists-intro' or old.args[0].args[2] is p:return None
        end=needs.args[k];failure=e.tasks.unresolved.get(end)
        if failure is None:return None
        # Check membership in the actual observed frontier, not just the
        # worklet's proposed edge. Avoid reconstructing a dropped edge.
        if e.tasks.context(t) is C.empty(a) and r.atom in Q.HEADS:
            observed=a.call('evidence/inference',e.tasks.goal(t),r,p,a.seq(*(e.tasks.goal(q) for q in needs.args)))
        else:observed=a.call('evidence/inference-scoped',t,r,p,needs)
        if observed not in e.frontier.edges:return None
        row=a.call('information/blocked',observed,a.atom(k),failure)
        if old is None:
            if len(self.pending)<MAX_PENDING:self.pending[t]=row
            return None
        if old.args[0] is observed:return None
        prior=row_parts(a,old,t,e.frontier.edges)
        if prior is end:return None
        if prior not in e.tasks.unresolved:
            self.pending[t]=row;return None
        # At most one attempt per anchor, even when a bounded slice declines.
        del self.pending[t];self.attempted.append(t)
        sliced=slice_graph(a,m,t,e.frontier.snapshot())
        if sliced is None:return None
        graph,nodes,boundary=sliced
        if old.args[0] not in graph.args[0].args or observed not in graph.args[0].args:return None
        sources=tuple(e.tasks.memo[q] for q in nodes if q is not t and q.op=='task/prove' and q in e.tasks.memo)[:MAX_SOURCES]
        failed=tuple(q for q in boundary if q in e.tasks.unresolved)
        q=a.call('task/information',t,graph,a.seq(old,row),a.seq(*sources),a.seq(*failed))
        parts(a,q);self.offers.append(q);return q
    def snapshot(self):
        a=self.a
        return a.call('information/book',a.seq(*(a.seq(t,r) for t,r in self.pending.items())),a.seq(*self.offers),a.seq(*self.attempted))
    @classmethod
    def restore(cls,a,m,s,frontier,memo):
        o=cls(a,m);pending,offers,attempted=O.need(s,'information/book',3)
        if pending.kind!='tuple' or offers.kind!='tuple' or attempted.kind!='tuple' or len(pending.args)>MAX_PENDING or len(offers.args)>MAX_OFFERS or len(attempted.args)>MAX_OFFERS or len(set(attempted.args))!=len(attempted.args):
            raise Invalid('information book cap')
        o.attempted=list(attempted.args)
        for t in o.attempted:O.need(t,'task/prove',2)
        for row in pending.args:
            t,r=row.args
            if t in o.pending or t in o.attempted:raise Invalid('duplicate pending information')
            row_parts(a,r,t,frontier.edges);o.pending[t]=r
        for q in offers.args:
            anchor,graph,*_=parts(a,q)
            if anchor not in o.attempted or anchor in o.pending or any(x.args[0] is anchor for x in o.offers):raise Invalid('duplicate information demand')
            # Ordered root-slice of historically retained observed edges.
            es,d=graph.args;selected=set(es.args)
            if d.atom>frontier.dropped or tuple(x for x in frontier.edges if x in selected)!=es.args:raise Invalid('foreign information snapshot')
            verify_sources(a,a,q,memo);o.offers.append(q)
        return o
