"""Checked, task-relative reuse of observed B request interfaces.

V17 support closure and CP16/17 profile/representation outputs are
reusable when their full structural interface is preserved. No math
carrier, model, answer, proof or transport receipt is transferred.
Only the existing checked observed inference hypergraphs and their
incidence/coordinate profiles are compared.
"""
from . import base_objects as O, information_tasks as I, representation_tasks as RP, support_tasks as S
from .program_kernel import Invalid

MAX_SOURCES=4
MAX_USES=4

class Different(Invalid):
    """Verified interface does not align; ordinary analysis stays eligible."""


def actual(a,r,memo):
    t,v,p=O.need(r,'task/result',3)
    if memo.get(t) is not r:raise Invalid('interface source not actual checked receipt')
    if t.op=='task/information':expected=I.binding(a,t,p)
    elif t.op=='task/representation':expected=RP.binding(a,t,p)
    else:raise Invalid('unadmitted interface source')
    if v is not expected:raise Invalid('interface source result binding')
    return t,p


def information_shape(a,m,t,memo):
    anchor,graph,blocked,sources,failed,ends=I.parts(a,t)
    nodes,boundary=I.verify_sources(a,m,t,memo)
    index={q:i for i,q in enumerate(nodes)}
    legal=tuple(S.legal_edges(a,m,graph))
    heads={q for q,r,p,needs in legal}
    # Canonicalize only incidence, including multiplicity. Different
    # global arrival order of edges is immaterial to the least closure.
    # Per-root traversal order, boundary order and ordered premise
    # positions are retained so that every transferred coordinate is exact.
    edge_rows=[]
    for q,r,p,needs in legal:
        m.pay('interface_incidence',1+len(needs))
        edge_rows.append((index[q],r,tuple(index[x] for x in needs)))
    route_rows=[]
    for row,end in zip(blocked.args,ends):
        q,r,p,needs=I.edge_parts(a,row.args[0])
        m.pay('interface_blocked_incidence',1+len(needs))
        route_rows.append((r.atom,row.args[1].atom,index[end],tuple(index[x] for x in needs)))
    seed=tuple(sorted(index[r.args[0]] for r in sources.args if r.args[0] not in heads))
    profile_nodes=tuple(dict.fromkeys((anchor,*ends)))
    key=a.datum((len(nodes),index[anchor],tuple(sorted(edge_rows)),tuple(index[q] for q in boundary),
                 seed,tuple(sorted(index[q] for q in failed.args)),tuple(route_rows),tuple(index[q] for q in profile_nodes)))
    return key,nodes,boundary,profile_nodes


def mapped_family(a,m,rows,bindings):
    if rows.kind!='tuple':raise Invalid('interface family vector')
    out=[]
    for row in rows.args:
        if row.kind!='tuple' or any(q not in bindings for q in row.args):raise Invalid('interface foreign coordinate')
        m.pay('interface_family_map',1+len(row.args))
        out.append(a.seq(*(bindings[q] for q in row.args)))
    return a.seq(*out)


def information(a,m,t,source,memo):
    old,p=actual(a,source,memo)
    if old.op!='task/information' or old is t:raise Invalid('information interface source kind or identity')
    k0,n0,b0,g0=information_shape(a,m,old,memo)
    k1,n1,b1,g1=information_shape(a,m,t,memo)
    if k0 is not k1:raise Different('observed proof incidence differs')
    if p.args[1].args!=b0 or tuple(x.args[0] for x in p.args[2].args)!=g0:
        raise Invalid('interface source profile coordinates')
    binding=dict(zip(n0,n1));coords=dict(zip(b0,b1));profiles=[]
    for row in p.args[2].args:
        q,label,supports,cuts=O.need(row,'information/goal-profile',4)
        profiles.append(a.call('information/goal-profile',binding[q],label,mapped_family(a,m,supports,coords),mapped_family(a,m,cuts,coords)))
    blocked,masks,label=O.need(p.args[3],'information/route-contrast',3)
    if blocked is not old.args[2] or len(masks.args)!=2:raise Invalid('interface source blocked controls')
    contrast=a.call('information/route-contrast',t.args[2],masks,label)
    # Transport is not a consequence of incidence equivalence. Recover
    # only bridges actually licensed by the TARGET's checked equality.
    links=I.transport_links(a,m,b1,t.args[3].args)
    result=a.call('evidence/open-information',t,a.seq(*b1),a.seq(*profiles),contrast,a.seq(*links))
    return result,a.call('definition/interface-contract',a.symbol('observed-incidence'),k1)


def representation_shape(a,m,p):
    # CP17 vectors depend on ALL per-goal support families and both
    # blocked-route masks, not merely the root's support. Preserve
    # coordinate order and goal/route component order, no mathematical
    # interpretation of a scenario bit.
    _,boundary,profiles,contrast,_=O.need(p,'evidence/open-information',5)
    if boundary.kind!='tuple' or not 0<len(boundary.args)<=I.MAX_BOUNDARY or len(set(boundary.args))!=len(boundary.args):raise Invalid('interface boundary')
    index={q:i for i,q in enumerate(boundary.args)};rows=[]
    for profile in profiles.args:
        _,label,supports,cuts=O.need(profile,'information/goal-profile',4)
        def indices(families):
            if families.kind!='tuple':raise Invalid('interface representation family')
            out=[]
            for family in families.args:
                m.pay('interface_profile_coordinate',1+len(family.args))
                if family.kind!='tuple' or any(q not in index for q in family.args):raise Invalid('interface representation coordinate')
                out.append(tuple(index[q] for q in family.args))
            return tuple(out)
        rows.append((label.atom,indices(supports),indices(cuts)))
    _,masks,label=O.need(contrast,'information/route-contrast',3)
    if len(masks.args)!=2 or any(type(x.atom) is not int or not 0<=x.atom<(1<<(1<<len(boundary.args))) for x in masks.args):raise Invalid('interface route masks')
    key=a.datum((len(boundary.args),tuple(rows),tuple(x.atom for x in masks.args),label.atom))
    return key,boundary.args


def representation(a,m,t,source,memo):
    old,rp=actual(a,source,memo)
    if old.op!='task/representation' or old is t:raise Invalid('representation interface source kind or identity')
    _,r0,q0,p0=RP.parts(a,old);_,r1,q1,p1=RP.parts(a,t)
    actual(a,r0,memo);actual(a,r1,memo)
    k0,b0=representation_shape(a,m,p0);k1,b1=representation_shape(a,m,p1)
    if k0 is not k1:raise Different('retained full route profiles differ')
    binding=dict(zip(b0,b1))
    _,projection,classes,contrast,questions,interactions=O.need(rp,'evidence/representation',6)
    keep,forget=O.need(projection,'representation/projection',2)
    def mapped(xs):
        if xs.kind!='tuple' or any(q not in binding for q in xs.args):raise Invalid('interface projection coordinate')
        m.pay('interface_projection_map',1+len(xs.args))
        return a.seq(*(binding[q] for q in xs.args))
    projection=a.call('representation/projection',mapped(keep),mapped(forget))
    qs=[];xs=[]
    for question in questions.args:
        b,w,score=O.need(question,'representation/question',3)
        if b not in binding:raise Invalid('interface question coordinate')
        m.pay('interface_question_map');qs.append(a.call('representation/question',binding[b],w,score))
    for interaction in interactions.args:
        b,c,label,mask,bits=O.need(interaction,'representation/interaction',5)
        if b not in binding or c not in binding:raise Invalid('interface interaction coordinate')
        m.pay('interface_interaction_map');xs.append(a.call('representation/interaction',binding[b],binding[c],label,mask,bits))
    result=a.call('evidence/representation',t,projection,classes,contrast,a.seq(*qs),a.seq(*xs))
    return result,a.call('definition/interface-contract',a.symbol('full-route-profile'),k1)


def transfer(a,m,t,source,memo):
    if t.op=='task/information':return information(a,m,t,source,memo)
    if t.op=='task/representation':return representation(a,m,t,source,memo)
    raise Invalid('unadmitted interface reuse task')


class Book:
    def __init__(self,a,m):
        self.a,self.m=a,m;self.sources=[];self.uses=[]

    def observe(self,r,memo):
        if len(self.sources)>=MAX_SOURCES:return
        actual(self.a,r,memo)
        if r in self.sources:raise Invalid('duplicate observed interface receipt')
        self.sources.append(r)

    def candidates(self,t):
        if len(self.uses)>=MAX_USES:return ()
        return tuple(r for r in self.sources if r.args[0].op==t.op and r.args[0] is not t)

    def consume(self,contract,source,result,work,memo):
        a=self.a;t,_=actual(a,result,memo)
        if source not in self.sources or source.args[0].op!=t.op or source is result or len(self.uses)>=MAX_USES or any(u.args[2] is result for u in self.uses) or type(work) is not int or work<=0:
            raise Invalid('interface use binding')
        O.need(contract,'definition/interface-contract',2)
        row=a.call('evidence/interface-use',contract,source,result,a.atom(work));self.uses.append(row)
        return row

    def snapshot(self):
        return self.a.call('library/information-interfaces',self.a.seq(*self.sources),self.a.seq(*self.uses))

    @classmethod
    def restore(cls,a,m,s,memo):
        b=cls(a,m)
        if s is None:
            if any(t.op in ('task/information','task/representation') for t in memo):raise Invalid('missing information interface checkpoint')
            return b
        sources,uses=O.need(s,'library/information-interfaces',2)
        if sources.kind!='tuple' or uses.kind!='tuple' or len(sources.args)>MAX_SOURCES or len(uses.args)>MAX_USES:
            raise Invalid('interface checkpoint cap')
        expected=tuple(r for t,r in memo.items() if t.op in ('task/information','task/representation'))[:MAX_SOURCES]
        if sources.args!=expected:raise Invalid('interface checkpoint source order')
        for r in sources.args:b.observe(r,memo)
        ordered={t:i for i,t in enumerate(memo)}
        for row in uses.args:
            contract,source,result,work=O.need(row,'evidence/interface-use',4)
            old,_=actual(a,source,memo);t,p=actual(a,result,memo)
            if ordered[old]>=ordered[t] or type(work.atom) is not int or work.atom<=0:
                raise Invalid('interface checkpoint chronology')
            got,key=transfer(a,a,t,source,memo)
            if key is not contract or got is not p:raise Invalid('interface checkpoint transfer replay')
            if b.consume(contract,source,result,work.atom,memo) is not row:raise Invalid('interface checkpoint use')
        return b
