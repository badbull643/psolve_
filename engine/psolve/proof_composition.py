"""CP63: checked proof-construction skeletons composed with portable PI calls.

No algebraic inverse, coefficient adapter, numerical target filter or supplied
witness. The proof constructor is abstracted from a consumed exists-intro
recipe. Each numeric region or measured dependency is a typed input. A named
composition has no source paths or numeric literals. It is admitted only
against the exact target frontier and certified by ordinary proof rehearsal.
"""
from hashlib import sha256
import json
from fractions import Fraction
from . import base_objects as O, scoped_proof as C
from . import hypergraph_capabilities as HC, parameterized_interfaces as PI
from . import hypergraph_programs as GP, hypergraph_economics as EC
from .program_kernel import Invalid

MAX_CONTRACTS=8
MAX_OFFERS=16
MAX_CHECKS=128
MAX_REGIONS=8

def contract(a,m,p):
    from . import occurrence_interfaces as OI
    slots=[];size=0
    def visit(q,depth):
        nonlocal size
        m.pay('pc_contract');size+=1
        if size>2*OI.MAX_LEAVES-1 or depth>OI.MAX_LEAVES:raise Invalid('pc skeleton bound')
        if q.op=='pc/slot':
            i,t=O.need(q,q.op,2)
            if type(i.atom) is not int or i.atom!=len(slots) or len(slots)>=OI.MAX_LEAVES:raise Invalid('pc slot order')
            if t is not a.symbol('pc/closed-numeric'):
                _,pat,types,kind,fs=O.need(t,'pi/definition',5)
                if PI.definition(a,m,pat,fs) is not t or kind.atom!='numeric':raise Invalid('pc measurement contract')
            slots.append(t);return
        h,l,r=OI.decompose(a,q);visit(l,depth+1);visit(r,depth+1)
    visit(p,0)
    if len(slots)<2 or not any(t.op=='pi/definition' for t in slots) or not any(t is a.symbol('pc/closed-numeric') for t in slots):raise Invalid('pc mixed dependency required')
    return a.seq(*slots)

def definition(a,m,p):
    types=contract(a,m,p)
    raw=json.dumps(a.pack(a.seq(p,types)),sort_keys=True,separators=(',',':')).encode()
    m.pay('pc_name',1+len(raw)//64)
    return a.call('pc/definition',a.symbol('pc:'+sha256(raw).hexdigest()),p,types)

def substitute(a,m,p,ss):
    from . import occurrence_interfaces as OI
    m.pay('pc_substitute')
    if p.op=='pc/slot':return ss[p.args[0].atom]
    h,l,r=OI.decompose(a,p)
    return OI.make(a,h,substitute(a,m,l,ss),substitute(a,m,r,ss))

def instantiate(a,m,d,ss):
    return a.call('choice/pcall',d,a.seq(*ss),substitute(a,m,d.args[1],ss))

def materialize(a,m,call):
    d,ss,body=O.need(call,'choice/pcall',3)
    _,pattern,types=O.need(d,'pc/definition',3)
    if definition(a,m,pattern) is not d or ss.kind!='tuple' or len(ss.args)!=len(types.args) or len(set(ss.args))!=len(ss.args):raise Invalid('pc call contract')
    for t,s in zip(types.args,ss.args):
        m.pay('pc_binding_check')
        if t is a.symbol('pc/closed-numeric'):
            path,=O.need(s,'choice/project',1)
            if path.kind!='tuple' or not path.args or any(type(x.atom) is not int or x.atom<1 for x in path.args):raise Invalid('pc region projection')
        else:
            p,=O.need(s,'choice/hyper-program',1)
            PI.materialize(a,m,p)
            if p.args[0] is not t:raise Invalid('pc foreign parameterized dependency')
    if substitute(a,m,pattern,ss.args) is not body:raise Invalid('pc substitution')
    return body

def check_target(a,m,g,call):
    body=materialize(a,m,call)
    for typ,port in zip(call.args[0].args[2].args,call.args[1].args):
        if typ is not a.symbol('pc/closed-numeric'):continue
        u=g
        for ix in port.args[0].args:
            m.pay('pc_region_projection')
            if not 0<ix.atom<len(u.children):raise Invalid('pc closed region path')
            u=u.children[ix.atom]
        if not C.numeric_syntax(a,m,u):raise Invalid('pc closed numeric target region')
    return body

def closed_regions(a,m,hg):
    """Maximal numeric closed vertices, selected by generic incidence facts."""
    vs=hg.args[1].args;owners={v.args[0]:v for v in vs};out=[]
    for v in vs:
        m.pay('pc_region_scan')
        path,n,opened=v.args
        if opened.atom or not C.numeric_syntax(a,m,n):continue
        parent=owners.get(a.seq(*path.args[:-1]))
        if parent is not None and not parent.args[2].atom:continue
        out.append((a.call('choice/project',path),n))
        if len(out)>=MAX_REGIONS:break
    return tuple(out)

def acquire(a,m,cat,interfaces):
    from . import construction_learning as CL, occurrence_interfaces as OI
    _,entries=CL.catalogue_parts(cat);patterns={x.args[0].args[1]:x.args[0] for x in interfaces if x.args[0].args[3].atom=='numeric'};groups={}
    if not patterns:return ()
    for e in entries:
        m.pay('pc_origin_scan')
        if e.op!='definition/choice-origin-occurrence':continue
        t,f,proof,recipe=e.args[3].args[1].args
        if len(f.args)!=11:continue
        original=recipe.args[0];code=materialize(a,m,original) if original.op=='choice/pcall' else original
        verts={a.call('choice/project',v.args[0]):v for v in f.args[4].args[1].args}
        ms={x.args[0] for x in f.args[6].args};slots=[]
        def abstract(q,depth=0):
            m.pay('pc_abstract')
            if depth>OI.MAX_LEAVES:raise Invalid('pc source bound')
            if q.op=='choice/project':
                v=verts.get(q)
                if v is None or v.args[2].atom or not C.numeric_syntax(a,m,v.args[1]):raise Invalid('pc open source region')
                typ=a.symbol('pc/closed-numeric')
            elif q.op=='choice/hyper-program':
                if q not in ms:raise Invalid('pc missing source measurement')
                pat,_=PI.abstract(a,m,HC.expand(a,m,q.args[0]));typ=patterns.get(pat)
                if typ is None:raise Invalid('pc no recurrent measurement contract')
            else:
                h,l,r=OI.decompose(a,q)
                return OI.make(a,h,abstract(l,depth+1),abstract(r,depth+1))
            p=a.call('pc/slot',a.atom(len(slots)),typ);slots.append(q);return p
        try:d=definition(a,m,abstract(code))
        except Invalid:continue
        # The source output is derived from an exact checked root proof,
        # not copied from the goal or inferred from its equation head.
        rule,pl,children=C.proof_parts(a,t,proof)
        if rule.atom!='exists-intro' or pl.args!=(recipe.args[1],):raise Invalid('pc source witness')
        quote=EC.Quote(m);old=a.m;a.m=quote
        try:
            needs=C.checked_premises(a,quote,t,rule.atom,pl.args)
            if len(needs)!=len(children.args):raise Invalid('pc source return arity')
            for task,child in zip(needs,children.args):C.replay(a,quote,task,child)
        finally:a.m=old
        promoted=original.op=='choice/pcall' and original.args[0] is d
        evidence=a.call('pc/example',e,a.seq(*slots),a.seq(*needs),children,a.atom(quote.paid),a.atom(promoted))
        groups.setdefault(d,[]).append(evidence)
    rows=[a.call('pc/acquired',d,a.seq(*es),a.atom(sum(x.args[4].atom for x in es)),a.atom(sum(x.args[5].atom for x in es))) for d,es in groups.items()]
    rows.sort(key=lambda x:(-x.args[3].atom,-len(x.args[1].args),Fraction(x.args[2].atom,len(x.args[1].args))))
    return tuple(rows[:MAX_CONTRACTS])

def offer(a,m,hg,cat,interfaces,ports):
    regions=closed_regions(a,m,hg)
    # Keep the CP62 literal ports for its fallback. New maximal closed
    # numeric regions are projections, never precomputed numeric answers.
    present={x.args[0] for x in ports}
    extra=tuple(a.call('occurrence/source',p,n,a.symbol('closed-region')) for p,n in regions if p not in present)
    if not interfaces:return (),(),()
    rows=acquire(a,m,cat,interfaces)
    if not rows:return (),(),()
    region_ports=tuple(p for p,_ in regions)
    candidates={a.symbol('pc/closed-numeric'):region_ports}
    for port in ports:
        p=port.args[0]
        if p.op=='choice/hyper-program' and p.args[0].op=='gp/bind':
            candidates.setdefault(p.args[0].args[0],[]).append(p)
    # Generic dependency coverage, then checked promotion and direct source
    # replay prices. No use of target numbers or expression operation heads.
    ordered=sorted(rows,key=lambda row:(abs(sum(t is a.symbol('pc/closed-numeric') for t in row.args[0].args[2].args)-len(region_ports)),-row.args[3].atom,Fraction(row.args[2].atom,len(row.args[1].args))))
    calls=[];checks=0
    for d,_,_,_ in (x.args for x in ordered):
        types=d.args[2].args;local=0
        def bindings(i,ss):
            nonlocal checks,local
            if len(calls)>=MAX_OFFERS or checks>=MAX_CHECKS or local>=8:return
            if i==len(types):
                call=instantiate(a,m,d,ss);calls.append(call);local+=1;return
            for p in candidates.get(types[i],()):
                if len(calls)>=MAX_OFFERS or checks>=MAX_CHECKS or local>=8:break
                m.pay('pc_binding_offer');checks+=1
                if p in ss:continue
                bindings(i+1,(*ss,p))
        bindings(0,())
    return extra if calls else (),rows,tuple(calls)
