"""CP60: content-addressed typed subprograms acquired from checked uses.

Names are executable calls to portable, bounded definitions, not new axioms.
Only proper non-leaf subtrees with at least two distinct consumed origins
are acquired. Source whole-program quotes are evidence, not target prices.
"""
from hashlib import sha256
import json
from fractions import Fraction
from . import base_objects as O,hypergraph_programs as GP
from .program_kernel import Invalid

CAP=12
MIN_OWNERS=2

def content_name(a,m,p):
    raw=json.dumps(a.pack(p),sort_keys=True,separators=(',',':')).encode()
    m.pay('hc_content_name',1+len(raw)//64)
    return a.symbol('hc:'+sha256(raw).hexdigest())

def describe(a,m,p):
    count=0
    def visit(q,d):
        nonlocal count
        count+=1;m.pay('hc_contract_visit')
        if count>GP.MAX_AST or d>GP.MAX_DEPTH:raise Invalid('hc body bound')
        if q.op in ('gp/incident','gp/reach'):
            O.need(q,q.op,2 if q.op=='gp/incident' else 1)
            return 'set',(q,)
        if q.op=='gp/bind':
            from . import parameterized_interfaces as PI
            body,_=PI.materialize(a,m,q);return visit(body,d+1)
        if q.op=='gp/invoke':
            named,=O.need(q,q.op,1)
            name,body,typ,anchors=O.need(named,'hc/definition',4)
            kind,deps=visit(body,d+1)
            if name is not content_name(a,m,body) or typ.atom!=kind or anchors.kind!='tuple' or anchors.args!=deps:
                raise Invalid('hc nested definition contract or name')
            return kind,deps
        if q.op=='gp/fold':
            h,x=O.need(q,q.op,2)
            kind,deps=visit(x,d+1)
            if kind!='set':raise Invalid('hc fold contract')
            return 'numeric',deps
        if q.op in ('gp/set','gp/scalar'):
            h,l,r=O.need(q,q.op,3);kind='set' if q.op=='gp/set' else 'numeric'
            lk,ld=visit(l,d+1);rk,rd=visit(r,d+1)
            if (q.op=='gp/set' and h.atom not in GP.SET_HEADS) or lk!=kind or rk!=kind:raise Invalid('hc binary contract')
            return kind,tuple(dict.fromkeys((*ld,*rd)))
        raise Invalid('hc body instruction')
    kind,deps=visit(p,0)
    return kind,deps,count

def definition(a,m,p):
    kind,deps,_=describe(a,m,p)
    name=content_name(a,m,p)
    return a.call('hc/definition',name,p,a.symbol(kind),a.seq(*deps))

def inspect(a,m,d):
    _,body,kind,_=O.need(d,'hc/definition',4)
    if definition(a,m,body) is not d:raise Invalid('hc definition contract or name')
    return body,kind.atom

def expand(a,m,p):
    m.pay('hc_expand')
    if p.op=='gp/bind':
        from . import parameterized_interfaces as PI
        body,_=PI.materialize(a,m,p);return expand(a,m,body)
    if p.op=='gp/invoke':
        body,_=inspect(a,m,O.need(p,p.op,1)[0])
        from . import hypergraph_composition as GC
        return expand(a,m,body) if any(q.op in ('gp/invoke','gp/bind') for q in GC.nodes(body)) else body
    if p.op=='gp/fold':return GP.fold(a,p.args[0],expand(a,m,p.args[1]))
    if p.op in ('gp/set','gp/scalar'):
        h,l,r=O.need(p,p.op,3)
        return a.call(p.op,h,expand(a,m,l),expand(a,m,r))
    return p

def acquire(a,m,cat,limit=CAP):
    from . import construction_learning as CL,occurrence_interfaces as OI,hypergraph_composition as GC
    _,entries=CL.catalogue_parts(cat);history={}
    for e in entries:
        m.pay('hc_origin_scan')
        if e.op!='definition/choice-origin-occurrence':continue
        receipt=e.args[3].args[1];f=receipt.args[1]
        if len(f.args)!=11:continue
        prices={x.args[0]:x.args[2].atom for x in f.args[9].args[2].args}
        seen=set()
        for leaf in OI.leaves(a,receipt.args[3].args[0]):
            if leaf.op!='choice/hyper-program':continue
            if leaf not in prices:raise Invalid('hc missing source quote')
            p=expand(a,m,leaf.args[0])
            for sub in GC.nodes(p):
                m.pay('hc_subtree_scan')
                # Already consumed named roots retain ownership from the
                # original definitions, but a whole ordinary root is not
                # promoted solely because it was used whole.
                if sub is p and leaf.args[0].op!='gp/invoke' or not GC.children(sub) or sub in seen:continue
                seen.add(sub);owners,price=history.setdefault(sub,([],0))
                owners.append(e);history[sub]=(owners,price+prices[leaf])
    rows=[]
    for p,(owners,paid) in history.items():
        if len(owners)<MIN_OWNERS:continue
        _,_,size=describe(a,m,p)
        rows.append((p,owners,paid,size))
    rows.sort(key=lambda x:(-len(x[1]),Fraction(x[2],len(x[1])),-x[3]))
    return tuple(a.call('hc/acquired',definition(a,m,p),a.seq(*owners),a.atom(paid)) for p,owners,paid,_ in rows[:limit])

def invocation(a,row):
    d,_,_=O.need(row,'hc/acquired',3)
    return a.call('gp/invoke',d)
