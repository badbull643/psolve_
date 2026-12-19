"""CP56: incidence hypergraphs and competed structural measurement programs.

Vertices are occurrence-addressed B objects; constructor hyperedges join
ordered child vertices to their parent, and identity hyperedges join all
occurrences of the same B object to an anchor. The two edge types are not
interchangeable. No occurrence-cardinality result is supplied. Candidate
programs fold unit incidence tokens with the existing typed grammar, each
reduction checked by the ordinary local kernel. A consumed recipe can
retain the selector and reducer on later exact edge bindings.
"""
from . import base_objects as O, scoped_proof as C, proof_rules as Q
from . import elementary as E, goal_construction as GD
from .program_kernel import Invalid

MAX_VISITS=64
MAX_TAIL=16
MAX_MEASURE_EDGES=4
MAX_PORTS=24

def graph(a,m,t,general=False):
    g,c=O.need(t,'task/prove',2)
    if c is not C.empty(a) or g.op!='term/exists':raise Invalid('hypergraph scope')
    focus,_,body=g.args
    vertices={};identities={};deps=[];visits=0
    def walk(n,path):
        nonlocal visits
        visits+=1;m.pay('hyper_vertex_visit')
        if visits>MAX_VISITS or len(path)>GD.MAX_DEPTH:raise Invalid('hypergraph vertex bound')
        kids=()
        if n is focus:opened=True
        elif n.op=='term/const':
            if not C.numeric_syntax(a,m,n):raise Invalid('hypergraph literal type')
            opened=False
        else:
            sig=E.SIGNATURES.get(n.op[5:])
            if sig is None or len(sig[0])!=len(n.args):raise Invalid('hypergraph unsupported term')
            kids=tuple(walk(x,(*path,i+1)) for i,x in enumerate(n.args))
            opened=any(v.args[2].atom for v in kids)
        v=a.call('hyper/vertex',a.datum(path),n,a.atom(opened))
        vertices[path]=v;identities.setdefault(n,[]).append(v)
        if kids:
            m.pay('hyper_incidence',len(kids))
            deps.append(a.call('hyper/edge',a.symbol('constructor'),n.children[0],a.seq(*kids),v))
        return v
    walk(body,(3,))
    if len(identities.get(focus,()))<(1 if general else 2):raise Invalid('hypergraph needs repeated focus')
    binder=a.call('hyper/vertex',a.datum((1,)),focus,a.atom(True));vertices[(1,)]=binder
    eqs=[]
    for n,vs in sorted(identities.items(),key=lambda r:(r[0] is not focus,tuple(x.atom for x in r[1][0].args[0].args))):
        if len(vs)<2 and not general:continue
        if len(vs)>MAX_TAIL:raise Invalid('hypergraph incidence bound')
        anchor=binder if n is focus else vs[0]
        m.pay('hyper_incidence',len(vs))
        eqs.append(a.call('hyper/edge',a.symbol('identity'),a.symbol('same-B'),a.seq(*vs),anchor))
    return a.call('sv/graph' if general else 'hyper/graph',t,a.seq(*(vertices[p] for p in sorted(vertices))),a.seq(*eqs,*deps))

def reducers(a):
    return tuple(a.symbol('term/'+h) for h,s in E.SIGNATURES.items() if s==('NN','N'))

def measure(a,m,hg,code):
    family,anchor,head=O.need(code,'choice/hyper-fold',3)
    if head not in reducers(a):raise Invalid('hypergraph reducer grammar')
    edges=[]
    for e in hg.args[2].args:
        m.pay('hyper_edge_select')
        fam,_,tail,v=e.args
        if fam is family and v.args[0] is anchor:edges.append(e)
    if len(edges)!=1:raise Invalid('hypergraph selector binding')
    edge=edges[0];tail=edge.args[2].args
    if not 2<=len(tail)<=MAX_TAIL or len(set(tail))!=len(tail):raise Invalid('hypergraph fold incidence')
    # The token is a generic unit per incidence, not a count or a
    # supplied arithmetic coefficient. All numeric binary reducers compete.
    unit=Q.const(a,1);acc=unit;trace=[]
    for v in tail[1:]:
        m.pay('hyper_fold_incidence')
        term=a.call(head.atom,acc,unit)
        checked=Q.local_prepare(a,m,term,a.symbol('elementary-replace'),a.datum(()))
        pl,needs=checked.args
        if len(needs.args)!=1 or pl.args[1] is not needs.args[0]:raise Invalid('hypergraph fold return')
        trace.append(a.call('hyper/reduction',v,term,pl,needs.args[0]))
        acc=needs.args[0]
    return a.call('hyper/measurement',code,edge,a.seq(*trace),acc)

def admitted(a,m,hg):
    # Generic repeated-identity relations, plus dependency incidence as a
    # competing selector. Rank by scope-root anchor, then openness; no
    # reducer is chosen on the semantics of an equation.
    eqs=[e for e in hg.args[2].args if e.args[0].atom=='identity']
    deps=[e for e in hg.args[2].args if e.args[0].atom=='constructor' and len(e.args[2].args)>=2]
    eqs.sort(key=lambda e:(e.args[3].args[0] is not a.datum((1,)),not e.args[3].args[2].atom,tuple(x.atom for x in e.args[3].args[0].args)))
    deps.sort(key=lambda e:tuple(x.atom for x in e.args[3].args[0].args))
    offered=(*eqs[:MAX_MEASURE_EDGES-1],*deps[:1])
    for e in offered:
        fam,_,_,v=e.args
        role=('focus-measure' if v.args[0] is a.datum((1,)) else
              'shared-measure' if fam.atom=='identity' else 'dependency-measure')
        for h in reducers(a):
            code=a.call('choice/hyper-fold',fam,v.args[0],h)
            try:rec=measure(a,m,hg,code)
            except Invalid:continue
            yield a.symbol(role),rec

def frontier(a,m,t,batch):
    hg=graph(a,m,t);groups=[];ports=[];receipts=[]
    focus_edge=next(e for e in hg.args[2].args if e.args[0].atom=='identity' and e.args[3].args[0] is a.datum((1,)))
    sides={v.args[0].args[1].atom for v in focus_edge.args[2].args}
    literals=[v for v in hg.args[1].args if v.args[1].op=='term/const']
    for v in sorted(literals,key=lambda v:(v.args[0].args[1].atom in sides,tuple(x.atom for x in v.args[0].args))):
        p,n,_=v.args;role='open-literal' if p.args[1].atom in sides else 'closed-literal'
        ports.append(a.call('occurrence/source',a.call('choice/project',p),n,a.symbol(role)))
    for e in hg.args[2].args:
        if e.args[0].atom=='identity' and e.args[3].args[2].atom:
            v=e.args[3];groups.append(a.call('occurrence/group',v.args[0],v.args[1],a.seq(*(u.args[0] for u in e.args[2].args))))
    for role,rec in admitted(a,m,hg):
        ports.append(a.call('occurrence/source',rec.args[0],rec.args[3],role));receipts.append(rec)
    if len(ports)>MAX_PORTS:raise Invalid('hypergraph port bound')
    return a.call('occurrence/frontier',t,a.seq(*groups),a.seq(*ports),a.atom(False),hg,a.atom(batch),a.seq(*receipts))

def resolve(a,m,g,code):
    hg=graph(a,m,C.task(a,g))
    for _,r in admitted(a,m,hg):
        if r.args[0] is code:return r.args[3]
    raise Invalid('unadmitted hypergraph fold program')
