"""CP65: compete relational structural views; retain consumed support vectors.

No coefficient, inverse, factor or denominator semantics. Views generate
ordered closed numeric *syntax* ports from scoped incidence, not answers.
A learned pick program is abstracted from the exact consumed port order,
not the witness's arithmetic heads. Rebind on a new graph and compete new
numeric constructors. Exact root proof remains the existing kernel's.
"""
import hashlib,json
from itertools import combinations,permutations
from . import base_objects as O,scoped_proof as C,hypergraph_interfaces as HI,elementary as E
from .program_kernel import Invalid

MAX_AST=24
MAX_VECTOR=6
MAX_VIEWS=6
MAX_ORIGINS=4
MAX_PLANS=128
LEARNED_PLANS=48

def name(a,m,p):
    raw=json.dumps(a.pack(p),sort_keys=True,separators=(',',':')).encode()
    m.pay('sv_name',1+len(raw)//64)
    return a.call('sv/definition',a.symbol('sv:'+hashlib.sha256(raw).hexdigest()),p)

def evaluate(a,m,hg,p):
    O.need(hg,'sv/graph',3)
    vs=hg.args[1].args;edges=hg.args[2].args
    paths={v:a.value(v.args[0]) for v in vs}
    bypath={path:v for v,path in paths.items()}
    parents={u:e.args[3] for e in edges if e.args[0].atom=='constructor' for u in e.args[2].args}
    children={e.args[3]:e.args[2].args for e in edges if e.args[0].atom=='constructor'}
    focus={v for e in edges if e.args[0].atom=='identity' and e.args[3].args[0] is a.datum((1,)) for v in e.args[2].args}
    m.pay('sv_incidence_index',len(vs)+sum(len(e.args[2].args) for e in edges))
    count=0
    def go(q,depth):
        nonlocal count
        count+=1;m.pay('sv_instruction')
        if count>MAX_AST or depth>12:raise Invalid('sv program bound')
        if q.op in ('sv/all','sv/focus'):
            O.need(q,q.op,0)
            return 'set',set(vs) if q.op=='sv/all' else focus
        if q.op=='sv/head':
            h,=O.need(q,q.op,1)
            if h.kind!='symbol' or h.atom[5:] not in E.SIGNATURES:raise Invalid('sv constructor head')
            m.pay('sv_head_scan',len(children))
            return 'set',{v for v in children if v.args[1].children[0] is h}
        if q.op=='sv/set':
            h,l,r=O.need(q,q.op,3);kl,x=go(l,depth+1);kr,y=go(r,depth+1)
            if kl!='set' or kr!='set' or h.atom not in ('intersection','union','difference'):raise Invalid('sv set type')
            m.pay('sv_set',len(x)+len(y))
            return 'set',x&y if h.atom=='intersection' else x|y if h.atom=='union' else x-y
        if q.op in ('sv/parents','sv/children','sv/ancestors','sv/closed','sv/maximal'):
            x,=O.need(q,q.op,1);k,s=go(x,depth+1)
            if k!='set':raise Invalid('sv relation input')
            m.pay('sv_relation_scan',len(vs))
            if q.op=='sv/parents':return 'set',{parents[v] for v in s if v in parents}
            if q.op=='sv/children':return 'set',{u for v in s for u in children.get(v,())}
            if q.op=='sv/ancestors':
                out=set()
                for v in vs:
                    if v not in s:continue
                    while v in parents:
                        m.pay('sv_ancestor_step');v=parents[v];out.add(v)
                return 'set',out
            if q.op=='sv/closed':
                return 'set',{v for v in vs if v in s and not v.args[2].atom and C.numeric_syntax(a,m,v.args[1])}
            maximal=set()
            for v in vs:
                if v not in s:continue
                dominated=False
                for j in range(1,len(paths[v])):
                    m.pay('sv_maximal_parent')
                    if bypath.get(paths[v][:j]) in s:dominated=True;break
                if not dominated:maximal.add(v)
            return 'set',maximal
        if q.op=='sv/order':
            h,x=O.need(q,q.op,2);k,s=go(x,depth+1)
            if k!='set' or h.atom not in ('path','near','far','reverse'):raise Invalid('sv order type')
            m.pay('sv_order',len(s))
            def dist(v):
                d=[]
                for u in focus:
                    m.pay('sv_distance');p0,p1=paths[v],paths[u];i=0
                    while i<min(len(p0),len(p1)) and p0[i]==p1[i]:
                        m.pay('sv_distance_step');i+=1
                    d.append(len(p0)+len(p1)-2*i)
                return min(d) if d else len(paths[v])
            if h.atom in ('near','far'):
                return 'vector',tuple(sorted(s,key=lambda v:(dist(v)*(1 if h.atom=='near' else -1),paths[v])))[:MAX_VECTOR]
            return 'vector',tuple(sorted(s,key=lambda v:paths[v],reverse=h.atom=='reverse'))[:MAX_VECTOR]
        if q.op=='sv/pick':
            body,indices=O.need(q,q.op,2);k,s=go(body,depth+1)
            xs=a.value(indices)
            if k!='vector' or type(xs) is not tuple or not 1<=len(xs)<=4 or any(type(i) is not int or not 0<=i<len(s) for i in xs) or len(set(xs))!=len(xs):raise Invalid('sv pick binding')
            m.pay('sv_pick',len(xs));return 'vector',tuple(s[i] for i in xs)
        raise Invalid('sv unknown typed instruction')
    k,out=go(p,0)
    if k!='vector' or not out or len(set(out))!=len(out):raise Invalid('sv empty view')
    for v in out:
        if v.args[2].atom or not C.numeric_syntax(a,m,v.args[1]):raise Invalid('sv nonclosed numeric projection')
    return a.seq(*out)

def bind(a,m,hg,d):
    _,p=O.need(d,'sv/definition',2)
    if name(a,m,p) is not d:raise Invalid('sv content address')
    return a.call('sv/binding',d,evaluate(a,m,hg,p))

def port(a,d,i,v):
    return a.call('choice/view',d,a.atom(i),v.args[0])

def resolve(a,m,g,code):
    d,i,path=O.need(code,'choice/view',3)
    b=bind(a,m,HI.graph(a,m,C.task(a,g),True),d);vs=b.args[1].args
    if type(i.atom) is not int or not 0<=i.atom<len(vs) or path is not vs[i.atom].args[0]:raise Invalid('sv changed projection')
    return vs[i.atom].args[1]

def programs(a,m,hg):
    allv=a.call('sv/all');focus=a.call('sv/focus')
    close=lambda q:a.call('sv/closed',q)
    adj=close(a.call('sv/children',a.call('sv/ancestors',focus)))
    glob=a.call('sv/maximal',close(allv))
    near=close(a.call('sv/children',a.call('sv/parents',focus)))
    for base in (adj,glob,near,close(allv)):
        for order in ('near','path','reverse','far'):
            m.pay('sv_synthesis')
            yield a.call('sv/order',a.symbol(order),base)
    heads=tuple(dict.fromkeys(e.args[1] for e in hg.args[2].args if e.args[0].atom=='constructor'))
    for h in heads:
        m.pay('sv_synthesis')
        x=a.call('sv/set',a.symbol('intersection'),close(allv),a.call('sv/children',a.call('sv/head',h)))
        yield a.call('sv/order',a.symbol('path'),x)

def acquired(a,m,cat):
    from . import construction_learning as CL,occurrence_interfaces as OI
    _,es=CL.catalogue_parts(cat);rows=[];seen=set()
    for e in es:
        m.pay('sv_origin_scan')
        if e.op!='definition/choice-origin-occurrence':continue
        _,f,_,r=e.args[3].args[1].args
        if not OI.is_view(f):continue
        leaves=OI.leaves(a,r.args[0])
        if not leaves or any(x.op!='choice/view' or x.args[0] is not leaves[0].args[0] for x in leaves):continue
        d=leaves[0].args[0];p=d.args[1];ix=tuple(x.args[1].atom for x in leaves)
        if p.op=='sv/pick':
            old=a.value(p.args[1]);p=p.args[0];ix=tuple(old[i] for i in ix)
        # Entire abstraction is a projection program; numeric recipe heads
        # and source values are not part of the new representation.
        learned=name(a,m,a.call('sv/pick',p,a.datum(ix)))
        if learned in seen:continue
        seen.add(learned)
        rows.append(a.call('sv/acquired',learned,e,a.seq(*leaves)))
        if len(rows)>=MAX_ORIGINS:break
    return tuple(rows)

def space(a,m,t,cat,learning,feedback):
    from . import occurrence_interfaces as OI
    try:hg=HI.graph(a,m,t,True)
    except Invalid:return None
    owners=acquired(a,m,cat) if learning else ()
    bound=[];trials=[];seen=set();seen_vectors=set()
    def offer(d,owner):
        m.pay('sv_view_offer')
        if d in seen:return
        seen.add(d)
        try:b=bind(a,m,hg,d)
        except Invalid:
            trials.append(a.call('sv/trial',d,a.symbol('refused'),a.atom(None)));return
        vector=b.args[1]
        # Learned support vectors may compete even if another view binds
        # the same regions; cold duplicate vectors pay but are not reoffered.
        if vector in seen_vectors and owner is None:
            trials.append(a.call('sv/trial',d,a.symbol('alias'),b));return
        if owner is None:seen_vectors.add(vector)
        trials.append(a.call('sv/trial',d,a.symbol('offered'),b))
        bound.append((b,owner))
    for row in owners:offer(row.args[0],row)
    for p in programs(a,m,hg):
        if sum(o is None for _,o in bound)>=MAX_VIEWS:break
        offer(name(a,m,p),None)
    ports=[];vectors=[]
    for b,o in bound:
        d,vs=b.args;ps=tuple(port(a,d,i,v) for i,v in enumerate(vs.args))
        ports.extend(a.call('occurrence/source',p,v.args[1],a.symbol('view-region')) for p,v in zip(ps,vs.args))
        vectors.append((ps,o))
    if not vectors:return None
    # View stage is a tagged extension of the preexisting economic frontier.
    marker=a.call('sv/stage',a.atom(learning),a.seq(*owners),a.seq(*(b for b,_ in bound)),a.seq(*trials))
    stage=a.call('ec/stage',a.atom(-1),a.atom(feedback),a.seq(),a.call('hc/stage',a.seq(),a.seq()),a.call('pi/stage',a.seq(),a.seq()),a.call('pc/stage',a.seq(),a.seq()),marker)
    closure=a.call('gc/closure',a.seq(),a.seq(),a.seq(),a.atom(False))
    f=a.call('occurrence/frontier',t,a.seq(),a.seq(*ports),a.atom(False),hg,a.atom(True),a.seq(),a.atom(False),a.seq(),closure,stage)
    recipes=[];seen_codes=set()
    def add(code,owner):
        if code in seen_codes:return
        seen_codes.add(code)
        w=OI.construct(a,m,f,code)
        # Evidence of an exact acquired view, NOT reused arithmetic recipe.
        recipes.append(a.call('occurrence/recipe',code,w,a.atom(None),a.seq() if owner is None else a.seq(owner)))
    def stream(ps,selected):
        # Interleave width, support, orientation, bracketing and numeric
        # constructors. For learned support, first try its full vector
        # without importing the source witness's arithmetic operators.
        streams=[]
        widths=(len(ps),) if selected else tuple(range(min(len(ps),3),0,-1))
        for width in widths:
            if not 1<=width<=4:continue
            for subset in combinations(ps,width):
                for order in permutations(subset):
                    for sk in OI.skeletons(order):
                        streams.append(iter(OI.assignments(a,m,sk)))
                        if len(streams)>=192:break
                    if len(streams)>=192:break
                if len(streams)>=192:break
            if len(streams)>=192:break
        while streams:
            more=[]
            for gen in streams:
                for _ in range(len(OI.heads(a))):
                    try:q=next(gen)
                    except StopIteration:break
                    m.pay('sv_constructor_compete');yield q
                else:more.append(gen)
            streams=more
    # One bounded purchase for prior proof-consumed support. The same
    # generic constructor grammar competes, then fresh views take a turn.
    def run(vs,limit,selected):
        streams=[(iter(stream(ps,selected)),o) for ps,o in vs]
        while streams and len(recipes)<limit:
            more=[]
            for g,o in streams:
                try:q=next(g)
                except StopIteration:continue
                more.append((g,o));add(q,o)
                if len(recipes)>=limit:break
            streams=more
    run([(ps,o) for ps,o in vectors if o is not None],LEARNED_PLANS,True)
    run([(ps,o) for ps,o in vectors if o is None],MAX_PLANS,False)
    if not recipes:return None
    return a.call('occurrence/space',t,f,a.seq(*recipes))
