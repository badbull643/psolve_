"""CP55: typed occurrence frontiers and checked repeated-focus construction.

The supplied adapter exposes literal paths and cardinalities of repeated
*identical B objects*, not algebraic coefficients, inverse operations,
or answers. All arithmetic and proposition checking remain local kernel
requests. The CP51 resumable rehearsal engine is reused unchanged.
"""
from itertools import permutations, product
from . import base_objects as O, scoped_proof as C, proof_rules as Q
from . import elementary as E, goal_construction as GD, cold_runtime as CR
from .program_kernel import Invalid

MAX_PORTS=8
MAX_VISITS=64
MAX_LEAVES=4
MAX_PLANS=192
MAX_TRANSFER=32
MAX_CREDIT=524288

def frontier(a,m,t,counts=True):
    g,c=O.need(t,'task/prove',2)
    if c is not C.empty(a) or g.op!='term/exists':raise Invalid('occurrence scope')
    focus,_,body=g.args
    groups={};literals=[];visits=0
    def walk(n,path):
        nonlocal visits
        visits+=1;m.pay('occurrence_visit')
        if visits>MAX_VISITS or len(path)>GD.MAX_DEPTH:raise Invalid('occurrence frontier bound')
        if n is focus:opened=True
        elif n.op=='term/const':
            if not C.numeric_syntax(a,m,n):raise Invalid('occurrence literal type')
            literals.append((path,n));opened=False
        else:
            sig=E.SIGNATURES.get(n.op[5:])
            if sig is None or len(sig[0])!=len(n.args):raise Invalid('occurrence unsupported term')
            children=tuple(walk(x,(*path,i+1)) for i,x in enumerate(n.args))
            opened=any(children)
        if opened:groups.setdefault(n,[]).append(path)
        return opened
    walk(body,(3,))
    if len(groups.get(focus,()))<2:raise Invalid('occurrence needs repeated focus')
    # Exact syntactic identity, all distinct paths, including the shared focus.
    rows=[];ports=[];group_rows=[]
    sides={p[1] for p in groups[focus] if len(p)>1}
    for p,n in sorted(literals,key=lambda r:(r[0][1] in sides,r[0])):
        role=a.symbol('open-literal' if p[1] in sides else 'closed-literal')
        ports.append(a.call('occurrence/source',a.call('choice/project',a.datum(p)),n,role))
    for n,ps in sorted(groups.items(),key=lambda r:(r[0] is not focus,r[1][0])):
        if len(ps)<2:continue
        rep=a.datum((1,) if n is focus else ps[0])
        group_rows.append(a.call('occurrence/group',rep,n,a.seq(*(a.datum(p) for p in ps))))
        if counts:
            m.pay('occurrence_cardinality',len(ps))
            ports.append(a.call('occurrence/source',a.call('choice/occurrence-count',rep),
                         Q.const(a,len(ps)),a.symbol('focus-count' if n is focus else 'shared-count')))
    if len(ports)>MAX_PORTS:raise Invalid('occurrence port bound')
    return a.call('occurrence/frontier',t,a.seq(*group_rows),a.seq(*ports),a.atom(counts))

def resolve_count(a,m,g,rep):
    f=frontier(a,m,C.task(a,g),True)
    key=a.call('choice/occurrence-count',rep)
    for p,v,_ in (r.args for r in f.args[2].args):
        m.pay('occurrence_source_lookup')
        if p is key:return v
    raise Invalid('unbound occurrence count')

def heads(a):
    return tuple(a.symbol('term/'+h) for h,s in E.SIGNATURES.items() if s==('NN','N'))

def make(a,h,x,y):
    return a.call('choice/make',a.symbol('apply'),a.seq(a.call('choice/head',h),x,y))

def decompose(a,code):
    k,ch=O.need(code,'choice/make',2)
    if k is not a.symbol('apply') or len(ch.args)!=3:raise Invalid('occurrence constructor')
    h,=O.need(ch.args[0],'choice/head',1)
    if h not in heads(a):raise Invalid('occurrence constructor type')
    return h,*ch.args[1:]

def construct(a,m,f,code):
    sources={p:v for p,v,_ in (r.args for r in f.args[2].args)};used=set()
    def go(x,depth):
        m.pay('occurrence_code_visit')
        if depth>MAX_LEAVES:raise Invalid('occurrence code depth')
        if x in sources:
            if x in used:raise Invalid('occurrence duplicate port')
            used.add(x);return sources[x]
        h,l,r=decompose(a,x)
        return a.call(h.atom,go(l,depth+1),go(r,depth+1))
    if code.op=='choice/pcall':
        from . import proof_composition as PC
        code=PC.check_target(a,m,f.args[0].args[0],code)
    w=go(code,0)
    if not 1<=len(used)<=MAX_LEAVES:raise Invalid('occurrence code support')
    return w

def leaves(a,code):
    if code.op=='choice/pcall':return leaves(a,code.args[2])
    if code.op in ('choice/project','choice/occurrence-count','choice/hyper-fold','choice/hyper-program','choice/view'):return (code,)
    _,l,r=decompose(a,code)
    return (*leaves(a,l),*leaves(a,r))

def remap(a,code,binding):
    if code in binding:return binding[code]
    h,l,r=decompose(a,code)
    return make(a,h,remap(a,l,binding),remap(a,r,binding))

def transferred(a,m,f,cat):
    from . import construction_learning as CL
    _,es=CL.catalogue_parts(cat)
    roles={p:r for p,_,r in (x.args for x in f.args[2].args)}
    for e in es:
        m.pay('occurrence_transfer_scan')
        if e.op!='definition/choice-origin-occurrence':continue
        _,receipt=O.need(e.args[3],'occurrence/use',2)
        _,old,_,recipe=O.need(receipt,'occurrence/execution',4)
        code=recipe.args[0]
        if is_view(old):continue # view origins rebind only in the view stage
        if code.op=='choice/pcall':continue # only the named contract stage may rebind this call
        ls=leaves(a,code)
        oldroles={p:r for p,_,r in (x.args for x in old.args[2].args)}
        options=[tuple(p for p,r in roles.items() if r is oldroles[x] and
                       (x.op!='choice/hyper-fold' or (p.op==x.op and p.args[0] is x.args[0] and p.args[2] is x.args[2])) and
                       (x.op!='choice/hyper-program' or p is x)) for x in ls]
        for ps in product(*options):
            m.pay('occurrence_transfer_binding')
            if len(set(ps))!=len(ps):continue
            yield remap(a,code,dict(zip(ls,ps))),e

def skeletons(xs):
    if len(xs)==1:
        yield xs[0];return
    for i in range(len(xs)-1,0,-1):
        for l in skeletons(xs[:i]):
            for r in skeletons(xs[i:]):yield (l,r)

def assignments(a,m,s):
    if not isinstance(s,tuple):
        yield s;return
    for l in assignments(a,m,s[0]):
        for r in assignments(a,m,s[1]):
            for h in heads(a):
                m.pay('occurrence_constructor_offer')
                yield make(a,h,l,r)

def cold(a,m,f):
    byrole={}
    for p,_,role in (x.args for x in f.args[2].args):byrole.setdefault(role.atom,[]).append(p)
    # Partition by structural role, not numeric value. Initially group
    # co-located literals, then combine the closed and repeated-open regions.
    # Each admitted constructor head and operand order remains a hypothesis.
    lit=tuple(p for role,ps in byrole.items() if role.endswith('literal') for p in ps)
    counts=tuple(p for role,ps in byrole.items() if role.endswith('count') for p in ps)
    supports=[]
    if len(lit)+1<=MAX_LEAVES:
        supports.extend((*lit,c) for c in counts)
    if 1<=len(lit)<=MAX_LEAVES:supports.append(lit)
    # Smaller collective subsets remain possible, bounded independently.
    from itertools import combinations
    for size in range(min(len(lit)+len(counts),MAX_LEAVES),0,-1):
        supports.extend(combinations((*lit,*counts),size))
    seen=set();support_seen=set()
    for xs in supports:
        m.pay('occurrence_support')
        if xs in support_seen or not xs:continue
        support_seen.add(xs)
        regions=tuple(tuple(p for p in xs if p in ps) for ps in byrole.values())
        regions=tuple(r for r in regions if r)
        for parts in product(*(tuple(skeletons(r)) for r in regions)):
            for s in skeletons(parts):
                for code in assignments(a,m,s):
                    if code not in seen:seen.add(code);yield code,None
        for order in permutations(xs):
            for s in skeletons(order):
                for code in assignments(a,m,s):
                    if code not in seen:seen.add(code);yield code,None

def hyper_owners(a,m,f,cat):
    """Retain an observed source program even if its whole recipe cannot fit."""
    from . import construction_learning as CL
    _,entries=CL.catalogue_parts(cat)
    roles={p:r for p,_,r in (x.args for x in f.args[2].args)}
    owners={}
    for e in entries:
        m.pay('hyper_measure_origin_scan')
        if e.op!='definition/choice-origin-occurrence':continue
        _,receipt=e.args[3].args
        _,old,_,recipe=receipt.args
        if len(old.args) not in (7,9,10,11):continue
        prior={p:r for p,_,r in (x.args for x in old.args[2].args)}
        for x in leaves(a,recipe.args[0]):
            if x.op not in ('choice/hyper-fold','choice/hyper-program'):continue
            for p,r in roles.items():
                m.pay('hyper_measure_origin_bind')
                if r is prior[x] and (p is x if x.op=='choice/hyper-program' else p.op==x.op and p.args[0] is x.args[0] and p.args[2] is x.args[2]):
                    owners.setdefault(p,a.call('hyper/reuse',p,e,x))
    return owners

def hyper_cold(a,m,f,owners):
    """Fair interleaving across typed structural programs before deepening."""
    from itertools import combinations
    ports=tuple(p for p,_,_ in (r.args for r in f.args[2].args))
    lit=tuple(p for p,_,role in (r.args for r in f.args[2].args) if p.op=='choice/project' and role.atom!='closed-region')
    measures=tuple(p for p in ports if p.op in ('choice/hyper-fold','choice/hyper-program'))
    roles={p:r for p,_,r in (x.args for x in f.args[2].args)}
    supports=[]
    for width in range(min(len(lit),MAX_LEAVES-1),0,-1):
        for xs in combinations(lit,width):
            for u in measures:
                m.pay('hyper_support_offer')
                supports.append((*xs,u))
                if len(supports)>=24:break
            if len(supports)>=24:break
        if len(supports)>=24 or supports:break
    if 1<=len(lit)<=MAX_LEAVES:supports.append(lit)
    def stream(xs):
        regions={}
        for p in xs:regions.setdefault(roles[p],[]).append(p)
        if len(f.args) in (9,10,11):
            # A fixed orientation is not a semantic rule. Compete all
            # within-region orders and bracketings at the same local
            # depth before deepening one constructor stream.
            variants=[]
            for region in regions.values():
                variants.append(tuple(sk for order in permutations(region) for sk in skeletons(order)))
            preferred=[iter(assignments(a,m,sk)) for parts in product(*variants) for sk in skeletons(parts)]
            while preferred:
                more=[]
                for it in preferred:
                    try:code=next(it)
                    except StopIteration:continue
                    m.pay('gp_constructor_orientation')
                    more.append(it);yield code
                preferred=more
        else:
            for parts in product(*(tuple(skeletons(tuple(r))) for r in regions.values())):
                for sk in skeletons(parts):yield from assignments(a,m,sk)
        for order in permutations(xs):
            for sk in skeletons(order):yield from assignments(a,m,sk)
    streams=[(xs,iter(stream(xs))) for xs in supports]
    seen=set()
    # A consumed source program earns a bounded first opportunity for new
    # arithmetic constructions; it does not supply those constructions.
    prior=[(xs,g) for xs,g in streams if any(p in owners for p in xs)]
    for _ in range(32 if len(f.args) in (9,10,11) else 16):
        for xs,gen in prior:
            try:code=next(gen)
            except StopIteration:continue
            m.pay('hyper_measure_reuse_offer')
            if code not in seen:seen.add(code);yield code,None
    while streams:
        nexts=[]
        for xs,gen in streams:
            try:code=next(gen)
            except StopIteration:continue
            m.pay('hyper_program_competition')
            nexts.append((xs,gen))
            if code not in seen:seen.add(code);yield code,None
        streams=nexts

def mode(f):
    if len(f.args)==4:return f.args[3].atom,False,False
    if len(f.args) in (7,9,10,11) and f.args[3].atom is False and type(f.args[5].atom) is bool:return False,True,f.args[5].atom
    raise Invalid('foreign occurrence frontier mode')

def program_mode(f):
    if len(f.args) in (4,7):return False,False
    if len(f.args) in (9,10,11) and type(f.args[7].atom) is bool and f.args[8].kind=='tuple':return True,f.args[7].atom
    raise Invalid('foreign compound program mode')

def composition_mode(f):
    if len(f.args) in (4,7,9):return False
    if len(f.args) in (10,11) and f.args[9].op=='gc/closure' and f.args[7].atom is False:return True
    raise Invalid('foreign composition mode')

def subprogram_mode(f):
    if not composition_mode(f):return False
    if len(f.args[9].args)!=4 or type(f.args[9].args[3].atom) is not bool:raise Invalid('foreign subprogram mode')
    return f.args[9].args[3].atom

def is_view(f):
    return len(f.args)==11 and f.args[4].op=='sv/graph'

def view_learning(f):
    return is_view(f) and f.args[10].args[6].args[0].atom

def economic_mode(f):
    if is_view(f):
        st=f.args[10]
        if st.op!='ec/stage' or len(st.args)!=7 or st.args[0].atom!=-1 or type(st.args[1].atom) is not bool or st.args[6].op!='sv/stage' or len(st.args[6].args)!=4 or type(st.args[6].args[0].atom) is not bool:raise Invalid('foreign view frontier')
        return True,st.args[1].atom
    if len(f.args) in (4,7,9,10):return False,False
    if len(f.args)==11 and f.args[10].op=='ec/stage' and len(f.args[10].args) in (2,3,4,5,6) and f.args[10].args[0].atom in range(min(5,len(f.args[10].args)) if len(f.args[10].args)>=4 else 3) and type(f.args[10].args[1].atom) is bool:return True,f.args[10].args[1].atom
    raise Invalid('foreign economic frontier')

def capability_mode(f):
    if not economic_mode(f)[0] or len(f.args[10].args)==2:return False
    if f.args[10].args[2].kind!='tuple':raise Invalid('foreign capability frontier')
    return True

def capability_composition_mode(f):
    if not capability_mode(f) or len(f.args[10].args)<4:return False
    O.need(f.args[10].args[3],'hc/stage',2)
    return True

def parameterized_mode(f):
    if not capability_composition_mode(f) or len(f.args[10].args)<5:return False
    O.need(f.args[10].args[4],'pi/stage',2)
    return True

def proof_composition_mode(f):
    if not parameterized_mode(f) or len(f.args[10].args) not in (6,7):return False
    O.need(f.args[10].args[5],'pc/stage',2)
    return True

def space(a,m,t,cat,counts=True,hyper=False,batch=False,programs=False,reuse=False,composition=False,learning=False,economics=False,feedback=False,capabilities=False,capability_composition=False,parameterized=False,proof_composition=False,views=False,view_learning=False):
    if hyper and counts or batch and not hyper or programs and not (hyper and batch) or reuse and not programs or composition and (not programs or reuse) or learning and not composition or economics and (not composition or learning) or (feedback or capabilities) and not economics or capability_composition and not capabilities or parameterized and not capability_composition or proof_composition and not parameterized:raise Invalid('foreign occurrence mode')
    if economics:
        from . import hypergraph_economics as EC
        return EC.open_space(a,m,t,cat,feedback,capabilities,capability_composition,parameterized,proof_composition,views,view_learning)
    from . import hypergraph_interfaces as HI
    from . import hypergraph_programs as GP
    try:f=GP.frontier(a,m,t,batch,cat,reuse,composition,learning) if programs else HI.frontier(a,m,t,batch) if hyper else frontier(a,m,t,counts)
    except Invalid:return None
    return plan_space(a,m,t,cat,f,hyper)

def plan_space(a,m,t,cat,f,hyper,limit=MAX_PLANS):
    rs=[];seen=set();owners=hyper_owners(a,m,f,cat) if hyper else {}
    def add(code,origin):
        if code in seen:return
        seen.add(code);w=construct(a,m,f,code)
        lineage=(a.seq(*(owners[p] for p in leaves(a,code) if p in owners)),) if hyper else ()
        rs.append(a.call('occurrence/recipe',code,w,origin if origin is not None else a.atom(None),*lineage))
    if proof_composition_mode(f):
        for code in f.args[10].args[5].args[1].args:
            add(code,None)
            if len(rs)>=limit:break
    for code,origin in transferred(a,m,f,cat):
        add(code,origin)
        if len(rs)>=min(MAX_TRANSFER,limit):break
    for code,origin in (hyper_cold(a,m,f,owners) if hyper else cold(a,m,f)):
        add(code,origin)
        if len(rs)>=limit:break
    if not rs:return None
    return a.call('occurrence/space',t,f,a.seq(*rs))

def credit(s):
    if s.op=='ec/space':return MAX_CREDIT
    return min(MAX_CREDIT,4096*len(s.args[2].args))

def initial(a,s):
    if s.op=='ec/space':
        from . import hypergraph_economics as EC
        return EC.initial(a,s)
    if mode(s.args[1])[2]:
        from . import hypergraph_runtime as H
        return H.initial(a,s)
    return CR.initial(a,s,False)

def advance(a,m,s):
    if s.op=='worklet/economic-search':
        from . import hypergraph_economics as EC
        return EC.advance(a,m,s)
    if s.op=='worklet/hyper-search':
        from . import hypergraph_runtime as H
        return H.advance(a,m,s)
    kind,out,obs=CR.advance(a,m,s)
    if kind=='winner':
        recipe,_,_,proof=CR.winner_parts(a,out)
        t,f,_=s.args[0].args
        return 'checked',a.call('occurrence/execution',t,f,proof,recipe),obs
    return kind,out,obs

def validate(a,m,t,cat,s,counts,hyper=False,batch=False,programs=False,reuse=False,composition=False,learning=False,economics=False,feedback=False,capabilities=False,capability_composition=False,parameterized=False,proof_composition=False,views=False,view_learning=False):
    sp=space(a,m,t,cat,counts,hyper,batch,programs,reuse,composition,learning,economics,feedback,capabilities,capability_composition,parameterized,proof_composition,views,view_learning)
    if sp is None:raise Invalid('checkpoint missing occurrence space')
    if economics:
        from . import hypergraph_economics as EC
        return EC.validate(a,m,sp,s)
    if batch:
        from . import hypergraph_runtime as H
        return H.validate(a,m,sp,s)
    active=CR.validate(a,m,sp,s,False)
    if active.op=='cold/winner':raise Invalid('checkpoint settled occurrence')

def execute(a,m,cat,receipt):
    t,f,proof,recipe=O.need(receipt,'occurrence/execution',4)
    if type(f.args[3].atom) is not bool:raise Invalid('occurrence mode')
    counts,hyper,batch=mode(f);programs,reuse=program_mode(f);composition=composition_mode(f);learning=subprogram_mode(f)
    economics,feedback=economic_mode(f)
    if economics:
        from . import hypergraph_economics as EC
        sp=EC.stage_space(a,m,t,cat,f.args[10].args[0].atom,feedback,capability_mode(f),capability_composition_mode(f),parameterized_mode(f),proof_composition_mode(f),is_view(f),view_learning(f))
    else:sp=space(a,m,t,cat,counts,hyper,batch,programs,reuse,composition,learning)
    if sp is None or f is not sp.args[1] or recipe not in sp.args[2].args:raise Invalid('unoffered occurrence recipe')
    # A single offered recipe is rehearsed independently. The live sequence
    # is separately audited, and all premises of the exact root are replayed.
    s=initial(a,a.call('occurrence/space',t,f,a.seq(recipe)))
    from . import hypergraph_runtime as H
    for _ in range((H.MAX_EXTENDED if batch else CR.MAX_TRIAL)+4):
        kind,out,_=advance(a,m,s)
        if kind=='checked':
            if out is not receipt:raise Invalid('occurrence receipt differs')
            return proof
        if kind in ('refused','exhausted'):break
        s=out
    raise Invalid('occurrence unrehearsed receipt')
