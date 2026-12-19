"""V129/130 typed open-obligation planning and V198 checked repair boundary.

This is syntax-only one-way sorted unification, not the historical arithmetic
unifier or finite validity-mask search. The source is a live bounded proof
obstruction, not a mathematical counterexample. Outputs are proposals.
"""
from . import base_objects as O, scoped_proof as C, proof_rules as Q, elementary as E, definition_growth as D
from .program_kernel import Invalid

MAX_TEMPLATES=4
MAX_FILLS=6
MAX_CANDIDATES=12
MAX_NODES=48
MAX_DEPTH=12
MAX_SITES=64

def pay(m,k,n=1):
    if m is not None:m.pay(k,n)

def sort(a,m,t,open_ok=False):
    """Check existing elementary *syntax* and expansion bounds; never step."""
    n=0
    def visit(x,depth):
        nonlocal n
        pay(m,'repair_type_site');n+=1
        if n>MAX_NODES or depth>MAX_DEPTH:raise Invalid('repair syntax bound')
        if x.op=='repair/hole' and open_ok:
            k,ty=O.need(x,'repair/hole',2)
            if k.kind!='atom' or type(k.atom) is not int or not 0<=k.atom<MAX_TEMPLATES or ty.kind!='symbol' or ty.atom!='N':
                raise Invalid('repair hole sort')
            return 'N'
        if x.op=='term/const':
            if E.sort(Q.literal(a,x))!='N':raise Invalid('repair nonnumeric literal')
            return 'N'
        sig=D.PRIMITIVES.get(x.op[5:] if x.op and x.op.startswith('term/') else '')
        if sig is None or tuple(visit(y,depth+1) for y in x.args)!=sig[0]:
            raise Invalid('repair nonclosed numeric syntax')
        return sig[1]
    return visit(t,0)

def abstract(a,m,t,selected,hole):
    """V130 shared typed hole: exact repeated occurrences bind together."""
    pay(m,'repair_abstract_site')
    if t is selected:return hole
    if t.op=='term/const':return t
    return a.call(t.op,*(abstract(a,m,x,selected,hole) for x in t.args))

def match(a,m,pattern,value,env):
    """Sorted one-way unification. A closed replacement cannot contain a
    metavariable (the restricted occurs/capture guard). Copy per branch."""
    sort(a,m,pattern,True);sort(a,m,value)
    out=dict(env)
    for k,v in out.items():
        if k.op!='repair/hole':raise Invalid('foreign typed repair binding')
        sort(a,m,k,True);sort(a,m,v)
    def walk(p,v):
        pay(m,'repair_unify_site')
        if p.op=='repair/hole':
            old=out.get(p)
            if old is not None:return old is v
            try:sort(a,m,v)
            except Invalid:return False
            out[p]=v;return True
        if p.op=='term/const':return p is v
        return p.op==v.op and len(p.args)==len(v.args) and all(walk(x,y) for x,y in zip(p.args,v.args))
    return out if walk(pattern,value) else None

def fill(a,m,pattern,bindings):
    sort(a,m,pattern,True)
    def walk(p):
        pay(m,'repair_fill_site')
        if p.op=='repair/hole':
            if p not in bindings:raise Invalid('unbound typed repair hole')
            v=bindings[p];sort(a,m,v);return v
        if p.op=='term/const':return p
        return a.call(p.op,*(walk(x) for x in p.args))
    t=walk(pattern);sort(a,m,t)
    if match(a,m,pattern,t,{})!=bindings:raise Invalid('repair shared binding mismatch')
    return t

def substituted_sites(a,m,goal,blocked,w):
    """Match the actual lexical substitution, not incidental equal literals."""
    binder,_,body=O.need(goal,'term/exists',3)
    count=0;paths=[]
    def walk(old,new,path):
        nonlocal count
        pay(m,'repair_demand_site');count+=1
        if count>MAX_SITES or len(path)>MAX_DEPTH:return
        if old is binder and new is w:paths.append(path);return
        if old is new or old.kind!='apply' or new.kind!='apply' or old.op!=new.op or len(old.args)!=len(new.args):return
        if old.op=='term/const':return
        for i,(x,y) in enumerate(zip(old.args,new.args)):
            if count>=MAX_SITES:break
            walk(x,y,path+(i,))
    walk(body,blocked,())
    return tuple(paths)

def templates(a,m,parent,edge):
    rule,payload,needs=O.need(edge,'agenda/edge',3)
    goal,_=O.need(parent,'task/prove',2);w,=payload.args
    if rule.atom!='exists-intro' or len(needs.args)!=2:raise Invalid('repair not a witnessed inference')
    sort(a,m,w)
    blocked,_=O.need(needs.args[1],'task/prove',2)
    paths=substituted_sites(a,m,goal,blocked,w)
    hole=a.call('repair/hole',a.atom(0),a.symbol('N'));rows=[];seen=set()
    def offer(path,selected):
        if len(rows)>=MAX_TEMPLATES:return
        try:
            source=Q.at(blocked,path)
            sort(a,m,source);sort(a,m,selected)
            if source is selected:return # open identity is not construction
            pattern=abstract(a,m,source,selected,hole)
            if pattern is source or pattern in seen:return
            b=match(a,m,pattern,source,{})
            if b!={hole:selected}:raise Invalid('repair source binding')
            seen.add(pattern);rows.append(a.call('repair/template',a.datum(path),selected,pattern))
        except Invalid:return
    for path in paths:
        # Reopen a typed proper ancestor of the substituted site in the actual
        # blocked premise. No interpretation of comparison or arithmetic.
        for i in range(len(path)-1,-1,-1):
            offer(path[:i],w)
            if len(rows)>=MAX_TEMPLATES:break
        if len(rows)>=MAX_TEMPLATES:break
        # Also repair a proper numeric component of the failed witness itself.
        if w.op!='term/const':
            for i,(relative,part) in enumerate(Q.sites(w)):
                if i>=MAX_SITES or len(rows)>=MAX_TEMPLATES:break
                if relative:offer(path,part)
    return tuple(rows)

def parts(a,m,t,memo=None):
    parent,edge,prefix,failure,ts,fills=O.need(t,'task/repair',6)
    g,c=O.need(parent,'task/prove',2)
    if g.op!='term/exists' or c is not C.empty(a):raise Invalid('repair scope')
    rule,payload,needs=O.need(edge,'agenda/edge',3)
    if rule.kind!='symbol' or rule.atom!='exists-intro' or payload.kind!='tuple' or len(payload.args)!=1 or needs.kind!='tuple' or len(needs.args)!=2:
        raise Invalid('repair source edge')
    # Rule is structural existential substitution; all actual mathematical
    # proof requests downstream remain independently checked.
    if C.checked_premises(a,m if m is not None else a,parent,'exists-intro',payload.args)!=needs.args:
        raise Invalid('repair foreign premise vector')
    bound,value,proof=O.need(prefix,'task/result',3)
    if bound is not needs.args[0] or value is not C.result_value(a,bound):raise Invalid('repair prefix')
    if memo is not None and memo.get(bound) is not prefix:raise Invalid('repair prefix not checked')
    if failure.kind!='atom' or type(failure.atom) is not str or not failure.atom:
        raise Invalid('repair bounded failure receipt')
    if ts.kind!='tuple' or not ts.args or ts.args!=templates(a,m,parent,edge):raise Invalid('repair template provenance')
    if fills.kind!='tuple' or not 1<=len(fills.args)<=MAX_FILLS or len(set(fills.args))!=len(fills.args):
        raise Invalid('repair fill pool')
    for f in fills.args:sort(a,m,f)
    return parent,edge,prefix,failure,ts.args,fills.args

def observed_fills(a,m,pool):
    fs=[]
    for v in pool[:MAX_FILLS]:
        try:sort(a,m,v)
        except Invalid:continue
        fs.append(v)
    return tuple(fs)

def verify_pool(a,m,t,pool):
    # A plan may retain a shorter prefix if more syntax was admitted since
    # creation. A checkpoint cannot introduce an arbitrary replacement term.
    fs=t.args[5].args
    if not any(fs==observed_fills(a,m,pool[:n]) for n in range(1,min(MAX_FILLS,len(pool))+1)):
        raise Invalid('repair fill provenance')

def request(a,m,parent,edge,prefix,failure,pool):
    ts=templates(a,m,parent,edge)
    if not ts:return None
    fs=observed_fills(a,m,pool)
    if not fs:return None
    t=a.call('task/repair',parent,edge,prefix,failure,a.seq(*ts),a.seq(*fs))
    parts(a,m,t);return t

def compute(a,m,t,memo):
    parent,edge,prefix,_,ts,fs=parts(a,m,t,memo)
    w=edge.args[1].args[0];seen={w};rows=[]
    hole=a.call('repair/hole',a.atom(0),a.symbol('N'))
    # Fair fixed fill-first interleaving; the finite iteration is syntax over
    # observed B objects, not a mathematical domain or an input grid.
    for f in fs:
        for template in ts:
            pay(m,'repair_template_trial')
            try:v=fill(a,m,template.args[2],{hole:f})
            except Invalid:continue
            if v in seen:continue
            seen.add(v);rows.append(a.call('repair/candidate',template,f,v))
            if len(rows)>=MAX_CANDIDATES:break
        if len(rows)>=MAX_CANDIDATES:break
    return a.call('evidence/typed-repair',t,a.seq(*rows))

def binding(a,m,t,p,memo):
    bound,rows=O.need(p,'evidence/typed-repair',2)
    if bound is not t or rows.kind!='tuple' or compute(a,m,t,memo) is not p:
        raise Invalid('foreign typed repair evidence')
    return a.call('result/repair-candidates',rows)
