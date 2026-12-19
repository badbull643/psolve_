"""CP62: anti-unify checked incidence programs, compete typed slot bindings.

No source numeric result enters a definition. Constraints are the intersection
of observed unary anchor and ordered pair incidence relations. A binding is
an executable receipt-checked call, not an axiom or a target answer.
"""
from hashlib import sha256
import json
from fractions import Fraction
from . import base_objects as O,hypergraph_programs as GP,hypergraph_composition as GC
from . import hypergraph_capabilities as HC,hypergraph_interfaces as HI
from .program_kernel import Invalid

MAX_SLOTS=4
MAX_INTERFACES=12
MAX_SELECTORS=32
MAX_MATCH=128
MAX_BINDINGS=6
MAX_PORTS=10

def selector_type(a,p):
    if p.op=='gp/reach':
        O.need(p,p.op,1);return a.seq(a.symbol(p.op))
    if p.op=='gp/incident':
        fam,_=O.need(p,p.op,2)
        if fam.atom not in ('identity','constructor'):raise Invalid('pi family')
        return a.seq(a.symbol(p.op),fam)
    raise Invalid('pi selector')

def abstract(a,m,p):
    slots=[]
    def visit(q):
        m.pay('pi_abstract')
        if q.op in ('gp/reach','gp/incident'):
            if q not in slots:slots.append(q)
            if len(slots)>MAX_SLOTS:raise Invalid('pi slot bound')
            return a.call('pi/slot',a.atom(slots.index(q)),selector_type(a,q))
        if q.op not in ('gp/fold','gp/set','gp/scalar'):raise Invalid('pi abstract instruction')
        return a.call(q.op,q.args[0],*(visit(x) for x in GC.children(q)))
    return visit(p),tuple(slots)

def pattern_contract(a,m,p):
    types=[];size=0;heads=HI.reducers(a)
    def visit(q,d):
        nonlocal size
        size+=1;m.pay('pi_contract')
        if size>GP.MAX_AST-1 or d>=GP.MAX_DEPTH:raise Invalid('pi body bound')
        if q.op=='pi/slot':
            i,t=O.need(q,q.op,2);i=i.atom
            if type(i) is not int or not 0<=i<MAX_SLOTS or i>len(types):raise Invalid('pi slot index')
            if t.kind!='tuple' or tuple(x.atom for x in t.args) not in (('gp/reach',),('gp/incident','identity'),('gp/incident','constructor')):raise Invalid('pi slot type')
            if i==len(types):types.append(t)
            elif types[i] is not t:raise Invalid('pi repeated slot type')
            return 'set'
        if q.op=='gp/fold':
            h,x=O.need(q,q.op,2)
            if h not in heads or visit(x,d+1)!='set':raise Invalid('pi fold')
            return 'numeric'
        if q.op in ('gp/set','gp/scalar'):
            h,l,r=O.need(q,q.op,3);kind='set' if q.op=='gp/set' else 'numeric'
            if (h.atom not in GP.SET_HEADS if kind=='set' else h not in heads) or visit(l,d+1)!=kind or visit(r,d+1)!=kind:raise Invalid('pi binary')
            return kind
        raise Invalid('pi pattern instruction')
    kind=visit(p,0)
    if size<2 or not types:raise Invalid('pi noncompound')
    return tuple(types),kind,size

def definition(a,m,p,facts):
    types,kind,_=pattern_contract(a,m,p)
    if facts.kind!='tuple':raise Invalid('pi constraint sequence')
    fs=a.value(facts)
    if any(type(f) is not tuple or len(f)!=4 or type(f[0]) is not str or type(f[1]) is not int or type(f[2]) is not int or type(f[3]) is not str for f in fs):raise Invalid('pi constraint shape')
    if tuple(sorted(set(fs)))!=fs:raise Invalid('pi constraint order')
    for tag,i,j,value in fs:
        m.pay('pi_constraint_check')
        if type(i) is not int or not 0<=i<len(types) or type(j) is not int:raise Invalid('pi constraint index')
        if tag in ('open','constructor'):
            if j!=-1 or value not in ('yes','no'):raise Invalid('pi unary fact')
        elif tag=='relation':
            if not i<j<len(types) or value not in ('equal','subset','superset','disjoint','overlap'):raise Invalid('pi relation fact')
        else:raise Invalid('pi unknown constraint')
    args=(p,a.seq(*types),a.symbol(kind),facts)
    raw=json.dumps(a.pack(a.seq(*args)),sort_keys=True,separators=(',',':')).encode()
    m.pay('pi_content_name',1+len(raw)//64)
    return a.call('pi/definition',a.symbol('pi:'+sha256(raw).hexdigest()),*args)

def substitute(a,m,p,selectors):
    m.pay('pi_substitute')
    if p.op=='pi/slot':return selectors[p.args[0].atom]
    return a.call(p.op,p.args[0],*(substitute(a,m,q,selectors) for q in GC.children(p)))

def instantiate(a,m,d,selectors):
    return a.call('gp/bind',d,a.seq(*selectors),substitute(a,m,d.args[1],selectors))

def materialize(a,m,p):
    d,ss,body=O.need(p,'gp/bind',3)
    _,pattern,types,kind,facts=O.need(d,'pi/definition',5)
    if definition(a,m,pattern,facts) is not d or ss.kind!='tuple' or len(ss.args)!=len(types.args) or len(set(ss.args))!=len(ss.args):raise Invalid('pi binding contract')
    if tuple(selector_type(a,s) for s in ss.args)!=types.args or substitute(a,m,pattern,ss.args) is not body:raise Invalid('pi binding substitution')
    return body,kind.atom

def facts(m,hg,records):
    owners={e.args[3] for e in hg.args[2].args if e.args[0].atom=='constructor'}
    out=[];sets=[]
    for i,r in enumerate(records):
        m.pay('pi_anchor_fact')
        v=r.args[3] if r.args[0].op=='gp/reach' else r.args[3].args[3]
        out.extend((('open',i,-1,'yes' if v.args[2].atom else 'no'),('constructor',i,-1,'yes' if v in owners else 'no')))
        s=set(r.args[1].args)
        for j,t in enumerate(sets):
            m.pay('pi_relation_fact',1+len(t)+len(s))
            rel='equal' if t==s else 'subset' if t<s else 'superset' if t>s else 'disjoint' if not t&s else 'overlap'
            out.append(('relation',j,i,rel))
        sets.append(s)
    return tuple(sorted(out))

def check_binding(a,m,hg,p,run,depth):
    body,kind=materialize(a,m,p)
    records=tuple(run(s,depth+1) for s in p.args[1].args)
    if not set(a.value(p.args[0].args[4]))<=set(facts(m,hg,records)):raise Invalid('pi target structural constraint')
    return body,kind

def acquire(a,m,cat):
    from . import construction_learning as CL,occurrence_interfaces as OI
    _,entries=CL.catalogue_parts(cat);groups={}
    for e in entries:
        m.pay('pi_origin')
        if e.op!='definition/choice-origin-occurrence':continue
        r=e.args[3].args[1];f=r.args[1]
        if len(f.args)!=11:continue
        measurements={x.args[0]:x for x in f.args[6].args};prices={x.args[0]:x.args[2] for x in f.args[9].args[2].args}
        seen=set()
        for code in OI.leaves(a,r.args[3].args[0]):
            if code.op!='choice/hyper-program':continue
            if code not in measurements or code not in prices:raise Invalid('pi missing checked source')
            lookup={};todo=[measurements[code].args[2]]
            while todo:
                x=todo.pop();m.pay('pi_receipt_visit');lookup[x.args[0]]=x;todo.extend(x.args[2].args)
            plain=HC.expand(a,m,code.args[0])
            for sub in GC.nodes(plain):
                if not GC.children(sub):continue
                try:p,ss=abstract(a,m,sub);_,kind,size=pattern_contract(a,m,p)
                except Invalid:continue
                if p in seen:continue
                seen.add(p)
                if p not in groups and len(groups)>=64:continue
                if not all(s in lookup for s in ss):raise Invalid('pi source selector lacks receipt')
                fs=facts(m,f.args[4],tuple(lookup[s] for s in ss))
                groups.setdefault(p,[]).append((e,code,sub,ss,fs,prices[code],size))
    ranked=[]
    for p,es in groups.items():
        if len(es)<2:continue
        common=set(es[0][4]).intersection(*(set(x[4]) for x in es[1:]))
        paid=sum(x[5].atom for x in es)
        ranked.append((-len(es),-es[0][6],Fraction(paid,len(es)),p,es,tuple(sorted(common)),paid))
    ranked.sort(key=lambda x:x[:3])
    return tuple(a.call('pi/acquired',definition(a,m,p,a.datum(fs)),a.seq(*(a.call('pi/example',e,code,sub,a.seq(*ss),a.datum(f),cost) for e,code,sub,ss,f,cost,_ in es)),a.atom(paid)) for _,_,_,p,es,fs,paid in ranked[:MAX_INTERFACES])

def measurements(a,m,hg,cat):
    acquired=acquire(a,m,cat);out=[];selected=[];trials=[];values=set();seen=set();bound=[];quote=0;failed=0;dups=0;checks=0
    if acquired:
        run,receipt=GC.measured_runner(a,m,hg)
        inc,regions=GP.seeds(a,m,hg)
        paths=sorted((v.args[0] for v in hg.args[1].args if len(v.args[0].args)>2),key=lambda p:(len(p.args),tuple(x.atom for x in p.args)))
        candidates=tuple(dict.fromkeys((*inc,*regions,*(a.call('gp/reach',p) for p in paths))))[:MAX_SELECTORS]
        pool={}
        for s in candidates:
            r,price=run(s);quote+=price
            if r is not None:pool.setdefault(selector_type(a,s),[]).append((s,r))
        def support(r):
            m.pay('pi_support')
            if r.args[1].kind=='tuple':return frozenset(r.args[1].args)
            return frozenset().union(*(support(c) for c in r.args[2].args))
        def offer(p,limit):
            nonlocal quote,failed,dups
            if p in seen:return
            seen.add(p);r,price=run(p);quote+=price
            if r is None:
                failed+=1;trials.append(a.call('pi/trial',p,a.symbol('binding-refused'),a.atom(price),a.atom(None)));return
            if r.args[1].kind=='tuple':
                if r.args[1].args:bound.append(p)
                trials.append(a.call('pi/trial',p,a.symbol('set-bound'),a.atom(price),r));return
            try:rec=receipt(p)
            except Invalid:
                failed+=1;trials.append(a.call('pi/trial',p,a.symbol('binding-refused'),a.atom(price),a.atom(None)));return
            vs=support(r);key=r.args[1],vs
            if key in values or len(out)>=limit:
                dups+=1;trials.append(a.call('pi/trial',p,a.symbol('not-offered'),a.atom(price),rec));return
            values.add(key)
            if p.op=='gp/bind':bound.append(p)
            out.append(rec);selected.append(a.call('gc/selected',rec.args[0],a.atom(len(out)-1),a.atom(price),a.atom(len(vs))))
            trials.append(a.call('pi/trial',p,a.symbol('offered'),a.atom(price),rec))
        for d,examples,_ in (x.args for x in acquired):
            types=d.args[2].args;constraints=set(a.value(d.args[4]));old={x.args[3].args for x in examples.args};local=0;matches=0
            def search(ss,rs):
                nonlocal checks,local,matches
                if local>=MAX_MATCH or matches>=2 or len(out)>=MAX_BINDINGS:return
                i=len(ss)
                if i==len(types):
                    if ss not in old:
                        matches+=1;offer(instantiate(a,m,d,ss),MAX_BINDINGS)
                    return
                for s,r in pool.get(types[i],()):
                    if local>=MAX_MATCH or matches>=2 or len(out)>=MAX_BINDINGS:break
                    local+=1;checks+=1;m.pay('pi_binding_trial')
                    if s in ss:continue
                    actual=set(facts(m,hg,(*rs,r)))
                    required={f for f in constraints if f[1]<=i and f[2]<=i}
                    if required<=actual:search((*ss,s),(*rs,r))
            search((),())
        # Bound set and scalar calls may themselves enter a generic typed
        # composition. Their definition bodies remain independently checked.
        nums=[p for p in bound if p.args[0].args[3].atom=='numeric']
        sets=[p for p in bound if p.args[0].args[3].atom=='set']
        def proposals():
            for x in sets:
                for h in HI.reducers(a):yield GP.fold(a,h,x)
            for i,x in enumerate(nums):
                for y in nums[i:]:
                    for h in HI.reducers(a):yield GP.combine(a,h,x,y);yield GP.combine(a,h,y,x)
        for i,p in enumerate(proposals()):
            if i>=16 or len(out)>=MAX_PORTS:break
            m.pay('pi_compose_proposal')
            try:call=a.call('gp/invoke',HC.definition(a,m,p))
            except Invalid:continue
            offer(call,MAX_PORTS)
    stats=(('set_trials',0),('scalar_trials',len(seen)),('failed_trials',failed),('evaluation_quote',quote),('duplicate_results',dups),('pair_trials',checks),('owned_bindings',len(out)))
    trace=a.call('gc/closure',a.seq(),a.seq(*(a.call('gc/stat',a.symbol(k),a.atom(v)) for k,v in stats)),a.seq(*selected),a.atom(False))
    return tuple(out),trace,acquired,tuple(trials)
