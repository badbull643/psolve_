"""V130 typed open obligation agenda, V129 exact register DAG, V208 trace names.

Search is over *structural service programs*, not mathematical values,
carriers, rows or a supplied solver. Candidates are ordinary B service tasks;
their receipts and any proof dependencies are checked by the existing runtime.
An unsuccessful candidate says nothing about mathematical impossibility.
"""
from . import base_objects as O, dependent_build as DB, scoped_proof as C, service_learning as SL, operation_algebra as A
from .program_kernel import Invalid

MAX_DEPTH=4
MAX_PATTERN=32
MAX_CHOICES=12
MAX_PLANS=16
MAX_DEBT_PLANS=4
MAX_ORIGINS=4
MAX_SCAN=24
MAX_TICKETS=4096


def typ(a,name):return a.call('type/'+name)
def request(a,anchor,types,values,pattern):
    return a.call('task/synthesize',anchor,a.seq(*types),a.seq(*values),pattern)


def pattern_shape(a,p,holes,depth=0,counter=None):
    if counter is None:counter=[0]
    a.pay('construction_pattern');counter[0]+=1
    if depth>=DB.MAX_DEPTH or counter[0]>MAX_PATTERN:raise Invalid('construction pattern bound')
    if p.op in ('synth/type','synth/hole'):
        if p.op=='synth/type':ty,=O.need(p,p.op,1)
        else:
            i,ty=O.need(p,p.op,2)
            if type(i.atom) is not int or not 0<=i.atom<DB.MAX_STEPS:raise Invalid('typed construction hole index')
            if i in holes and holes[i] is not ty:raise Invalid('inconsistent shared hole sort')
            holes[i]=ty
        DB.type_shape(a,ty)
        # Exact request identity is a *goal guard*, not a literal captured in
        # the generated definition. Generalize its result interface to receipt.
        return typ(a,'receipt') if ty.op=='type/result-of' else ty
    if p.op=='synth/return-for':
        O.need(p,p.op,0)
        return typ(a,'return-request')
    if p.op=='synth/source':
        i,=O.need(p,p.op,1)
        if i.kind!='atom' or type(i.atom) is not int or not 0<=i.atom<DB.MAX_STEPS:raise Invalid('construction source position')
        return typ(a,'object')
    if p.op=='synth/observes':
        k,xs=O.need(p,p.op,2)
        if k.kind!='symbol' or k.atom not in A.SPECS or k.atom in A.DIRECT or xs.kind!='tuple' or len(xs.args)!=len(A.SPECS[k.atom][1]):raise Invalid('observation demand arity')
        for x in xs.args:
            if x.op not in ('synth/source','synth/observes','synth/type'):raise Invalid('observation guard requires source, observation or type')
            pattern_shape(a,x,holes,depth+1,counter)
        return A.observation_type(a,k.atom)
    if p.op=='synth/name-of':
        i,=O.need(p,p.op,1)
        if i not in holes or holes[i].op not in ('type/receipt','type/service-result','type/result-of','type/name-receipt'):
            raise Invalid('name guard requires prior checked receipt hole')
        return typ(a,'name-receipt')
    if p.op in ('synth/tuple','synth/tagged'):
        if p.op=='synth/tuple':xs,=O.need(p,p.op,1);tag=None
        else:
            tag,xs=O.need(p,p.op,2)
            if tag.kind!='symbol' or not tag.atom.startswith('object/'):raise Invalid('construction data tag')
        if xs.kind!='tuple' or len(xs.args)>DB.MAX_STEPS:raise Invalid('construction pattern arity')
        ts=a.seq(*(pattern_shape(a,x,holes,depth+1,counter) for x in xs.args))
        return a.call('type/tuple',ts) if tag is None else a.call('type/tagged',tag,ts)
    raise Invalid('unadmitted construction pattern')


def parts(a,t,memo=None):
    anchor,types,values,pattern=O.need(t,'task/synthesize',4)
    O.need(anchor,'task/prove',2);C.validate_task(a,anchor)
    if types.kind!='tuple' or values.kind!='tuple' or len(types.args)!=len(values.args) or len(types.args)>=DB.MAX_STEPS:
        raise Invalid('construction input vector')
    for ty,v in zip(types.args,values.args):
        DB.type_shape(a,ty);DB.typecheck(a,a,ty,v,memo)
        # Values declared as checked receipts must not be supplied from an
        # untrusted store; DB.typecheck rechecks live ownership when provided.
    out=pattern_shape(a,pattern,{})
    # Source positions name only actual supplied B operands (0 is anchor).
    pending=[pattern]
    while pending:
        p=pending.pop();a.pay('construction_source_guard')
        if p.op=='synth/source' and p.args[0].atom>len(values.args):raise Invalid('construction source absent')
        if p.op in ('synth/observes','synth/tuple','synth/tagged'):pending.extend(p.args[-1].args)
    DB.type_shape(a,out)
    return anchor,types.args,values.args,pattern,out


def matches(a,t,value,memo):
    anchor,_,values,pattern,_=parts(a,t,memo);holes={};inputs=(anchor,*values)
    def go(p,v):
        a.pay('construction_guard')
        if p.op in ('synth/type','synth/hole'):
            ty=p.args[-1];DB.typecheck(a,a,ty,v,memo)
            if p.op=='synth/hole':
                i=p.args[0]
                if i in holes and holes[i] is not v:raise Invalid('shared construction result differs')
                holes[i]=v
        elif p.op=='synth/return-for':
            DB.typecheck(a,a,typ(a,'return-request'),v,memo)
            q,lift=v.args
            if q is not anchor:raise Invalid('constructed return goal differs')
            for r in values:
                if r.op=='task/result' and r.args[0] is lift:
                    DB.checked(r,memo);C.return_request(a,v,r);break
            else:raise Invalid('constructed return lift not supplied')
        elif p.op=='synth/source':
            if v is not inputs[p.args[0].atom]:raise Invalid('construction source guard differs')
        elif p.op=='synth/observes':
            k,xs=p.args;A.checked_observation(a,v,k.atom,memo)
            for x,y in zip(xs.args,v.args[1].args):go(x,y)
        elif p.op=='synth/name-of':
            source=holes[p.args[0]];q,raw,_=DB.checked(source,memo)
            name,output,proof=DB.checked(v,memo)
            expected=a.call('claim',q,raw)
            if name is not a.call('task/name',expected) or output is not a.call('definition/checked',expected) or proof is not a.call('proof/task-dependency',source):
                raise Invalid('dependent name binding differs')
        else:
            xs=p.args[-1]
            if (p.op=='synth/tuple' and v.kind!='tuple' or p.op=='synth/tagged' and v.op!=p.args[0].atom or len(xs.args)!=len(v.args)):
                raise Invalid('constructed output shape differs')
            for x,y in zip(xs.args,v.args):go(x,y)
    go(pattern,value)
    return True


def named_signature(a,d):
    ts,_,_,out=DB.template_shape(a,d)
    return a.call('type/callable',ts,out)


def collect(a,memo,cut):
    """Frozen prefix, actual prior checked names only, no catalogue at startup.

    Reuse CP24 trace induction on distinct checked service episodes and names
    of earlier successful synthesis tasks. No earlier concrete result is
    offered as a value. Recompute the bounded collection from memo order on
    checkpoint restore; never include the current synthesis's child results.
    """
    if type(cut) is not int or not 0<=cut<=len(memo):raise Invalid('construction source prefix')
    prefix=[]
    for i,r in enumerate(memo.values()):
        if i>=cut:break
        a.pay('construction_origin_visit')
        if r.args[0].op in ('task/service','task/synthesize'):
            prefix.append(r)
            if len(prefix)>MAX_SCAN:prefix.pop(0)
    names=[];seen=set();previous={}
    for r in prefix:
        a.pay('construction_origin_candidate')
        t=r.args[0]
        if t.op=='task/synthesize':
            d,_=O.need(r.args[1],'result/synthesis',2)
            from .strategy_composition import Memo
            factored=isinstance(memo,Memo) and memo.enabled
            origin=a.call('synth/checked-task-name' if factored else 'synth/previous-name',t if factored else r,d)
        else:
            try:
                q,rows,_=SL.source(a,a,r,memo);key=SL.key(a,q,rows)
                old=previous.get(key)
                if old is None:previous[key]=r;continue
                if old.args[0].args[2] is q.args[2]:continue
                trace=SL.derive(a,a,old,r,memo);d=trace.args[1]
                from .strategy_composition import Memo
                if isinstance(memo,Memo) and memo.enabled:
                    origin=a.call('synth/checked-trace-name',a.seq(*(z.args[0] for z in trace.args[3].args)),d)
                else:origin=a.call('synth/trace-name',trace,d)
            except SL.ERRORS:continue
        if d in seen:continue
        # Prevent repeated expression expansion from swallowing the bounded
        # search: only canonical, already checked service templates admitted.
        try:named_signature(a,d)
        except Invalid:continue
        seen.add(d);names.append(origin)
        if len(names)>=MAX_ORIGINS:break
    return a.seq(*names)


def compatible(a,actual,wanted):
    a.pay('construction_type_link')
    if actual is wanted or wanted.op=='type/object':return True
    if wanted.op=='type/operation' and actual.op=='type/operation-of':return True
    if wanted.op=='type/task-request' and actual.op in ('type/proof-request','type/return-request','type/service-request'):return True
    if wanted.op=='type/b-vector' and actual.op=='type/tuple':return True
    if wanted.op=='type/atom' and actual.op=='type/b-index':return True
    if wanted.op=='type/variant':return any(compatible(a,actual,x) for x in wanted.args[0].args)
    if actual.op=='type/variant':return all(compatible(a,x,wanted) for x in actual.args[0].args)
    if wanted.op=='type/receipt' or wanted.op=='type/result-of':
        return actual.op in ('type/receipt','type/name-receipt','type/service-result','type/result-of')
    # Relation names are a subtype of structural callables with the same
    # ordered signature, not a predicate evaluator.
    if wanted.op=='type/service' and actual.op in ('type/callable','type/relation'):return True
    if wanted.op=='type/callable' and actual.op=='type/relation':return actual.args==wanted.args
    return False


class Planner:
    """Bounded goal-first syntax search; each candidate is a B program DAG.

    The target shape is a type/identity guard, not an answer source. Only
    supplied typed inputs and previously generated executable names are leaves.
    Constructors, projections, calls, request, checked payload and name are
    the existing CP24 register expressions. No math term evaluation here.
    """
    def __init__(self,a,t,origins):
        self.a=a;self.t=t;self.anchor,self.types,self.values,self.pattern,self.out=parts(a,t)
        self.origins=origins;self.tickets=0;self.cache={};self.leaves=[];self.callables=[]
        types=(typ(a,'proof-request'),*self.types)
        # Actual problem-independent object inputs first, implicit anchor last.
        for i in (*range(1,len(types)),0):
            self.leaf(a.call('syn/arg',a.atom(i)),types[i],0)
        for origin in origins.args:
            op=A.from_origin(a,origin);sig,d=A.descriptor(a,op)
            self.leaf(a.call('syn/captured',op),a.call('type/operation-of',sig),0)
        self.core_cache={}

    def tick(self):
        self.a.pay('construction_ticket');self.tickets+=1
        if self.tickets>MAX_TICKETS:raise Invalid('construction syntax ticket bound')

    def leaf(self,e,ty,depth):
        self.tick();a=self.a
        if len(self.leaves)>=64:return
        self.leaves.append((e,ty))
        if ty.op in ('type/callable','type/relation'):self.callables.append((e,ty))
        if ty.op=='type/operation-of':
            self.leaf(a.call('syn/op-definition',e),ty.args[0],depth+1)
        if ty.op=='type/observation' and depth<2:
            self.leaf(a.call('syn/observed-value',e),A.payload_type(a,ty.args[0].atom),depth+1)
        if depth>=2:return
        xs=ty.args[0].args if ty.op=='type/tuple' else ty.args[1].args if ty.op=='type/tagged' else ()
        for i,x in enumerate(xs):self.leaf(a.call('syn/project',e,a.atom(i)),x,depth+1)

    def vectors(self,pools):
        # Bounded interleaving over candidate syntax expressions only.
        rows=[()]
        for pool in pools:
            if not pool:return ()
            out=[]
            for x in pool:
                for row in rows:
                    self.tick();out.append((*row,x))
                    if len(out)>=MAX_CHOICES:break
                if len(out)>=MAX_CHOICES:break
            rows=out
        return rows

    def core_options(self,wanted):
        a=self.a
        if wanted in self.core_cache:return self.core_cache[wanted]
        selected=[]
        if wanted.op not in ('type/observation','type/name-receipt','type/receipt','type/operation','type/operation-of','type/service-result','type/service','type/b-index','type/b-vector','type/return-request'):
            self.core_cache[wanted]=();return ()
        for code,spec in A.SPECS.items():
            out=A.typ(a,spec[2]) if code in A.DIRECT else A.observation_type(a,code)
            # Only result-directed structural alternatives. Broad object and
            # ordinary scalar holes retain their existing direct routes.
            wants=wanted is out or wanted.op in ('type/operation','type/operation-of','type/service-result')
            payload=code not in A.DIRECT and wanted.op in ('type/service','type/b-index','type/b-vector','type/return-request') and A.payload_type(a,code) is wanted
            if not (wants or payload):continue
            sig=a.call('type/callable',a.seq(*(A.typ(a,k) for k in spec[1])),out)
            if wanted.op in ('type/service-result','type/operation-of') and wanted.args[0] is not sig:continue
            op=A.core(a,code)
            selected.append((op,sig,payload))
        self.core_cache[wanted]=tuple(selected);return tuple(selected)

    def options(self,wanted,depth):
        a=self.a;k=(wanted,depth)
        if k in self.cache:return self.cache[k]
        result=[];seen=set()
        def add(x):
            self.tick()
            if x not in seen and len(result)<MAX_CHOICES:seen.add(x);result.append(x)
        # Type-compatible inputs and structural projections are direct.
        for e,ty in self.leaves:
            if compatible(a,ty,wanted):add(e)
        # A return-for guard requires the exact supplied proof receipts and
        # anchor. Do not spend syntax tickets inventing unrelated receipts.
        # This is an input-origin constraint, not an operation selection rule.
        if self.pattern.op=='synth/return-for' and wanted.op in ('type/receipt','type/proof-request'):
            self.cache[k]=tuple(result);return self.cache[k]
        if wanted.op in ('type/operation','type/operation-of'):
            for op,_,_ in self.core_options(wanted):add(a.call('syn/captured',op))
        if depth>0 and len(result)<MAX_CHOICES:
            if wanted.op=='type/variant':
                for ty in wanted.args[0].args:
                    for e in self.options(ty,depth-1):add(e)
            if wanted.op in ('type/tuple','type/tagged'):
                ts=wanted.args[-1].args
                for rs in self.vectors(tuple(self.options(ty,depth-1) for ty in ts)):
                    add(a.call('syn/tuple',a.seq(*rs)) if wanted.op=='type/tuple' else a.call('syn/tagged',wanted.args[0],a.seq(*rs)))
            if wanted.op=='type/name-receipt':
                for e in self.options(typ(a,'receipt'),depth-1):add(a.call('syn/name',e))
            if wanted.op in ('type/receipt','type/result-of'):
                # Exact dependent type's task identity is never introduced as
                # a terminal. Only actual input/derived request expressions.
                for e,ty in self.leaves:
                    if ty.op in ('type/proof-request','type/service-request','type/task-request'):add(a.call('syn/request',e))
                for e in self.options(typ(a,'proof-request'),depth-1):add(a.call('syn/request',e))
            # Service signatures expose generated grammar, not host names.
            # For every compatible result, recursively fill its entire input
            # vector. A returned proof request is executed only as a child.
            core=tuple((a.call('syn/op-definition',a.call('syn/captured',op)),sig,payload) for op,sig,payload in self.core_options(wanted) if wanted.op not in ('type/operation','type/operation-of'))
            for callee,sig,payload in (*((e,s,False) for e,s in self.callables),*core):
                ins,out=sig.args;rt=a.call('type/service-result',sig)
                wants_receipt=compatible(a,rt,wanted)
                wants_value=compatible(a,out,wanted)
                if not (wants_receipt or wants_value or payload):continue
                for rs in self.vectors(tuple(self.options(ty,depth-1) for ty in ins.args)):
                    call=a.call('syn/call',callee,sig,a.seq(*rs))
                    if wants_receipt:add(call)
                    if wants_value:add(a.call('syn/value',call,rt))
                    if payload:add(a.call('syn/observed-value',a.call('syn/value',call,rt)))
                    if len(result)>=MAX_CHOICES:break
                if len(result)>=MAX_CHOICES:break
        self.cache[k]=tuple(result);return self.cache[k]

    def fill_pattern(self,p,depth,env):
        a=self.a;self.tick()
        if p.op=='synth/source':
            yield a.call('syn/arg',p.args[0]),env;return
        if p.op=='synth/observes':
            # Exact source/observation guards expose legitimate goal links.
            # Prefer wiring these before generic alternatives; the guard is
            # still replayed on the actual output, never trusted as evidence.
            code=p.args[0].atom;xs=p.args[1].args
            if depth>0:
                op=A.core(a,code);sig=op.args[2]
                pools=[]
                for x in xs:
                    pool=[]
                    for e,_ in self.fill_pattern(x,depth-1,env):
                        pool.append(e)
                        if len(pool)>=MAX_CHOICES:break
                    pools.append(tuple(pool))
                for rs in self.vectors(pools):
                    call=a.call('syn/call',a.call('syn/op-definition',a.call('syn/captured',op)),sig,a.seq(*rs))
                    yield a.call('syn/value',call,a.call('type/service-result',sig)),env
            for e in self.options(A.observation_type(a,code),depth):yield e,env
            return
        if p.op=='synth/return-for':
            for e in self.options(typ(a,'return-request'),depth):yield e,env
            return
        if p.op=='synth/name-of':
            yield a.call('syn/name',env[p.args[0]]),env;return
        if p.op in ('synth/type','synth/hole'):
            i=p.args[0] if p.op=='synth/hole' else None
            if i in env:yield env[i],env;return
            for e in self.options(p.args[-1],depth):
                b=dict(env)
                if i is not None:b[i]=e
                yield e,b
            return
        xs=p.args[-1].args
        def go(k,rs,b):
            self.tick()
            if k==len(xs):
                yield a.call('syn/tuple',a.seq(*rs)) if p.op=='synth/tuple' else a.call('syn/tagged',p.args[0],a.seq(*rs)),b
                return
            for e,new in self.fill_pattern(xs[k],depth,b):yield from go(k+1,(*rs,e),new)
        yield from go(0,(),env)

    def compile(self,e):
        a=self.a;steps=[];regs={}
        def run(q):
            # V129 exact CSE over the complete request expression including
            # every argument register. No semantic quotient or alias drop.
            if q not in regs:
                if len(steps)>=DB.MAX_STEPS:raise Invalid('synthesized request vector bound')
                regs[q]=len(steps);steps.append(q)
            return a.call('build/ref',a.atom(regs[q]))
        def go(x,depth=0):
            self.tick()
            if depth>=DB.MAX_DEPTH:raise Invalid('synthesized expression bound')
            if x.op=='syn/arg':return a.call('build/input',x.args[0])
            if x.op=='syn/captured':return a.call('build/literal',x.args[0])
            if x.op=='syn/op-definition':return a.call('build/project',go(x.args[0],depth+1),a.atom(3))
            if x.op=='syn/observed-value':return a.call('build/observed-value',go(x.args[0],depth+1))
            if x.op=='syn/project':return a.call('build/project',go(x.args[0],depth+1),x.args[1])
            if x.op in ('syn/tuple','syn/tagged'):
                xs=a.seq(*(go(y,depth+1) for y in x.args[-1].args))
                return a.call('build/tuple',xs) if x.op=='syn/tuple' else a.call('build/record',x.args[0],xs)
            if x.op=='syn/request':return run(go(x.args[0],depth+1))
            if x.op=='syn/name':
                # Same core name service is used by the actual return demand
                # and by the explicit operation catalogue.
                op=A.core(a,'checked-name');sig,d=A.descriptor(a,op)
                r=run(a.call('build/operation-call',a.call('build/input',a.atom(0)),a.call('build/literal',op),a.call('build/tuple',a.seq(go(x.args[0],depth+1)))))
                return a.call('build/typed-value',r,a.call('build/literal',a.call('type/service-result',sig)))
            if x.op=='syn/call':
                d,sig,args=x.args
                vector=a.call('build/tuple',a.seq(*(go(y,depth+1) for y in args.args)))
                if d.op=='syn/op-definition':
                    return run(a.call('build/operation-call',a.call('build/input',a.atom(0)),go(d.args[0],depth+1),vector))
                return run(a.call('build/typed-invoke',a.call('build/input',a.atom(0)),go(d,depth+1),vector,a.call('build/literal',sig)))
            if x.op=='syn/value':return a.call('build/typed-value',go(x.args[0],depth+1),a.call('build/literal',x.args[1]))
            raise Invalid('unknown synthesized expression')
        out=go(e);d=DB.service_definition(a,(typ(a,'proof-request'),*self.types),steps,out,self.out)
        DB.template_shape(a,d);return d

    def plans(self,limit=None,observe=None):
        a=self.a;rows=[];seen=set()
        cap=MAX_DEBT_PLANS if self.pattern.op=='synth/return-for' else MAX_PLANS
        if limit is not None:
            if type(limit) is not int or not 1<=limit<=cap:raise Invalid('construction frontier limit')
            cap=limit
        # Successively deepen the grammar. Keep actual distinct programs,
        # rather than deleting routes merely because their values might agree.
        try:
            for depth in range(MAX_DEPTH+1):
                for e,_ in self.fill_pattern(self.pattern,depth,{}):
                    try:d=self.compile(e)
                    except Invalid:
                        if self.tickets>MAX_TICKETS:raise
                        continue
                    if d in seen:continue
                    seen.add(d);rows.append(d)
                    if observe is not None:observe(len(rows))
                    if len(rows)>=cap:return a.seq(*rows)
        except Invalid:
            if self.tickets<=MAX_TICKETS:raise
        return a.seq(*rows)


def plan(a,t,memo,cut,limit=None,observe=None):
    # Check ownership of explicit receipt inputs at real dispatch.
    parts(a,t,memo)
    origins=collect(a,memo,cut)
    return origins,Planner(a,t,origins).plans(limit,observe)


def invocation(a,t,d):
    anchor,_,values,_,_=parts(a,t)
    return DB.service_task(a,anchor,d,(anchor,*values))


def state(a,t,memo,priced=False):
    cut=len(memo)
    if priced:
        from . import construction_economics as EC
        origins,defs,price=EC.measure(a,t,memo,cut)
        return a.call('worklet/synthesis-priced',a.atom(cut),origins,defs,a.atom(0),a.seq(),price)
    origins,defs=plan(a,t,memo,cut)
    return a.call('worklet/synthesis',a.atom(cut),origins,defs,a.atom(0),a.seq())


def cap(t):
    return MAX_DEBT_PLANS if t.args[3].op=='synth/return-for' else MAX_PLANS


def frontier_state(a,t,memo,policy):
    from . import construction_policy as SP
    limit=SP.selected(a,t,policy,memo)
    if limit==cap(t):return state(a,t,memo)
    trial=policy.args[0];cut=trial.args[2].atom if trial.args[1] is t else len(memo)
    if trial.args[1] is t:
        row=policy.args[2].args[1].args[1]
        origins,defs=row.args[-1].args
    else:origins,defs=plan(a,t,memo,cut,limit)
    from .strategy_composition import Memo
    representation=memo.representation(policy) if isinstance(memo,Memo) else policy
    return a.call('worklet/synthesis-frontier',a.atom(cut),origins,defs,a.atom(0),a.seq(),representation,a.atom(limit))


def state_parts(a,t,s,memo):
    if s.op=='worklet/synthesis-frontier':
        cutoff,origins,defs,i,failures,_,_=O.need(s,s.op,7)
    elif s.op=='worklet/synthesis-priced':
        cutoff,origins,defs,i,failures,price=O.need(s,s.op,6)
        from . import construction_economics as EC
        EC.price_parts(a,t,cutoff,origins,defs,price)
    else:cutoff,origins,defs,i,failures=O.need(s,'worklet/synthesis',5)
    if type(cutoff.atom) is not int or defs.kind!='tuple' or origins.kind!='tuple' or failures.kind!='tuple' or type(i.atom) is not int or not 0<=i.atom<=len(defs.args) or len(failures.args)!=i.atom:
        raise Invalid('construction continuation shape')
    return cutoff,origins,defs,i,failures


def failures_check(a,t,defs,failures,memo):
    for d,row in zip(defs.args,failures.args):
        q,status,r=O.need(row,'synth/attempt',3)
        if q is not invocation(a,t,d) or status.kind!='symbol' or status.atom not in ('guard','unresolved','cycle','cutoff'):
            raise Invalid('construction failed-attempt binding')
        if status.atom=='guard':
            _,v,_=DB.checked(r,memo)
            if r.args[0] is not q:raise Invalid('wrong guard result')
            try:matches(a,t,O.need(v,'result/checked-service',1)[0],memo)
            except Invalid:pass
            else:raise Invalid('construction guard actually holds')
        elif r is not a.atom(None):raise Invalid('bounded failure is not a receipt')


def advance(a,t,s,row,memo):
    cut,origins,defs,i,failures=state_parts(a,t,s,memo)
    return a.call(s.op,cut,origins,defs,a.atom(i.atom+1),a.seq(*failures.args,row),*s.args[5:])


def expand_frontier(a,t,s,memo):
    cut,origins,defs,i,failures=state_parts(a,t,s,memo)
    if s.op!='worklet/synthesis-frontier' or s.args[6].atom==cap(t) or i.atom!=len(defs.args):
        return None
    limit=cap(t)
    if s.args[5].op=='strategy/guarded-composition':
        from .strategy_composition import next_prefix
        limit=next_prefix(a,s.args[5],s.args[6].atom,limit,memo)
    oo,dd=plan(a,t,memo,cut.atom,limit)
    if oo is not origins or dd.args[:len(defs.args)]!=defs.args:raise Invalid('construction frontier differs')
    return a.call(s.op,cut,origins,dd,i,failures,s.args[5],a.atom(limit))


def restore_state(a,t,s,memo):
    cut,origins,defs,i,failures=state_parts(a,t,s,memo)
    limit=None
    if s.op=='worklet/synthesis-frontier':
        from . import construction_policy as SP
        representation,bound=s.args[5:]
        from .strategy_composition import resolve,Memo
        policy=resolve(a,representation,memo)
        if isinstance(memo,Memo) and memo.representation(policy) is not representation:raise Invalid('noncanonical strategy representation')
        allowed=SP.selected(a,t,policy,memo)
        compact=representation.op=='strategy/guarded-composition'
        if type(bound.atom) is not int or allowed==cap(t) or not allowed<=bound.atom<=cap(t) or (not compact and bound.atom not in (allowed,cap(t))):raise Invalid('construction frontier policy')
        limit=bound.atom
        if limit>allowed and i.atom<min(limit-1 if compact else allowed,len(defs.args)):raise Invalid('premature construction rollback')
        trial=policy.args[0]
        if trial.args[1] is t:
            if cut is not trial.args[2]:raise Invalid('construction trial prefix')
        elif representation.op=='strategy/guarded-composition':
            if not 0<=representation.args[0].args[0].atom<cut.atom<=len(memo):raise Invalid('strategy not in frozen prefix')
        elif policy not in SP.prefix(a,memo,cut.atom):raise Invalid('construction policy not in fresh prefix')
    if s.op=='worklet/synthesis-priced':
        from . import construction_economics as EC
        oo,dd,price=EC.measure(a,t,memo,cut.atom)
        if s.args[5] is not price:raise Invalid('construction planning price replay')
    else:oo,dd=plan(a,t,memo,cut.atom,limit)
    if oo is not origins or dd is not defs:raise Invalid('construction candidate provenance')
    failures_check(a,t,defs,failures,memo)
    return defs.args[i.atom] if i.atom<len(defs.args) else None


def exclusion(a,t,s,memo):
    """Certify rejection of the explicit bounded tested binding family only.

    A missing candidate, cycle, cutoff or unresolved dependency is never
    exclusion evidence. Each member must have an owned checked service
    result that fails the exact goal guard, independently replayed here.
    """
    cut,origins,defs,i,failures=state_parts(a,t,s,memo)
    if not defs.args or i.atom!=len(defs.args):return None
    if s.op=='worklet/synthesis-frontier' and s.args[6].atom!=cap(t):return None
    if any(row.args[1].atom!='guard' for row in failures.args):return None
    if restore_state(a,t,s,memo) is not None:raise Invalid('construction exclusion open frontier')
    return a.call('evidence/construction-frontier-excluded',t,s,a.seq(*(row.args[2] for row in failures.args)))


def certificate(a,t,s,record,memo):
    cut,origins,defs,i,failures=state_parts(a,t,s,memo)
    if i.atom>=len(defs.args):raise Invalid('no construction candidate')
    # Check exact candidate provenance again, never grant trust to the planner.
    if restore_state(a,t,s,memo) is not defs.args[i.atom]:raise Invalid('construction plan replay')
    q,v,p=DB.checked(record,memo);d=defs.args[i.atom]
    if q is not invocation(a,t,d) or DB.binding(a,a,q,p,memo) is not v:raise Invalid('foreign constructed service receipt')
    raw,=O.need(v,'result/checked-service',1);matches(a,t,raw,memo)
    return a.call('evidence/synthesis',t,s,record)


def result(a,p):
    # Only a freshly computed certificate may use this projection during
    # one atomic task-runtime settlement. External evidence uses binding.
    _,_,record=O.need(p,'evidence/synthesis',3)
    return a.call('result/synthesis',record.args[0].args[1],record)


def binding(a,t,p,memo):
    q,s,record=O.need(p,'evidence/synthesis',3)
    if q is not t or certificate(a,t,s,record,memo) is not p:raise Invalid('construction result replay')
    return result(a,p)


def return_demand(a,t):
    anchor,lift=O.need(t,'task/return',2)
    # A desired relation between the lift result and its exact name, not a
    # program or a supplied proof. The ordinary return continues separately.
    ty=a.call('type/result-of',lift,typ(a,'object'))
    pat=a.call('synth/tuple',a.seq(a.call('synth/hole',a.atom(0),ty),a.call('synth/name-of',a.atom(0))))
    return request(a,anchor,(typ(a,'proof-request'),),(lift,),pat)
