"""V26/V77 structural verbs, reified as ordinary checked B services.

A B object is data, including a term, proof, task, type or engine strategy.
These are *one-node* structural steps, not interpretation of any object's
mathematical meaning. A structural observation is not proof authority.
The core catalogue is declared, not learned mathematics. Acquired names
have the same executable service representation but checked origins.
"""
from . import base_objects as O, dependent_build as DB, scoped_proof as C
from .program_kernel import Invalid

# Explicit foundational interface; no carrier enumeration or recursive
# evaluator. Observation output contains the exact operands and result.
# Syntax positions are B.children (including an application's head symbol).
SPECS={
    'inspect':('separate',('object',),'object','owned B node','exact node representation'),
    'combine':('combine',('object','object'),'object','owned B operands','exact ordered pair'),
    'collect':('collect',('b-vector','object'),'b-vector','explicit B tuple','append one object'),
    'compare':('compare',('object','object'),'atom','owned B operands','canonical B identity only'),
    'separate':('separate',('object','b-index'),'object','existing child position','exact child reference'),
    'restrict':('restrict',('object','b-vector'),'b-vector','explicit distinct child positions','retain source and selected positions'),
    'transform':('transform',('object','b-index','object'),'object','legal one-child replacement','retain source, site and target'),
    'reverse':('reverse',('observation:transform|restrict|separate',),'object','replayed structural edit or restriction','recover exact retained source, not an inverse theorem'),
    'abstract':('abstract',('receipt','type'),'service','checked concrete build and output type','rehearse actual register vector'),
    'group':('group',('object','object','object','object'),'object','same explicit B key','pair of items with exact key'),
    'cancel':('cancel',('object','object'),'object','exact member of B pair','retain pair and removed operand'),
    'count':('count',('object',),'b-index','owned B node','immediate storage arity only'),
    'reify':('reify',('object',),'object','owned B node','retain exact object as data'),
    'name':('name',('object',),'object','owned B node','canonical structural handle, no checked claim'),
    'compose':('compose',('service','service'),'service','second service unary and contract compatible','two ordinary checked calls'),
    'repeat':('repeat',('service',),'service','unary exact endomorphic contract','two ordinary checked calls, not a fold'),
    'checked-name':('name',('receipt',),'name-receipt','exact owned checked receipt','existing checked name request'),
    'return-descriptor':('compose',('proof-request','receipt'),'return-request','exact checked lift in original scope','construct legal return request, not proof'),
    'request':('compose',('proof-request',),'receipt','legal proof request, same scope','ordinary proof dependency'),
}
DIRECT=('checked-name','request')
MAX_POSITIONS=8


def typ(a,k):
    if k.startswith('observation:'):
        codes=k.split(':',1)[1].split('|')
        ts=tuple(a.call('type/observation',a.symbol(code)) for code in codes)
        return ts[0] if len(ts)==1 else a.call('type/variant',a.seq(*ts))
    return a.call('type/'+k)


def owned(a,x):
    if not isinstance(x,O.B) or a.rows.get(x.ref.slot) is not x:raise Invalid('foreign B operation operand')


def signature(a,d):
    ts,_,_,out=DB.template_shape(a,d)
    return a.call('type/callable',ts,out)


def observation_type(a,code):
    if code not in SPECS or code in DIRECT:raise Invalid('unknown structural observation')
    return typ(a,'observation:'+code)


def payload_type(a,code):
    observation_type(a,code)
    return typ(a,SPECS[code][2])


def core(a,code):
    if code not in SPECS:raise Invalid('unknown core operation')
    family,inputs,out,guard,obligation=SPECS[code]
    ts=tuple(typ(a,k) for k in inputs)
    es=tuple(a.call('build/input',a.atom(i)) for i in range(len(ts)))
    if code in DIRECT:
        steps=(a.call('build/name',es[0]) if code=='checked-name' else es[0],)
        d=DB.service_definition(a,ts,steps,a.call('build/ref',a.atom(0)),typ(a,out))
    else:
        d=DB.service_definition(a,ts,(),a.call('build/b-observe',a.symbol(code),a.seq(*es)),observation_type(a,code))
    # The descriptor's name is the entire canonical definition, not a host
    # pointer. Human-readable guards are descriptions; execution is checked.
    return a.call('object/operation',a.symbol(family),a.symbol(code),a.call('type/callable',a.seq(*ts),d.args[3]),d,
                  a.call('operation/core',a.symbol(code)),a.atom(guard),a.atom(obligation))


def catalogue(a):
    return a.seq(*(core(a,k) for k in SPECS))


def from_origin(a,origin,memo=None):
    """Same descriptor for a checked prior synthesis, observed service, or trace name."""
    if origin.op in ('synth/previous-name','operation/observed'):
        r,d=O.need(origin,origin.op,2)
        t,v,_=O.need(r,'task/result',3)
        if memo is not None:DB.checked(r,memo)
        if origin.op=='synth/previous-name':
            O.need(t,'task/synthesize',4)
            if O.need(v,'result/synthesis',2)[0] is not d:raise Invalid('operation synthesis name binding')
        else:
            if O.need(t,'task/service',3)[1] is not d:raise Invalid('observed operation name binding')
    elif origin.op=='synth/checked-task-name':
        t,d=O.need(origin,origin.op,2);O.need(t,'task/synthesize',4)
        if memo is not None:
            a.pay('strategy_source_lookup');r=memo.get(t)
            if r is None:raise Invalid('unowned acquired operation source')
            q,v,_=DB.checked(r,memo)
            if q is not t or O.need(v,'result/synthesis',2)[0] is not d:raise Invalid('factored operation name binding')
    elif origin.op=='synth/checked-trace-name':
        sources,d=O.need(origin,origin.op,2)
        if sources.kind!='tuple' or len(sources.args)!=2 or sources.args[0] is sources.args[1]:raise Invalid('factored trace sources')
        for q in sources.args:O.need(q,'task/service',3)
        if memo is not None:
            from . import service_learning as SL
            a.pay('strategy_source_lookup',2);rows=tuple(memo.get(q) for q in sources.args)
            if any(r is None for r in rows):raise Invalid('unowned factored trace sources')
            for q,r in zip(sources.args,rows):
                if DB.checked(r,memo)[0] is not q:raise Invalid('factored trace binding')
            try:
                if SL.derive(a,a,*rows,memo).args[1] is not d:raise Invalid('factored trace definition differs')
            except SL.ERRORS as exc:raise Invalid('factored trace refused') from exc
    elif origin.op=='synth/trace-name':
        trace,d=O.need(origin,origin.op,2)
        old,body,sig,rows=O.need(trace,'definition/trace-service-origin',4)
        if d is not body or rows.kind!='tuple' or len(rows.args)!=2:raise Invalid('trace operation origin')
        if memo is not None:
            from . import service_learning as SL
            try:
                if SL.derive(a,a,*rows.args,memo) is not trace:raise Invalid('trace operation differs')
            except SL.ERRORS as exc:raise Invalid('operation trace origin refused') from exc
    else:raise Invalid('foreign operation origin')
    return a.call('object/operation',a.symbol('acquired' if origin.op!='operation/observed' else 'observed'),
                  a.symbol('service'),signature(a,d),d,origin,a.atom('typed service input and scope'),
                  a.atom('checked service registers and result'))


def from_receipt(a,r,memo):
    t,v,_=DB.checked(r,memo)
    if t.op=='task/synthesize':origin=a.call('synth/previous-name',r,O.need(v,'result/synthesis',2)[0])
    elif t.op=='task/service':origin=a.call('operation/observed',r,t.args[1])
    else:raise Invalid('receipt does not carry an executable service name')
    return from_origin(a,origin,memo)


def descriptor(a,x,memo=None):
    family,name,sig,d,origin,guard,obligation=O.need(x,'object/operation',7)
    if origin.op=='operation/core':
        k,=O.need(origin,'operation/core',1)
        if k.kind!='symbol' or x is not core(a,k.atom):raise Invalid('noncanonical core descriptor')
    elif x is not from_origin(a,origin,memo):raise Invalid('noncanonical acquired operation descriptor')
    return sig,d


def position(x,n):
    if x.kind!='atom' or type(x.atom) is not int or not 0<=x.atom<n:raise Invalid('B child position absent')
    return x.atom


def compose(a,d0,d1):
    # Data-defined wiring, not a host function composition/evaluator.
    t0,_,_,o0=DB.template_shape(a,d0);t1,_,_,o1=DB.template_shape(a,d1)
    if len(t1.args)!=1 or t1.args[0] not in (o0,typ(a,'object')) or len(t0.args)>=DB.MAX_STEPS:
        raise Invalid('structural composition contract mismatch')
    sig0=signature(a,d0);sig1=signature(a,d1)
    def lit(x):return a.call('build/literal',x)
    def inp(i):return a.call('build/input',a.atom(i))
    def ref(i):return a.call('build/ref',a.atom(i))
    def val(i,s):return a.call('build/typed-value',ref(i),lit(a.call('type/service-result',s)))
    def call(d,s,args):return a.call('build/typed-invoke',inp(0),lit(d),a.call('build/tuple',a.seq(*args)),lit(s))
    d=DB.service_definition(a,(typ(a,'proof-request'),*t0.args),
        (call(d0,sig0,tuple(inp(i+1) for i in range(len(t0.args)))),call(d1,sig1,(val(0,sig0),))),val(1,sig1),o1)
    DB.template_shape(a,d)
    return d


def observe(a,code,operands,memo=None):
    if code not in SPECS or code in DIRECT or len(operands)!=len(SPECS[code][1]):
        raise Invalid('unadmitted structural operation/arity')
    a.pay('B_operation',1+len(operands))
    for k,x in zip(SPECS[code][1],operands):
        owned(a,x);DB.typecheck(a,a,typ(a,k),x,memo)
    x=operands[0]
    if code=='inspect':
        # All eight B kinds; head is included in children, not interpreted.
        a.pay('B_operation_child_view',len(x.children))
        v=a.call('object/b-node',a.symbol(x.kind),a.atom(x.atom),a.seq(*x.children))
    elif code=='combine':v=a.make('pair',operands)
    elif code=='collect':
        a.pay('B_operation_copy_children',len(x.children))
        v=a.seq(*x.children,operands[1])
    elif code=='compare':v=a.atom(x is operands[1])
    elif code=='separate':v=x.children[position(operands[1],len(x.children))]
    elif code=='restrict':
        ps=operands[1].args
        if len(ps)>MAX_POSITIONS or len(set(ps))!=len(ps):raise Invalid('B restriction position vector')
        a.pay('B_operation_restrict_positions',len(ps))
        v=a.seq(*(x.children[position(i,len(x.children))] for i in ps))
    elif code=='transform':
        i=position(operands[1],len(x.children));cs=list(x.children)
        a.pay('B_operation_copy_children',len(cs));cs[i]=operands[2]
        # Arena enforces shape, ownership and canonicalization. A newly
        # constructed reserved-tag object remains data, never a receipt.
        v=a.make(x.kind,tuple(cs),x.atom)
    elif code=='reverse':
        _,args,_=O.need(x,'object/b-observation',3)
        v=args.args[0] # typecheck above exactly replayed its edit
    elif code=='group':
        k0,v0,k1,v1=operands
        if k0 is not k1:raise Invalid('distinct explicit group keys')
        v=a.call('object/b-group',k0,a.seq(v0,v1))
    elif code=='cancel':
        if x.kind!='pair':raise Invalid('structural cancellation requires B pair')
        l,r=x.children;known=operands[1]
        if known is l:v=r
        elif known is r:v=l
        else:raise Invalid('no exact cancellable operand')
    elif code=='count':v=a.atom(len(x.children))
    elif code=='reify':v=a.call('object/b-reified',x)
    elif code=='name':v=a.call('object/b-name',x)
    elif code=='abstract':
        t,_,_=O.need(x,'task/result',3)
        q=DB.abstract_plan(a,t,operands[1]) if memo is None else DB.abstract_checked_plan(a,a,t,x,memo,operands[1])
        v=q.args[1]
    elif code=='compose':v=compose(a,*operands)
    elif code=='return-descriptor':
        r=operands[1];lift,raw,_=O.need(r,'task/result',3)
        O.need(lift,'task/prove',2)
        if raw is not C.result_value(a,lift):raise Invalid('not a checked lift value')
        v=C.return_task(a,x,lift)
        # Check scope and freshness using the ordinary return constructor.
        C.return_request(a,v,r)
    elif code=='repeat':
        ts,_,_,ot=DB.template_shape(a,x)
        if ts.args!=(ot,):raise Invalid('repeat requires unary exact endomorphism')
        v=compose(a,x,x)
    else:raise Invalid('unadmitted B observation')
    return a.call('object/b-observation',a.symbol(code),a.seq(*operands),v)


def checked_observation(a,x,code=None,memo=None):
    owned(a,x);k,args,y=O.need(x,'object/b-observation',3)
    if k.kind!='symbol' or code is not None and k.atom!=code or args.kind!='tuple':raise Invalid('B observation contract')
    if observe(a,k.atom,args.args,memo) is not x:raise Invalid('B observation result differs')
    return y


def operation_request(a,anchor,op,args,memo):
    sig,d=descriptor(a,op,memo)
    if args.kind!='tuple':raise Invalid('operation input vector')
    q=DB.service_task(a,anchor,d,args.args)
    DB.typecheck(a,a,a.call('type/service-request',sig),q,memo)
    return q
