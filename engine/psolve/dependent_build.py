"""V192 solve/subtask/name and V204 dependent dispatch, over strict B records.

Structural record projection, naming, tuple construction, typed data-only
services and the existing checked-return scope constructor are admitted. A construction result is never
a mathematical proof. Every request is checked by the common TaskRuntime.
"""
from . import base_objects as O, scoped_proof as C
from .program_kernel import Invalid

MAX_STEPS=8
MAX_DEPTH=8
# V192 reified task names; V128 explicit input/output contract. A service
# name is the canonical B object containing its entire body, not a host
# method name, an oracle pointer, or evidence that any call will succeed.
TYPES=('type/object','type/task-request','type/proof-request','type/return-request','type/receipt','type/name-receipt',
       'type/atom','type/symbol','type/tuple','type/tagged','type/service',
       'type/b-index','type/b-vector','type/observation','type/operation','type/operation-of',
       'type/type','type/callable','type/relation','type/service-request','type/service-result','type/result-of','type/variant','type/numeric-syntax')


def type_shape(a,t,depth=0):
    a.pay('B_service_type_shape')
    if depth>=MAX_DEPTH or t.op not in TYPES:raise Invalid('structural type descriptor')
    if t.op=='type/observation':
        from . import operation_algebra as A
        k,=O.need(t,t.op,1)
        if k.kind!='symbol' or k.atom not in A.SPECS or k.atom in A.DIRECT:raise Invalid('structural observation type')
    elif t.op=='type/tuple':
        xs,=O.need(t,t.op,1)
        if xs.kind!='tuple' or len(xs.args)>MAX_STEPS:raise Invalid('structural tuple type')
        for x in xs.args:type_shape(a,x,depth+1)
    elif t.op=='type/tagged':
        tag,xs=O.need(t,t.op,2)
        if tag.kind!='symbol' or not tag.atom.startswith('object/') or xs.kind!='tuple' or len(xs.args)>MAX_STEPS:raise Invalid('structural object type')
        for x in xs.args:type_shape(a,x,depth+1)
    elif t.op in ('type/callable','type/relation'):
        xs,out=O.need(t,t.op,2)
        if xs.kind!='tuple' or len(xs.args)>MAX_STEPS:raise Invalid('callable input vector')
        for x in (*xs.args,out):type_shape(a,x,depth+1)
        # Relation names construct scoped proof requests, never truth values.
        if t.op=='type/relation' and out is not a.call('type/proof-request'):
            raise Invalid('relation must return a proof request')
    elif t.op in ('type/service-request','type/service-result','type/operation-of'):
        signature,=O.need(t,t.op,1)
        if signature.op not in ('type/callable','type/relation'):raise Invalid('service signature type')
        type_shape(a,signature,depth+1)
    elif t.op=='type/result-of':
        q,value=O.need(t,t.op,2)
        # A dependent envelope identifies an existing runtime request.
        # This descriptor alone never opens or certifies that request.
        if q.op not in ('task/prove','task/return','task/subtask','task/name','task/build','task/service','task/synthesize','task/recursive-call','task/support','task/information','task/representation','task/policy','task/portfolio','task/construction-policy','task/complete','task/completion-information','task/completion-representation','task/completion-population'):
            raise Invalid('dependent result request kind')
        type_shape(a,value,depth+1)
    elif t.op=='type/variant':
        xs,=O.need(t,t.op,1)
        if xs.kind!='tuple' or not 2<=len(xs.args)<=MAX_STEPS or len(set(xs.args))!=len(xs.args):
            raise Invalid('variant alternatives')
        for x in xs.args:type_shape(a,x,depth+1)
    else:O.need(t,t.op,0)


def public_request_shape(q):
    for _ in range(MAX_DEPTH):
        if q.op=='task/subtask':q,=O.need(q,q.op,1)
        elif q.op=='task/name':q,_=O.need(O.need(q,q.op,1)[0],'claim',2)
        elif q.op in ('task/prove','task/return','task/service','task/build','task/synthesize','task/support','task/complete','task/completion-information','task/completion-representation','task/completion-population'):
            O.need(q,q.op,2 if q.op in ('task/prove','task/return','task/completion-information','task/completion-representation','task/completion-population') else 4 if q.op=='task/synthesize' else 3)
            return q
        else:raise Invalid('unadmitted public task request type')
    raise Invalid('public task wrapper depth')

def callable_check(a,t,d):
    types,_,_,ot=template_shape(a,d)
    if t.args!=(types,ot):raise Invalid('callable signature mismatch')


def typecheck(a,m,t,v,memo,depth=0):
    if depth>=MAX_DEPTH:raise Invalid('structural value type depth')
    if m is not None:m.pay('B_service_typecheck')
    if t.op=='type/object':return
    if t.op=='type/task-request':
        public_request_shape(v);return
    if t.op=='type/numeric-syntax':
        if not C.numeric_syntax(a,m if m is not None else a,v):raise Invalid('not closed numeric syntax')
        return
    if t.op=='type/b-index' and v.kind=='atom' and type(v.atom) is int and v.atom>=0:return
    if t.op=='type/b-vector' and v.kind=='tuple':return
    if t.op in ('type/observation','type/operation','type/operation-of'):
        from . import operation_algebra as A
        if t.op=='type/observation':A.checked_observation(a,v,t.args[0].atom,memo)
        else:
            sig,_=A.descriptor(a,v,memo)
            if t.op=='type/operation-of' and sig is not t.args[0]:raise Invalid('operation descriptor signature mismatch')
        return
    if t.op=='type/atom' and v.kind=='atom':return
    if t.op=='type/symbol' and v.kind=='symbol':return
    if t.op=='type/service':template_shape(a,v);return
    if t.op=='type/type':type_shape(a,v,depth+1);return
    if t.op in ('type/callable','type/relation'):
        callable_check(a,t,v);return
    if t.op in ('type/service-request','type/service-result'):
        signature,=t.args
        q=v
        if t.op=='type/service-result':
            q,data,_=O.need(v,'task/result',3)
            if memo is not None:checked(v,memo)
        anchor,d,args=O.need(q,'task/service',3)
        O.need(anchor,'task/prove',2);C.validate_task(a,anchor)
        callable_check(a,signature,d)
        ts,ot=signature.args
        if args.kind!='tuple' or len(args.args)!=len(ts.args):raise Invalid('typed request arguments')
        for ty,x in zip(ts.args,args.args):typecheck(a,m,ty,x,memo,depth+1)
        if t.op=='type/service-result':
            raw,=O.need(data,'result/checked-service',1)
            typecheck(a,m,ot,raw,memo,depth+1)
        return
    if t.op=='type/result-of':
        q,value=O.need(t,t.op,2)
        actual,raw,_=O.need(v,'task/result',3)
        if actual is not q:raise Invalid('dependent result request mismatch')
        if memo is not None:checked(v,memo)
        typecheck(a,m,value,raw,memo,depth+1);return
    if t.op=='type/variant':
        for ty in t.args[0].args:
            try:typecheck(a,m,ty,v,memo,depth+1);return
            except Invalid:pass
        raise Invalid('no structural variant matches')
    if t.op=='type/proof-request':
        O.need(v,'task/prove',2);C.validate_task(a,v);return
    if t.op=='type/return-request':
        _,lift=O.need(v,'task/return',2);C.validate_task(a,v);C.validate_task(a,lift);return
    if t.op in ('type/receipt','type/name-receipt'):
        q,_,_=O.need(v,'task/result',3)
        if t.op=='type/name-receipt':O.need(q,'task/name',1)
        if memo is not None:checked(v,memo)
        return
    if t.op=='type/tuple' and v.kind=='tuple':
        xs=t.args[0].args
    elif t.op=='type/tagged' and v.op==t.args[0].atom:
        xs=t.args[1].args
    else:raise Invalid('structural value type mismatch')
    if len(xs)!=len(v.args):raise Invalid('structural tuple/object arity')
    for x,y in zip(xs,v.args):typecheck(a,m,x,y,memo,depth+1)


def definition_parts(a,d):
    types,steps,out,ot=O.need(d,'definition/structural-service',4)
    if types.kind!='tuple' or len(types.args)>MAX_STEPS or steps.kind!='tuple' or len(steps.args)>MAX_STEPS:
        raise Invalid('service interface bound')
    for ty in types.args:type_shape(a,ty)
    type_shape(a,ot)
    return types,steps,out,ot

def template_shape(a,d):
    types,steps,out,ot=definition_parts(a,d)
    placeholders=(a.atom(None),)*len(types.args)
    for i,step in enumerate(steps.args):instantiate(a,step,placeholders,i)
    instantiate(a,out,placeholders,len(steps.args))
    return types,steps,out,ot

def service_definition(a,types,steps,out,outtype):
    # No separately mutable procedure registry. Canonical identity binds
    # the complete typed interface and every expression.
    return a.call('definition/structural-service',a.seq(*types),a.seq(*steps),out,outtype)


def service_task(a,anchor,definition,args):
    return a.call('task/service',anchor,definition,a.seq(*args))


def instantiate(a,e,args,n,depth=0):
    # V204 binding/substitution, specialized to explicit positional B
    # inputs and checked registers. Only the existing structural language
    # may be instantiated; no dynamic native call or unbound argument.
    a.pay('B_service_template')
    if depth>=MAX_DEPTH:raise Invalid('service template depth')
    if e.op=='build/input':
        i,=O.need(e,e.op,1)
        if type(i.atom) is not int or not 0<=i.atom<len(args):raise Invalid('unbound service input')
        return a.call('build/literal',args[i.atom])
    if e.op in ('build/literal','build/ref'):
        validate(e,n,depth);return e
    if e.op=='build/project':
        x,i=O.need(e,e.op,2);r=a.call(e.op,instantiate(a,x,args,n,depth+1),i)
    elif e.op in ('build/name','build/subtask','build/observed-value','build/operation-of','build/resume-completion','build/completion-information','build/completion-representation','build/completion-population'):
        x,=O.need(e,e.op,1);r=a.call(e.op,instantiate(a,x,args,n,depth+1))
    elif e.op=='build/operation-catalogue':
        O.need(e,e.op,0);r=e
    elif e.op=='build/b-observe':
        k,xs=O.need(e,e.op,2)
        if xs.kind!='tuple' or len(xs.args)>MAX_STEPS:raise Invalid('B observation operands')
        r=a.call(e.op,k,a.seq(*(instantiate(a,x,args,n,depth+1) for x in xs.args)))
    elif e.op=='build/B-make':
        k,xs=O.need(e,e.op,2)
        if xs.kind!='tuple' or len(xs.args)>MAX_STEPS:raise Invalid('B constructor vector')
        r=a.call(e.op,k,a.seq(*(instantiate(a,x,args,n,depth+1) for x in xs.args)))
    elif e.op=='build/tuple':
        xs,=O.need(e,e.op,1)
        if xs.kind!='tuple' or len(xs.args)>MAX_STEPS:raise Invalid('service tuple bound')
        r=a.call(e.op,a.seq(*(instantiate(a,x,args,n,depth+1) for x in xs.args)))
    elif e.op=='build/return-request':
        t,x,v=O.need(e,e.op,3);r=a.call(e.op,t,instantiate(a,x,args,n,depth+1),instantiate(a,v,args,n,depth+1))
    elif e.op=='build/choose-identical':
        r=a.call(e.op,*(instantiate(a,x,args,n,depth+1) for x in O.need(e,e.op,4)))
    elif e.op=='build/choose-tag':
        x,tag,yes,no=O.need(e,e.op,4)
        r=a.call(e.op,instantiate(a,x,args,n,depth+1),tag,instantiate(a,yes,args,n,depth+1),instantiate(a,no,args,n,depth+1))
    elif e.op in ('build/checked-return','build/invoke','build/proof-request','build/record','build/define-service','build/typed-invoke','build/typed-value','build/learn-service','build/record-from','build/type','build/synthesize','build/operation-call','build/complete'):
        if e.op=='build/record':
            tag,xs=O.need(e,e.op,2)
            if xs.kind!='tuple' or len(xs.args)>MAX_STEPS:raise Invalid('service object bound')
            r=a.call(e.op,tag,a.seq(*(instantiate(a,x,args,n,depth+1) for x in xs.args)))
        else:
            xs=O.need(e,e.op,2 if e.op in ('build/proof-request','build/typed-value','build/learn-service','build/record-from','build/type','build/complete') else 4 if e.op in ('build/define-service','build/typed-invoke','build/synthesize') else 3)
            r=a.call(e.op,*(instantiate(a,x,args,n,depth+1) for x in xs))
    else:raise Invalid('unsupported service template expression')
    validate(r,n,depth);return r


def service_parts(a,t,m=None,memo=None):
    anchor,d,args=O.need(t,'task/service',3)
    O.need(anchor,'task/prove',2);C.validate_task(a,anchor)
    types,steps,out,ot=definition_parts(a,d)
    if args.kind!='tuple' or len(types.args)!=len(args.args):raise Invalid('service input arity')
    for ty,v in zip(types.args,args.args):typecheck(a,m,ty,v,memo)
    if m is not None:m.pay('B_service_bind',1+len(steps.args)+len(args.args))
    return anchor,tuple(instantiate(a,e,args.args,i) for i,e in enumerate(steps.args)),instantiate(a,out,args.args,len(steps.args)),ot


def scope_request(a,anchor,q):
    # The service cannot manufacture trusted premise contexts or launch
    # internal meta hosts. A dynamically named service may call another
    # service. Every leaf is independently owned by the common runtime.
    for _ in range(MAX_DEPTH):
        a.pay('B_service_scope_visit')
        if q.op=='task/subtask':q,=O.need(q,q.op,1)
        elif q.op=='task/name':q,_=O.need(O.need(q,q.op,1)[0],'claim',2)
        elif q.op in ('task/prove','task/return','task/service','task/synthesize','task/support','task/complete'):
            local=O.need(q,'task/service',3)[0] if q.op=='task/service' else O.need(q,'task/synthesize',4)[0] if q.op=='task/synthesize' else O.need(q,q.op,3)[0] if q.op in ('task/support','task/complete') else C.claim_task(a,q)
            C.validate_task(a,local)
            if C.goal_context(a,anchor)[1] is not C.goal_context(a,local)[1]:raise Invalid('service request foreign proof context')
            return
        elif q.op in ('task/completion-information','task/completion-representation','task/completion-population'):
            local,_=O.need(q,q.op,2);C.validate_task(a,local)
            if C.goal_context(a,anchor)[1] is not C.goal_context(a,local)[1]:raise Invalid('service feedback foreign scope')
            return
        else:raise Invalid('service request unadmitted kind')
    raise Invalid('service wrapper depth')

def parts(a,t):
    if t.op=='task/service':
        anchor,steps,out,_=service_parts(a,t);return anchor,steps,out
    anchor,steps,out=O.need(t,'task/build',3)
    O.need(anchor,'task/prove',2);C.validate_task(a,anchor)
    if steps.kind!='tuple' or not 1<=len(steps.args)<=MAX_STEPS:
        raise Invalid('construction step bound')
    for i,expr in enumerate(steps.args):validate(expr,i)
    validate(out,len(steps.args))
    return anchor,steps.args,out

def validate(e,n,depth=0):
    if depth>=MAX_DEPTH:raise Invalid('construction expression depth')
    if e.op=='build/literal':O.need(e,'build/literal',1);return
    if e.op=='build/ref':
        i,=O.need(e,'build/ref',1)
        if type(i.atom) is not int or not 0<=i.atom<n:raise Invalid('construction forward or foreign register')
        return
    if e.op=='build/project':
        x,i=O.need(e,'build/project',2)
        if type(i.atom) is not int or not 0<=i.atom<MAX_STEPS:raise Invalid('construction projection index')
        validate(x,n,depth+1);return
    if e.op=='build/B-make':
        k,xs=O.need(e,e.op,2)
        if k.kind!='symbol' or k.atom not in ('apply','tuple','list','set','record','pair') or xs.kind!='tuple' or len(xs.args)>MAX_STEPS:raise Invalid('B constructor contract')
        if (k.atom=='apply' and not xs.args) or (k.atom=='pair' and len(xs.args)!=2):raise Invalid('B constructor arity')
        for x in xs.args:validate(x,n,depth+1)
        return
    if e.op=='build/tuple':
        xs,=O.need(e,'build/tuple',1)
        if xs.kind!='tuple' or len(xs.args)>MAX_STEPS:raise Invalid('construction tuple bound')
        for x in xs.args:validate(x,n,depth+1)
        return
    if e.op=='build/operation-catalogue':O.need(e,e.op,0);return
    if e.op=='build/b-observe':
        from . import operation_algebra as A
        k,xs=O.need(e,e.op,2)
        if k.kind!='symbol' or k.atom not in A.SPECS or k.atom in A.DIRECT or xs.kind!='tuple' or len(xs.args)!=len(A.SPECS[k.atom][1]):raise Invalid('B observation syntax')
        for x in xs.args:validate(x,n,depth+1)
        return
    if e.op in ('build/name','build/subtask','build/observed-value','build/operation-of','build/resume-completion','build/completion-information','build/completion-representation','build/completion-population'):
        x,=O.need(e,e.op,1);validate(x,n,depth+1);return
    if e.op=='build/return-request':
        t,x,named=O.need(e,e.op,3);O.need(t,'task/return',2)
        validate(x,n,depth+1);validate(named,n,depth+1);return
    if e.op=='build/choose-identical':
        for x in O.need(e,e.op,4):validate(x,n,depth+1)
        return
    if e.op=='build/choose-tag':
        x,tag,yes,no=O.need(e,e.op,4)
        if tag.kind!='symbol' or not tag.atom.startswith('object/'):raise Invalid('structural choice tag')
        for y in (x,yes,no):validate(y,n,depth+1)
        return
    if e.op in ('build/invoke','build/checked-return','build/proof-request','build/define-service','build/typed-invoke','build/typed-value','build/learn-service','build/record-from','build/type','build/synthesize','build/operation-call','build/complete'):
        for x in O.need(e,e.op,2 if e.op in ('build/proof-request','build/typed-value','build/learn-service','build/record-from','build/type','build/complete') else 4 if e.op in ('build/define-service','build/typed-invoke','build/synthesize') else 3):validate(x,n,depth+1)
        return
    if e.op=='build/record':
        tag,xs=O.need(e,e.op,2)
        if tag.kind!='symbol' or not tag.atom.startswith('object/') or xs.kind!='tuple' or len(xs.args)>MAX_STEPS:raise Invalid('structural record constructor')
        for x in xs.args:validate(x,n,depth+1)
        return
    raise Invalid('unsupported structural construction expression')

def checked(r,memo):
    t,v,p=O.need(r,'task/result',3)
    if memo.get(t) is not r:raise Invalid('construction operand not a checked record')
    return t,v,p

def resolve(a,m,e,rows,memo):
    if m is not None:m.pay('B_construct_expression')
    if e.op in ('build/b-observe','build/observed-value','build/operation-of','build/operation-catalogue','build/operation-call'):
        from . import operation_algebra as A
        if e.op=='build/b-observe':
            k,xs=O.need(e,e.op,2);return A.observe(a,k.atom,tuple(resolve(a,m,x,rows,memo) for x in xs.args),memo)
        if e.op=='build/operation-catalogue':return A.catalogue(a)
        if e.op=='build/observed-value':return A.checked_observation(a,resolve(a,m,e.args[0],rows,memo),memo=memo)
        if e.op=='build/operation-of':return A.from_receipt(a,resolve(a,m,e.args[0],rows,memo),memo)
        anchor,op,args=(resolve(a,m,x,rows,memo) for x in e.args)
        return A.operation_request(a,anchor,op,args,memo)
    if e.op=='build/completion-population':
        from . import completion_population as PF
        rs=resolve(a,m,e.args[0],rows,memo)
        if rs.kind!='tuple' or not rs.args:raise Invalid('population input vector')
        q,_,_=checked(rs.args[0],memo)
        return PF.request(a,O.need(q,'task/complete',3)[0],rs.args)
    if e.op in ('build/completion-information','build/completion-representation'):
        from . import completion_feedback as CF
        r=resolve(a,m,e.args[0],rows,memo);checked(r,memo)
        return CF.info_task(a,r) if e.op=='build/completion-information' else CF.rep_task(a,r)
    if e.op in ('build/complete','build/resume-completion'):
        from . import completion_tasks as CT
        if e.op=='build/resume-completion':return CT.resume(a,m,resolve(a,m,e.args[0],rows,memo),memo)
        plan,prefix=(resolve(a,m,x,rows,memo) for x in e.args)
        if prefix.kind!='tuple':raise Invalid('completion prefix vector')
        q=CT.request(a,plan,prefix.args);CT.parts(a,m,q,memo);return q
    if e.op=='build/literal':return e.args[0]
    if e.op=='build/ref':return rows[e.args[0].atom]
    if e.op=='build/project':
        x=resolve(a,m,e.args[0],rows,memo);i=e.args[1].atom
        if x.kind not in ('apply','tuple') or i>=len(x.args):raise Invalid('construction projection absent')
        return x.args[i]
    if e.op=='build/B-make':
        k,xs=e.args;return a.make(k.atom,tuple(resolve(a,m,x,rows,memo) for x in xs.args))
    if e.op=='build/tuple':return a.seq(*(resolve(a,m,x,rows,memo) for x in e.args[0].args))
    if e.op=='build/name':
        t,v,_=checked(resolve(a,m,e.args[0],rows,memo),memo)
        return a.call('task/name',a.call('claim',t,v))
    if e.op=='build/subtask':
        return a.call('task/subtask',resolve(a,m,e.args[0],rows,memo))
    if e.op=='build/record':
        tag,xs=e.args;return a.call(tag.atom,*(resolve(a,m,x,rows,memo) for x in xs.args))
    if e.op=='build/record-from':
        tag,xs=(resolve(a,m,x,rows,memo) for x in e.args)
        if tag.kind!='symbol' or not tag.atom.startswith('object/') or xs.kind!='tuple' or len(xs.args)>MAX_STEPS:
            raise Invalid('dynamic record constructor')
        return a.call(tag.atom,*xs.args)
    if e.op=='build/type':
        tag,xs=(resolve(a,m,x,rows,memo) for x in e.args)
        if tag.kind!='symbol' or tag.atom not in TYPES or xs.kind!='tuple' or len(xs.args)>MAX_STEPS:
            raise Invalid('dynamic type constructor')
        ty=a.call(tag.atom,*xs.args);type_shape(a,ty);return ty
    if e.op=='build/typed-value':
        r,ty=(resolve(a,m,x,rows,memo) for x in e.args)
        type_shape(a,ty)
        if ty.op not in ('type/service-result','type/result-of'):
            raise Invalid('typed value requires a result contract')
        checked(r,memo);typecheck(a,m,ty,r,memo)
        return O.need(r.args[1],'result/checked-service',1)[0] if ty.op=='type/service-result' else r.args[1]
    if e.op=='build/learn-service':
        # Existing CP21 joint trace induction, now reified as an executable
        # name by the B engine itself. No copied constants or native hosts.
        from . import service_learning as SL
        r0,r1=(resolve(a,m,x,rows,memo) for x in e.args)
        try:return SL.derive(a,m,r0,r1,memo)
        except SL.ERRORS as exc:raise Invalid('structural grammar induction refused') from exc
    if e.op=='build/synthesize':
        from . import construction as GC
        anchor,types,values,pattern=(resolve(a,m,x,rows,memo) for x in e.args)
        if types.kind!='tuple' or values.kind!='tuple':raise Invalid('construction demand vectors')
        q=GC.request(a,anchor,types.args,values.args,pattern)
        GC.parts(a,q,memo);return q
    if e.op=='build/typed-invoke':
        anchor,d,args,signature=(resolve(a,m,x,rows,memo) for x in e.args)
        type_shape(a,signature)
        if signature.op not in ('type/callable','type/relation'):raise Invalid('typed invocation signature')
        callable_check(a,signature,d)
        if args.kind!='tuple':raise Invalid('typed invocation argument vector')
        q=service_task(a,anchor,d,args.args)
        typecheck(a,m,a.call('type/service-request',signature),q,memo)
        return q
    if e.op=='build/choose-identical':
        l,r,yes,no=e.args
        return resolve(a,m,yes if resolve(a,m,l,rows,memo) is resolve(a,m,r,rows,memo) else no,rows,memo)
    if e.op=='build/choose-tag':
        x,tag,yes,no=e.args
        v=resolve(a,m,x,rows,memo)
        if not (v.kind=='apply' and v.op.startswith('object/')):raise Invalid('structural choice requires object data')
        return resolve(a,m,yes if v.op==tag.atom else no,rows,memo)
    if e.op=='build/define-service':
        types,steps,out,ot=(resolve(a,m,x,rows,memo) for x in e.args)
        if types.kind!='tuple' or steps.kind!='tuple':raise Invalid('service definition vectors')
        d=service_definition(a,types.args,steps.args,out,ot)
        template_shape(a,d);return d
    if e.op=='build/invoke':
        anchor,d,args=(resolve(a,m,x,rows,memo) for x in e.args)
        if args.kind!='tuple':raise Invalid('service invocation argument vector')
        return service_task(a,anchor,d,args.args)
    if e.op=='build/proof-request':
        g,anchor=(resolve(a,m,x,rows,memo) for x in e.args)
        O.need(anchor,'task/prove',2);q=C.task(a,g,C.goal_context(a,anchor)[1]);C.validate_task(a,q);return q
    if e.op in ('build/return-request','build/checked-return'):
        t,x,named=e.args
        if e.op=='build/checked-return':t=resolve(a,m,t,rows,memo)
        # Both the exact checked lift and its checked name must exist.
        first=resolve(a,m,x,rows,memo);lift,v,_=checked(first,memo)
        nt,nv,np=checked(resolve(a,m,named,rows,memo),memo)
        claim=a.call('claim',lift,v)
        if nt is not a.call('task/name',claim) or nv is not a.call('definition/checked',claim) or np is not a.call('proof/task-dependency',first):
            raise Invalid('construction name not bound to lift')
        return C.return_request(a,t,first)
    raise Invalid('unsupported construction expression')

def request_expr(a,m,e,rows,memo):
    q=resolve(a,m,e,rows,memo)
    leaf=q
    for _ in range(MAX_DEPTH):
        if leaf.op=='task/subtask':leaf,=O.need(leaf,'task/subtask',1)
        elif leaf.op=='task/name':
            claim,=O.need(leaf,'task/name',1);leaf,_=O.need(claim,'claim',2)
        elif leaf.op=='task/service':service_parts(a,leaf,m,memo);return q
        elif leaf.op=='task/synthesize':
            from . import construction as GC
            GC.parts(a,leaf,memo);return q
        elif leaf.op=='task/complete':
            from . import completion_tasks as CT
            CT.parts(a,m,leaf,memo);return q
        elif leaf.op in ('task/prove','task/return','task/build','task/support'):return q
        elif leaf.op=='task/completion-population':
            from . import completion_population as PF
            PF.parts(a,a,leaf,memo);return q
        elif leaf.op in ('task/completion-information','task/completion-representation'):
            from . import completion_feedback as CF
            CF.parts(a,a,leaf,memo);return q
        else:raise Invalid('unsupported construction request type')
    raise Invalid('construction wrapper depth')

def proper_data(a,parent,child):
    if parent is child:return False
    pending=list(parent.children)
    seen=set()
    while pending:
        a.pay('B_service_descent_visit');x=pending.pop()
        if x is child:return True
        if x in seen:continue
        seen.add(x)
        if len(seen)>128:return False
        pending.extend(x.children)
    return False


def recursive_service_request(a,t,q):
    # Repeated calls of the same definition must strictly descend on at
    # least one immutable object-data input and retain every other input.
    # Exact self-calls retain the existing runtime cycle rejection event.
    leaf=q
    for _ in range(MAX_DEPTH):
        if leaf.op=='task/subtask':leaf,=O.need(leaf,'task/subtask',1)
        elif leaf.op=='task/name':leaf,_=O.need(O.need(leaf,'task/name',1)[0],'claim',2)
        elif leaf.op=='task/complete':leaf=O.need(leaf,'task/complete',3)[1]
        else:break
    if leaf.op!='task/service' or leaf.args[1] is not t.args[1] or leaf is t:return
    if leaf.args[0] is not t.args[0] or len(leaf.args[2].args)!=len(t.args[2].args):
        raise Invalid('recursive service anchor or arity')
    pairs=tuple(zip(t.args[2].args,leaf.args[2].args))
    if not any(x is not y for x,y in pairs) or not all(x is y or proper_data(a,x,y) for x,y in pairs):
        raise Invalid('recursive service does not descend on B structure')


def contract_request(a,m,t,e,rows,memo):
    q=request_expr(a,m,e,rows,memo)
    if t.op=='task/service':
        anchor=t.args[0]
        if e.op in ('build/return-request','build/checked-return'):
            ret=e.args[0] if e.op=='build/return-request' else resolve(a,m,e.args[0],rows,memo)
            scope_request(a,anchor,ret)
            # resolve already verified the exact checked lift/name and
            # constructed the sole authorized extended premise context.
        else:scope_request(a,anchor,q)
        recursive_service_request(a,t,q)
    return q

def prefix(a,m,t,rows,memo):
    if t.op=='task/service':_,steps,out,_=service_parts(a,t,m,memo)
    else:_,steps,out=parts(a,t)
    if not isinstance(rows,tuple) or len(rows)>len(steps):raise Invalid('construction register count')
    for i,r in enumerate(rows):
        if m is not None:m.pay('B_construct_register')
        q=contract_request(a,m,t,steps[i],rows[:i],memo);bound,_,_=O.need(r,'task/result',3)
        if bound is not q or memo.get(q) is not r:raise Invalid('construction register is not exact checked dependency')
    return steps,out

def next_request(a,m,t,rows,memo):
    steps,_=prefix(a,m,t,rows,memo)
    if len(rows)==len(steps):return None
    return contract_request(a,m,t,steps[len(rows)],rows,memo)

def certificate(a,m,t,rows,memo):
    steps,out=prefix(a,m,t,rows,memo)
    if len(rows)!=len(steps):raise Invalid('unfinished structural construction')
    v=resolve(a,m,out,rows,memo)
    if t.op=='task/service':typecheck(a,m,t.args[1].args[3],v,memo)
    return a.call('evidence/checked-construction',t,a.seq(*rows),v)

def result(a,t,p):
    # Project only the immediately computed checked certificate at atomic
    # settlement. Restore and external consumers still call binding.
    _,_,v=O.need(p,'evidence/checked-construction',3)
    return a.call('result/checked-service' if t.op=='task/service' else 'result/checked-construction',v)


def binding(a,m,t,p,memo):
    bound,rows,v=O.need(p,'evidence/checked-construction',3)
    if bound is not t or rows.kind!='tuple':raise Invalid('foreign construction evidence')
    if certificate(a,m,t,rows.args,memo) is not p:raise Invalid('construction result differs from execution')
    return result(a,t,p)


def abstract_plan(a,t,outtype):
    """V127 register procedure abstraction + V128 explicit interface.

    Reify an existing structural plan, not a mathematical solution. Every
    concrete literal operand (including a return descriptor) becomes an
    exact B input; only syntax constructors and register indices survive
    in the name. A new invocation is still an open task requiring all
    fresh checked dependencies. This is syntactic abstraction, not a
    general proof of the procedure's applicability.
    """
    anchor,steps,out=parts(a,t)
    if t.op!='task/build':raise Invalid('abstraction requires concrete build')
    args=[];indexes={};types=[]
    def operand(v):
        a.pay('B_service_abstract_operand')
        if v not in indexes:
            if len(args)>=MAX_STEPS:raise Invalid('service abstraction input bound')
            indexes[v]=len(args);args.append(v)
            if v.op=='task/result':
                task,_,_=O.need(v,'task/result',3)
                ty='name-receipt' if task.op=='task/name' else 'receipt'
            else:
                ty='proof-request' if v.op=='task/prove' else 'service' if v.op=='definition/structural-service' else 'atom' if v.kind=='atom' else 'symbol' if v.kind=='symbol' else 'object'
            types.append(a.call('type/'+ty))
        return a.call('build/input',a.atom(indexes[v]))
    def go(e):
        a.pay('B_service_abstract_expression')
        if e.op=='build/literal':return operand(e.args[0])
        if e.op=='build/ref':return e
        if e.op=='build/project':return a.call(e.op,go(e.args[0]),e.args[1])
        if e.op=='build/tuple':return a.call(e.op,a.seq(*(go(x) for x in e.args[0].args)))
        if e.op in ('build/name','build/subtask','build/resume-completion','build/completion-information','build/completion-representation','build/completion-population'):return a.call(e.op,go(e.args[0]))
        if e.op=='build/return-request':return a.call('build/checked-return',operand(e.args[0]),go(e.args[1]),go(e.args[2]))
        if e.op in ('build/record','build/b-observe','build/B-make'):return a.call(e.op,e.args[0],a.seq(*(go(x) for x in e.args[1].args)))
        if e.op=='build/operation-catalogue':return e
        if e.op in ('build/observed-value','build/operation-of'):return a.call(e.op,go(e.args[0]))
        if e.op=='build/choose-tag':return a.call(e.op,go(e.args[0]),e.args[1],go(e.args[2]),go(e.args[3]))
        if e.op=='build/choose-identical':return a.call(e.op,*(go(x) for x in e.args))
        if e.op in ('build/invoke','build/checked-return','build/proof-request','build/define-service','build/typed-invoke','build/typed-value','build/learn-service','build/record-from','build/type','build/synthesize','build/operation-call','build/complete'):
            return a.call(e.op,*(go(x) for x in e.args))
        raise Invalid('unsupported structural abstraction')
    body=tuple(go(x) for x in steps);result=go(out)
    d=service_definition(a,types,body,result,outtype)
    return service_task(a,anchor,d,args)

def abstract_checked_plan(a,m,t,record,memo,outtype):
    # Bind to a real checked source and rehearse the abstracted service
    # on the exact actual dependency receipts before offering it elsewhere.
    bound,v,p=checked(record,memo)
    if bound is not t or v is not binding(a,m,t,p,memo):raise Invalid('foreign structural source')
    q=abstract_plan(a,t,outtype)
    candidate=certificate(a,m,q,p.args[1].args,memo)
    if candidate.args[2] is not p.args[2]:raise Invalid('abstracted service differs from source')
    return q

def return_plan(a,t):
    """Recover a real dependent recursive request from a blocked return task.

    Nested construction names its checked lift, returns that exact record and
    checked name. The outer continuation builds the actual return request
    from the nested output, not from precomputed proof/answer material.
    """
    original,lift=O.need(t,'task/return',2)
    def lit(x):return a.call('build/literal',x)
    def ref(i):return a.call('build/ref',a.atom(i))
    def pr(x,i):return a.call('build/project',x,a.atom(i))
    def tup(*xs):return a.call('build/tuple',a.seq(*xs))
    def name(x):return a.call('build/name',x)
    # Keep the original build/result envelope for its consuming plans.
    # Adapt the typed service output without treating it as a proof.
    legacy=a.call('task/build',original,a.seq(lit(lift),name(ref(0))),tup(ref(0),ref(1)))
    output_type=a.call('type/tuple',a.seq(a.call('type/receipt'),a.call('type/name-receipt')))
    service=abstract_plan(a,legacy,output_type)
    inner=a.call('task/build',original,a.seq(lit(service)),pr(pr(ref(0),1),0))
    # task/result[1] -> result/checked-construction[0] -> tuple[0].
    lift_record=pr(pr(pr(ref(0),1),0),0)
    lift_name=pr(pr(pr(ref(0),1),0),1)
    q=a.call('build/return-request',t,lift_record,lift_name)
    return a.call('task/build',original,a.seq(lit(inner),q,name(ref(1))),tup(lift_record,ref(1),ref(2)))
