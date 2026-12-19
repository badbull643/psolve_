"""CP47: compose construction fragments together with their checked local proof sites.

The sources are *inherited* named choice origins, including their complete
original certificates. The narrow existing CP46 single-hole adapter supplies
coordinates, not inverse rules. A fragment has a typed local interface, an
observed construction head/order and the three observed proof step controls.
The new consumer instantiates those controls at fresh structural coordinates,
one existing local_prepare/check per instruction, and checks the full proof.
No source scalar, cached proof, equation inverse table or evaluator is used.
"""
from . import base_objects as O, goal_construction as GD, body_feedback as BF
from . import construction_learning as CL, proof_rules as Q, scoped_proof as C
from .program_kernel import Invalid

MAX_PLANS=4
MAX_STEPS=24


def chain(a,m,p):
    """Only the observed unary elementary chains ending in a checked leaf.
    Refuse branching, scoped hypotheses, and other unsupported interfaces.
    """
    rows={};order=[]
    for _ in range(MAX_STEPS):
        m.pay('transfer_source_step')
        g,r,pl,cs=O.need(p,'proof/step',4)
        if not cs.args:
            if pl.args or Q.checked_premises(a,m,g,r.atom,pl.args):raise Invalid('transfer terminal')
            return rows,tuple(order),p
        if r is not a.symbol('elementary-replace') or len(cs.args)!=1:raise Invalid('transfer source chain')
        path=a.value(pl.args[0])
        if path in rows:raise Invalid('transfer repeated source site')
        rows[path]=p;order.append(path);p=cs.args[0]
    raise Invalid('transfer source cap')


def peel(a,m,code,target,layers):
    """Match the actual executable spine against its exact source siblings.
    Return construction head, nested operand position, and witness site per layer.
    """
    found=[None]*len(layers);wpath=()
    for n in range(len(layers)-1,-1,-1):
        m.pay('transfer_construction_spine')
        _,_,other,_=layers[n]
        k,children=O.need(code,'choice/make',2)
        if k is not a.symbol('apply') or len(children.args)!=3:raise Invalid('transfer construction interface')
        h,=O.need(children.args[0],'choice/head',1)
        operands=children.args[1:]
        if sum(x is other for x in operands)!=1:raise Invalid('transfer source projection')
        nextpos=1-operands.index(other)
        found[n]=(h,nextpos,wpath);code=operands[nextpos];wpath=(*wpath,nextpos)
    if code is not target:raise Invalid('transfer target projection')
    return tuple(found)


def fragments(a,m,e):
    """Named B fragments reconstructed only from a verified original origin."""
    if e.op!='definition/choice-origin-single':return ()
    rule,program,p,use=O.need(e,e.op,4)
    if CL.single_origin(a,m,p,use) is not e:raise Invalid('transfer origin replay')
    t,code,proof=GD.use_parts(a,m,use)
    if proof is not p:raise Invalid('transfer origin binding')
    base=GD.proof_demand(a,m,t)
    if base is None:return ()
    target,layers,grammar,out=BF.coordinates(a,m,base)
    found=peel(a,m,code,target,layers)
    _,_,_,cs=O.need(p,'proof/step',4)
    if len(cs.args)!=2:raise Invalid('transfer premise count')
    mr,mo,ml=chain(a,m,cs.args[0]);br,bo,bl=chain(a,m,cs.args[1])
    hole=(*layers[-1][0],layers[-1][1])
    construction=tuple(path for _,_,path in found)
    # Demand exactly the observed complete dataflow, not a guessed traversal.
    # Each reduction control is retained from the checked original proof.
    if mo!=tuple((0,*w) for w in construction) or bo!=tuple((*hole,*w) for w in construction)+tuple(x[0] for x in reversed(layers))+((),):
        raise Invalid('transfer unsupplied proof dependency')
    rows=[]
    for i,((path,dep,other,observed),(h,pos,w)) in enumerate(zip(layers,found)):
        if not any(r.args[1] is h and r.args[2].args==(out,out) and r.args[3] is out for r in grammar):raise Invalid('transfer constructor type')
        rows.append(a.call('definition/proof-fragment',e,a.atom(i),a.call('transfer/interface',observed,a.atom(dep),out),h,a.atom(pos),mr[(0,*w)],br[(*hole,*w)],br[path],ml,br[()],bl))
    return tuple(rows)


def plans(a,m,t,cat):
    """Compose matching local named interfaces across different input shapes."""
    if t.op!='task/prove' or t.args[1] is not C.empty(a) or t.args[0].op!='term/exists':return a.seq()
    base=GD.proof_demand(a,m,t)
    if base is None:return a.seq()
    try:target,layers,grammar,out=BF.coordinates(a,m,base)
    except Invalid:return a.seq()
    _,entries=CL.catalogue_parts(cat)
    pool=[]
    for e in entries:
        try:rows=fragments(a,m,e)
        except Invalid:continue
        if e.args[2].args[0] is t.args[0]:continue
        pool.extend(rows)
    choices=[(target,())]
    for _,dep,other,observed in layers:
        new=[];seen=set()
        for code,used in choices:
            for f in pool:
                m.pay('transfer_interface_match')
                if f.args[2] is not a.call('transfer/interface',observed,a.atom(dep),out):continue
                h,pos=f.args[3:5]
                if not any(r.args[1] is h and r.args[2].args==(out,out) and r.args[3] is out for r in grammar):continue
                args=(code,other) if pos.atom==0 else (other,code)
                fresh=a.call('choice/make',a.symbol('apply'),a.seq(a.call('choice/head',h),*args))
                if fresh not in seen:
                    seen.add(fresh);new.append((fresh,(*used,f)))
                if len(new)>=MAX_PLANS:break
            if len(new)>=MAX_PLANS:break
        choices=new
        if not choices:return a.seq()
    result=[]
    for code,rows in choices:
        try:w=GD.verify_code(a,m,base,code,revision=True)
        except Invalid:continue
        result.append(a.call('transfer/plan',t,base,code,w,a.seq(*rows)))
    return a.seq(*result)


def checked_plan(a,m,t,cat,plan):
    if plan not in plans(a,m,t,cat).args:raise Invalid('unowned transfer plan')
    return plan


def instantiate_chain(a,m,t,instructions,leaf):
    """Instantiate the supplied sequence of observed *one-site* controls.
    Each next typed request is the actual premise of a checked inference.
    Reassemble checked returns bottom-up; no search, generic evaluator, or
    invented control. All requests retain the exact original scope.
    """
    stack=[];q=t;receipts=[]
    if len(instructions)>=MAX_STEPS:raise Invalid('transfer instruction limit')
    for source,path in instructions:
        m.pay('transfer_instruction')
        _,rule,_,_=O.need(source,'proof/step',4)
        g,c=C.goal_context(a,q)
        if c is not C.empty(a):raise Invalid('transfer scope')
        payload,local=Q.local_prepare(a,m,g,rule,a.datum(path)).args
        needs=C.checked_premises(a,m,q,rule.atom,payload.args)
        if len(needs)!=1 or needs[0] is not C.task(a,local.args[0],c):raise Invalid('transfer checked request')
        stack.append((q,rule,payload));q=needs[0]
    _,rule,pl,children=O.need(leaf,'proof/step',4)
    if pl.args or children.args or C.checked_premises(a,m,q,rule.atom,()):raise Invalid('transfer open final premise')
    p=C.proof(a,q,rule.atom,(),())
    receipts.append(a.call('task/result',q,C.result_value(a,q),p))
    for q,rule,payload in reversed(stack):
        p=C.proof(a,q,rule.atom,payload.args,(p,))
        receipts.append(a.call('task/result',q,C.result_value(a,q),p))
    C.replay(a,m,t,p)
    return p,a.seq(*receipts)


def execute(a,m,t,cat,plan):
    checked_plan(a,m,t,cat,plan)
    bound,base,code,w,frags=O.need(plan,'transfer/plan',5)
    if bound is not t:raise Invalid('transfer task binding')
    target,layers,_,_=BF.coordinates(a,m,base)
    found=peel(a,m,code,target,layers)
    hole=(*layers[-1][0],layers[-1][1]);fs=frags.args
    # Translate each original checked control to the corresponding new B site.
    mem=[(f.args[5],(0,*wpath)) for f,(_,_,wpath) in zip(fs,found)]
    body=[(f.args[6],(*hole,*wpath)) for f,(_,_,wpath) in zip(fs,found)]
    body.extend((f.args[7],layer[0]) for f,layer in reversed(tuple(zip(fs,layers))))
    end=fs[0];body.append((end.args[9],()))
    rule=end.args[0].args[0]
    needs=C.checked_premises(a,m,t,rule.atom,(w,))
    if len(needs)!=2:raise Invalid('transfer root interface')
    p0,r0=instantiate_chain(a,m,needs[0],mem,end.args[8])
    p1,r1=instantiate_chain(a,m,needs[1],body,end.args[10])
    p=C.proof(a,t,rule.atom,(w,),(p0,p1));C.replay(a,m,t,p)
    return a.call('transfer/execution',plan,a.seq(r0,r1),p)
