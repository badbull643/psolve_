"""CP45: compare checked partial witness constructions, then construct new ones.

This is a syntax-level experiment. A bounded body is not a negative fact.
All candidate heads come from the existing demand's typed grammar. Exact
source projections and two independently checked prefixes supply the
constructive data; no mathematical inverses, evaluation or witness ranking.
"""
from . import base_objects as O, scoped_proof as C, goal_construction as GD
from . import completion_tasks as CT, completion_feedback as CF, completion_population as PF
from .program_kernel import Invalid

MAX_RECIPES=8
MAX_LEAVES=4


def reify(a,m,d,value):
    """Recover the executable typed syntax that actually constructed value."""
    source,seeds,grammar,out=GD.parts(a,m,d)
    def go(v,ty,depth):
        m.pay('revision_reify')
        if depth>MAX_LEAVES:raise Invalid('revision source depth')
        for path,t in (s.args for s in seeds):
            if t is ty and GD.at(source,tuple(i.atom for i in path.args)) is v:
                return a.call('choice/project',path)
        for k,h,ins,result in (r.args for r in grammar):
            if result is not ty or k.atom!=v.kind or v.kind!='apply' or v.children[0] is not h or len(v.args)!=len(ins.args):continue
            try:children=tuple(go(x,t,depth+1) for x,t in zip(v.args,ins.args))
            except Invalid:continue
            return a.call('choice/make',k,a.seq(a.call('choice/head',h),*children))
        raise Invalid('revision value not from typed source')
    return go(value,out,0)


def observation(a,m,t,o,r,memo):
    """Only actual bounded CP44 completion receipts enter discovery."""
    if o.args[0] is not t:raise Invalid('revision foreign anchor')
    _,edge,k,q=O.need(o,'feedback/origin',4)
    rule,payload,needs=O.need(edge,'agenda/edge',3)
    if rule is not a.symbol('exists-intro') or k.atom!=1 or len(payload.args)!=1 or len(needs.args)!=2:
        raise Invalid('revision unsupported partial')
    p=CT.checked(a,m,q,r,memo)
    if p.args[2] is not a.symbol('bounded') or p.args[3].args[0] is not needs.args[1] or len(p.args[1].args)!=1:
        raise Invalid('revision requires exact bounded body')
    return a.call('goal/revision-observation',o,r)


def evidence(a,m,t,obs):
    """Portable evidence replay; historical bounded labels have no truth authority."""
    o,r=O.need(obs,'goal/revision-observation',2)
    bound,edge,k,q=O.need(o,'feedback/origin',4)
    rule,payload,needs=O.need(edge,'agenda/edge',3)
    if bound is not t or rule is not a.symbol('exists-intro') or k.atom!=1 or len(payload.args)!=1 or C.checked_premises(a,m,t,rule.atom,payload.args)!=needs.args or len(needs.args)!=2:
        raise Invalid('revision foreign inference')
    _,_,prefix=O.need(q,CT.KIND,3)
    if len(prefix.args)!=1:raise Invalid('revision prefix length')
    rec,=prefix.args
    task,val,proof=O.need(rec,'task/result',3)
    if task is not needs.args[0] or val is not C.result_value(a,task):raise Invalid('revision prefix binding')
    C.replay(a,m,task,proof)
    memo={task:rec,q:r}
    if CF.origin(a,m,t,edge,k.atom,memo) is not o or observation(a,m,t,o,r,memo) is not obs:
        raise Invalid('revision provenance')
    return payload.args[0]


def parts(a,m,t,d):
    base,rows=O.need(d,'goal/revision-demand',2)
    GD.verify_proof_demand(a,m,t,base)
    if rows.kind!='tuple' or len(rows.args)!=2:raise Invalid('revision population size')
    values=tuple(evidence(a,m,t,o) for o in rows.args)
    if values[0] is values[1]:raise Invalid('revision observations not distinct')
    codes=tuple(reify(a,m,base,v) for v in values)
    return base,values,codes


def request(a,m,t,batch,record,memo):
    """Derive a demand from an owned live population, not from caller guesses."""
    q,_,profile=O.need(record,'task/result',3)
    if memo.get(q) is not record or q.op!='task/completion-population' or q.args[0] is not t:
        raise Invalid('revision unowned population')
    if batch.kind!='tuple' or len(batch.args)!=len(q.args[1].args) or record.args[1] is not PF.binding(a,q,profile):
        raise Invalid('revision population binding')
    try:base=GD.proof_demand(a,m,t)
    except Invalid:return None
    if base is None:return None
    rows=[]
    for o,r in zip(batch.args,q.args[1].args):
        try:
            row=observation(a,m,t,o,r,memo)
            v=evidence(a,m,t,row)
            reify(a,m,base,v)
        except Invalid:continue
        if any(old[0] is v for old in rows):continue
        rows.append((v,row))
    if len(rows)<2:return None
    return a.call('goal/revision-demand',base,a.seq(*(row for _,row in rows[-2:])))


def candidates(a,m,t,d,limit=MAX_RECIPES):
    """Construct new interfaces by recursive, typed joining of actual choices.

    At each common output type, both orientations and every compatible
    head compete. Prefer the distinct complete witnessed substructures;
    give alternative substructure interfaces later opportunities. No
    old flat-space candidate is reoffered.
    """
    if not 1<=limit<=MAX_RECIPES:raise Invalid('revision recipe limit')
    base,values,codes=parts(a,m,t,d)
    _,_,grammar,out=GD.parts(a,m,base)
    groups=[codes,tuple(reversed(codes))]
    def children(c):
        if c.op!='choice/make':return ()
        return c.args[1].args[1:]
    # Contrast of actual child dataflows: keep one full observed choice
    # while replacing the other by a proper subconstruction.
    for i in range(2):
        for child in children(codes[i]):
            groups.append((child,codes[1-i]))
            groups.append((codes[1-i],child))
    rows=[];seen=set(values)
    for pair in groups:
        for production in grammar:
            kind,head,ins,result=production.args
            m.pay('revision_typed_join')
            if kind.atom!='apply' or result is not out or ins.args!=(out,out):continue
            code=a.call('choice/make',kind,a.seq(a.call('choice/head',head),*pair))
            try:value=GD.verify_code(a,m,base,code,revision=True)
            except Invalid:continue
            if value in seen:continue
            try:GD.verify_code(a,m,base,code)
            except Invalid:pass
            else:continue # initial flat construction family already contains this
            seen.add(value);rows.append(a.call('goal/recipe',code,value))
            if len(rows)>=limit:return a.seq(*rows)
    return a.seq(*rows)


def live(a,m,t,d,memo):
    base,rows=O.need(d,'goal/revision-demand',2)
    for row in rows.args:
        o,r=O.need(row,'goal/revision-observation',2)
        if observation(a,m,t,o,r,memo) is not row:raise Invalid('revision unowned observation')
    parts(a,m,t,d)
