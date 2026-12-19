"""CP52: buy bounded typed compositions from checked local prefixes.

A refused candidate is not a theorem. A unary elementary prefix from
its actual proof request can nevertheless check a proper construction's
reduction. That syntax is reusable as a typed operand; no computed
literal is substituted into the next construction or used for ranking.
Only a replayed original root and ordinary consuming edge admit a choice.
"""
from . import base_objects as O, scoped_proof as C, proof_rules as Q
from . import goal_construction as GD, cold_runtime as CR, patterns as P
from . import hypothesis_runtime as HR
from .program_kernel import Invalid

MAX_BATCHES=64
MAX_ROWS=16
MAX_STEPS=5200
MAX_PURCHASE=786432


def sources(code):
    if code.op=='choice/project':return (code.args[0],)
    if code.op!='choice/make':raise Invalid('cold composition code')
    return tuple(p for c in code.args[1].args if c.op!='choice/head' for p in sources(c))


def eligible(space):
    return len(space.args[1].args[1].args)==GD.MAX_SEEDS


def checked_source(a,m,t,d,space=None):
    base,recipe,index,anchor,path,prefix=O.need(d,'goal/widen-demand',6)
    GD.verify_proof_demand(a,m,t,base)
    if type(index.atom) is not int or not 0<=index.atom<GD.MAX_RECIPES:
        raise Invalid('cold composition source index')
    if space is None:
        rows=GD.plans(a,m,base,index.atom+1)
        if len(rows.args)!=index.atom+1 or rows.args[-1] is not recipe:raise Invalid('cold composition source recipe')
    elif space.args[:2]!=(t,base) or index.atom>=len(space.args[2].args) or space.args[2].args[index.atom] is not recipe:
        raise Invalid('cold composition foreign live space')
    code,w=O.need(recipe,'goal/recipe',2)
    if GD.verify_code(a,m,base,code) is not w:raise Invalid('cold composition source code')
    used=sources(code)
    _,seeds,grammar,out=GD.parts(a,m,base)
    if len(used)!=GD.MAX_LEAVES or len(set(used))!=len(used) or len(seeds)!=GD.MAX_SEEDS:
        raise Invalid('cold composition support size')
    if anchor not in C.checked_premises(a,m,t,'exists-intro',(w,)):
        raise Invalid('cold composition source anchor')
    root_path=a.value(path)
    if type(root_path) is not tuple or Q.at(anchor.args[0],root_path) is not w:
        raise Invalid('cold composition source site')
    if prefix.kind!='tuple' or not 1<=len(prefix.args)<=CR.MAX_DEPTH:
        raise Invalid('cold composition prefix bound')
    current=anchor
    for i,row in enumerate(prefix.args):
        q,edge=O.need(row,'cold/prefix-step',2)
        rule,payload,needs=O.need(edge,'agenda/edge',3)
        if q is not current or rule is not a.symbol('elementary-replace') or len(needs.args)!=1 or needs.args!=C.checked_premises(a,m,q,rule.atom,payload.args):
            raise Invalid('cold composition unchecked prefix')
        p=a.value(payload.args[0]);last=i==len(prefix.args)-1
        # Other local reductions are allowed, but not replacing an ancestor
        # of the witness occurrence or already replacing the witness itself.
        if (last and p!=root_path) or (not last and len(p)<=len(root_path) and root_path[:len(p)]==p):
            raise Invalid('cold composition source replaced out of order')
        current=needs.args[0]
    if Q.at(current.args[0],root_path).op!='term/const':
        raise Invalid('cold composition incomplete reduction')
    return base,recipe,used,seeds,grammar,out


def candidates(a,m,t,d,limit=None,space=None):
    base,recipe,used,seeds,grammar,out=checked_source(a,m,t,d,space)
    if limit is None:limit=MAX_ROWS
    if type(limit) is not int or not 1<=limit<=MAX_ROWS:raise Invalid('cold composition row cap')
    source=base.args[0];rows=[];seen=set()
    for seed in seeds:
        path,ty=seed.args
        if path in used:continue
        leaf=a.call('choice/project',path);value=GD.at(source,a.value(path))
        for p in grammar:
            kind,head,ins,to=p.args
            if len(ins.args)!=2 or to is not out:continue
            for left,right,lv,rv,types in ((recipe.args[0],leaf,recipe.args[1],value,(out,ty)),(leaf,recipe.args[0],value,recipe.args[1],(ty,out))):
                m.pay('cold_composition_competing_operand')
                if ins.args!=types:continue
                xs=(left,right);vs=(lv,rv)
                if kind.atom=='apply':xs=(a.call('choice/head',head),*xs);vs=(head,*vs)
                code=a.call('choice/make',kind,a.seq(*xs));w=a.make(kind.atom,vs)
                if w in seen:continue
                if GD.verify_code(a,m,base,code,widen=True) is not w:raise Invalid('cold composition extension code')
                seen.add(w);rows.append(a.call('goal/recipe',code,w))
                if len(rows)==limit:return a.seq(*rows)
    return a.seq(*rows)


def offer(a,m,space,index,obs):
    """Extract a checked actual unary prefix, not an inferred inverse."""
    recipe,anchor,_,_,stack,_,_=O.need(obs,'cold/refusal',7)
    if len(sources(recipe.args[0]))!=GD.MAX_LEAVES:return None
    paths=tuple(path for path,part in Q.sites(anchor.args[0]) if part is recipe.args[1])
    if not paths:return None
    prefix=[]
    for frame in stack.args:
        q,_,_,edge,_=O.need(frame,'cold/frame',5)
        if edge is a.atom(None) or edge.args[0] is not a.symbol('elementary-replace') or len(edge.args[2].args)!=1:break
        prefix.append(a.call('cold/prefix-step',q,edge))
        path=a.value(edge.args[1].args[0])
        if path not in paths:continue
        d=a.call('goal/widen-demand',space.args[1],recipe,a.atom(index),anchor,a.datum(path),a.seq(*prefix))
        rows=candidates(a,m,space.args[0],d,space=space)
        return a.call('goal/space',space.args[0],d,rows) if rows.args else None
    return None


def initial(a,space,learn,adaptive):
    n=a.atom(0)
    return a.call('worklet/cold-composed',CR.initial(a,space,learn),a.atom(None),n,n,n,n,a.atom(adaptive),n)


def measured(a,m,s):
    # Rule pattern cache is warmed outside the quote so its state cannot
    # alter a reconstructed measured price after checkpoint restoration.
    if hasattr(a,'heads'):
        for rule in Q.HEADS:
            if rule not in a.heads:a.heads[rule]=P.expr(a,Q.HEADS[rule])
    return HR.measured(a,m,CR.advance,s)


def export(a,m,observation):
    # This is the actual payload returned to the event log. Avoid an
    # ambient representation-cache hit changing the measured price.
    previous=getattr(a,'frozen_export',False)
    if hasattr(a,'frozen_export'):a.frozen_export=True
    try:return a.pack(observation)
    finally:
        if hasattr(a,'frozen_export'):a.frozen_export=previous


def advance(a,m,s):
    """One ordinary search transition; extension batches interleave with base.
    Buy from the paid price of actual prior base+extension cycles, including
    the emitted observation serialization, not a supplied math cost model.
    """
    base,extension,step,price,batches,purchased,adaptive,last=O.need(s,'worklet/cold-composed',8)
    none=a.atom(None)
    if step.atom>=MAX_STEPS:return 'exhausted',s,none,0,None
    ext=extension is not none;current=extension if ext else base
    (kind,next_state,obs),cost=measured(a,m,current)
    total=price.atom+cost;count=batches.atom;credit=purchased.atom;launch=none;quote=0
    cycle_end=False;reset=False;prior=last.atom
    if ext:
        extension=none if kind=='exhausted' else next_state
        if kind=='exhausted':
            # Carry the actually observed control profiles forward, never a
            # numeric answer. Every composed candidate is newly checked.
            base=CR.state(a,base.args[0],base.args[1].atom,next_state.args[2],next_state.args[3],
                          base.args[4],base.args[5].atom,base.args[6].atom)
            kind='active';cycle_end=True
    else:
        if kind=='exhausted':return kind,s,none,0,None
        base=next_state
        if kind in ('refused','winner'):
            if kind=='refused' and count<MAX_BATCHES:
                launch,planning=HR.measured(a,m,offer,base.args[0],base.args[1].atom-1,obs)
                launch=launch or none
                if launch is not none:
                    count+=1
                    extension=CR.state(a,launch,0,base.args[2],base.args[3],none,0,base.args[6].atom)
                    if adaptive.atom:
                        # The first opportunity quotes its actual source;
                        # later ones compare against the prior purchased
                        # cycle price. No negative result prunes a recipe.
                        quote=min(MAX_PURCHASE-credit,max(total*len(launch.args[2].args),prior))
                        credit+=quote
                else:reset=True
                total+=planning
            else:reset=True
    observation=a.call('cold/composition-step',a.atom(ext),a.symbol(kind),obs,a.atom(cost),launch,a.atom(quote))
    wire,serialization=HR.measured(a,m,export,observation)
    total+=serialization
    if cycle_end:prior=total;total=0
    elif reset:total=0
    r=a.call('worklet/cold-composed',base,extension,a.atom(step.atom+1),a.atom(total),a.atom(count),a.atom(credit),adaptive,a.atom(prior))
    return kind,r,observation,quote,wire


def winner(s):
    base,extension=s.args[:2]
    return extension if extension.op=='worklet/cold-search' and extension.args[4].op=='cold/winner' else base


def validate(a,m,space,s,learn,adaptive):
    f=O.need(s,'worklet/cold-composed',8)
    if f[0].args[0] is not space or f[6] is not a.atom(adaptive) or type(f[2].atom) is not int or not 0<=f[2].atom<=MAX_STEPS:
        raise Invalid('cold composition checkpoint bound')
    cur=initial(a,space,learn,adaptive)
    for _ in range(f[2].atom):
        kind,cur,_,_,_=advance(a,m,cur)
        if kind=='exhausted':raise Invalid('cold composition checkpoint beyond bound')
    if cur is not s:raise Invalid('cold composition changed prefix')
    return winner(cur)
