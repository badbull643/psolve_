"""CP48: acquire durable checked local dataflow definitions.

The outer relation head and terminal/membership controls are learned from
an actual complete, checked source proof. No CP46 equality coordinates or
mathematical inverse table is used here. A bounded single-open-object
projection interface and unary proof chains remain supplied structural
restrictions. New proof claims are always independently checked.

The catalogue verifier reconstructs each compiled bundle from its verified
choice origin. Dispatch only accepts a verified inherited catalogue; it
checks exact fragment ownership and typed composition, not the whole source
proof once again. No source scalar is used as a fresh answer.
"""
from . import base_objects as O, goal_construction as GD, proof_transfer as PT
from . import proof_rules as Q, scoped_proof as C
from .program_kernel import Invalid

MAX_BUNDLES=8
MAX_PATHS=128
MAX_PLANS=4


def occurrences(a,m,root,needle):
    """B term occurrence coordinates, not values in a carrier."""
    todo=[((),root)];out=[];n=0
    while todo:
        path,v=todo.pop();n+=1;m.pay('fragment_occurrence')
        if n>MAX_PATHS or len(path)>GD.MAX_DEPTH:raise Invalid('fragment occurrence cap')
        if v is needle:out.append(path);continue
        if v.kind=='apply' and v.op!='term/const':
            todo.extend(((*path,i),x) for i,x in reversed(tuple(enumerate(v.args))) if x.kind=='apply')
    return tuple(out)


def flow(a,m,base,contract):
    """Match the observed outer proof interface, then project the open path.
    Both positions of a binary observed relation are structural hypotheses;
    the original relation is never rewritten or declared commutative.
    """
    rule,head,arity,ty,member_head,member_path,ml,rr,bl=O.need(contract,'fragment/contract',9)
    source,seeds,grammar,out=GD.parts(a,m,base)
    focus,_,body=source.args
    if body.kind!='apply' or body.children[0] is not head or len(body.args)!=arity.atom or arity.atom!=2 or out is not ty:
        raise Invalid('fragment relation interface')
    hits=occurrences(a,m,body,focus)
    if len(hits)!=1 or not 2<=len(hits[0])<=4:raise Invalid('fragment open path')
    hole=hits[0]
    def project(path):
        raw=a.datum((3,*(j+1 for j in path)))
        if a.call('goal/source',raw,out) not in seeds:raise Invalid('fragment source projection')
        return a.call('choice/project',raw)
    target=project((1-hole[0],));layers=[]
    for depth in range(1,len(hole)):
        path=hole[:depth];dep=hole[depth];node=Q.at(body,path)
        if node.kind!='apply' or len(node.args)!=2 or dep not in (0,1):raise Invalid('fragment local interface')
        if not any(p.args[1] is node.children[0] and p.args[2].args==(out,out) and p.args[3] is out for p in grammar):
            raise Invalid('fragment local grammar')
        layers.append((path,dep,project((*path,1-dep)),node.children[0]))
    return target,tuple(layers),hole,grammar,out


def compile_origin(a,m,e):
    """Called only after the choice origin is checked by the owning book."""
    if e.op!='definition/choice-origin-single':return None
    rule,program,p,use=O.need(e,e.op,4)
    g,pr,pl,cs=O.need(p,'proof/step',4)
    if pr is not rule or len(pl.args)!=1 or len(cs.args)!=2:raise Invalid('fragment root source')
    t=C.task(a,g);base=GD.proof_demand(a,m,t)
    if base is None:return None
    source,seeds,grammar,out=GD.parts(a,m,base)
    k,children=O.need(program.args[1],'choice/make',2)
    if k is not a.symbol('tuple') or len(children.args)!=1:raise Invalid('fragment construction wrapper')
    code=children.args[0];w=pl.args[0]
    if GD.verify_code(a,m,base,code,revision=True) is not w:raise Invalid('fragment witness binding')
    mr,mo,ml=PT.chain(a,m,cs.args[0]);br,bo,bl=PT.chain(a,m,cs.args[1])
    if () not in br:raise Invalid('fragment outer reduction not observed')
    relation=br[()].args[0];member=cs.args[0].args[0]
    paths=occurrences(a,m,member,w)
    if len(paths)!=1 or relation.kind!='apply' or member.kind!='apply':raise Invalid('fragment observed premise interface')
    mp=paths[0]
    contract=a.call('fragment/contract',rule,relation.children[0],a.atom(len(relation.args)),out,member.children[0],a.datum(mp),ml.args[1],br[()].args[1],bl.args[1])
    target,layers,hole,grammar,out=flow(a,m,base,contract)
    found=PT.peel(a,m,code,target,layers)
    if occurrences(a,m,cs.args[1].args[0],w)!=(hole,):
        raise Invalid('fragment body embedding')
    construction=tuple(path for _,_,path in found)
    # Reject extra/invented steps: the exact checked source trace must cover
    # all construction and relation dependency sites in the discovered flow.
    if mo!=tuple((*mp,*wp) for wp in construction) or bo!=tuple((*hole,*wp) for wp in construction)+tuple(x[0] for x in reversed(layers))+((),):
        raise Invalid('fragment unsupported source dependency')
    fragments=[]
    for i,((path,dep,other,observed),(h,pos,wp)) in enumerate(zip(layers,found)):
        m.pay('fragment_compile')
        if not any(r.args[1] is h and r.args[2].args==(out,out) and r.args[3] is out for r in grammar):raise Invalid('fragment constructor type')
        fragments.append(a.call('definition/durable-proof-fragment',e,a.atom(i),contract,a.call('transfer/interface',observed,a.atom(dep),out),h,a.atom(pos),mr[(*mp,*wp)],br[(*hole,*wp)],br[path],ml,br[()],bl))
    return a.call('definition/fragment-bundle',e,contract,a.seq(*fragments))


def verify_bundles(a,m,entries,bundles):
    if len(bundles)>MAX_BUNDLES:raise Invalid('fragment bundle cap')
    seen=set();last=-1
    for bundle in bundles:
        if bundle.op=='definition/induced-bundle':
            from . import induced_interfaces as IF
            compiler=IF.compile_origin
        else:compiler=compile_origin
        e,contract,fs=O.need(bundle,bundle.op,3)
        if e not in entries or e in seen or entries.index(e)<=last or compiler(a,m,e) is not bundle:
            raise Invalid('unverified fragment origin')
        seen.add(e);last=entries.index(e)
    return bundles


def catalogue_bundles(cat):
    if cat.op!='session/choices' or len(cat.args) not in (2,3):raise Invalid('fragment catalogue')
    if len(cat.args)==2:return ()
    rows=cat.args[2]
    if rows.kind!='tuple' or not 1<=len(rows.args)<=MAX_BUNDLES:raise Invalid('fragment catalogue size')
    return rows.args


def owned(cat):
    """Require verified inherited bundles. Callers own catalogue admission."""
    pool={}
    for bundle in catalogue_bundles(cat):
        e,contract,fs=bundle.args
        if e not in cat.args[1].args:raise Invalid('fragment catalogue source')
        pool.setdefault(contract,[]).extend(fs.args)
    return pool


def compose(a,m,code,other,f,grammar,out,observed,dep):
    m.pay('fragment_interface_match')
    if f.args[3] is not a.call('transfer/interface',observed,a.atom(dep),out):raise Invalid('fragment input type')
    h,pos=f.args[4:6]
    if pos.atom not in (0,1) or not any(r.args[1] is h and r.args[2].args==(out,out) and r.args[3] is out for r in grammar):raise Invalid('fragment output type')
    args=(code,other) if pos.atom==0 else (other,code)
    return a.call('choice/make',a.symbol('apply'),a.seq(a.call('choice/head',h),*args))


def plans(a,m,t,cat):
    if t.op!='task/prove' or t.args[1] is not C.empty(a) or t.args[0].op!='term/exists':return a.seq()
    base=GD.proof_demand(a,m,t)
    if base is None:return a.seq()
    result=[]
    for contract,pool in owned(cat).items():
        try:target,layers,hole,grammar,out=flow(a,m,base,contract)
        except Invalid:continue
        choices=[(target,())]
        for path,dep,other,head in layers:
            new=[];seen=set()
            for code,used in choices:
                for f in pool:
                    if f.args[0].args[2].args[0] is t.args[0]:continue
                    try:fresh=compose(a,m,code,other,f,grammar,out,head,dep)
                    except Invalid:continue
                    if fresh not in seen:seen.add(fresh);new.append((fresh,(*used,f)))
                    if len(new)>=MAX_PLANS:break
                if len(new)>=MAX_PLANS:break
            choices=new
            if not choices:break
        for code,fs in choices:
            try:w=GD.verify_code(a,m,base,code,revision=True)
            except Invalid:continue
            result.append(a.call('fragment/plan',t,base,code,w,contract,a.seq(*fs)))
            if len(result)>=MAX_PLANS:return a.seq(*result)
    return a.seq(*result)


def checked_plan(a,m,t,cat,plan):
    bound,base,code,w,contract,fs=O.need(plan,'fragment/plan',6)
    if bound is not t or GD.proof_demand(a,m,t) is not base or fs.kind!='tuple':raise Invalid('fragment task binding')
    target,layers,hole,grammar,out=flow(a,m,base,contract)
    pool=owned(cat).get(contract,())
    if len(fs.args)!=len(layers):raise Invalid('fragment layer mismatch')
    actual=target
    for f,(_,dep,other,head) in zip(fs.args,layers):
        if f not in pool or f.args[0].args[2].args[0] is t.args[0]:raise Invalid('unowned proof fragment')
        actual=compose(a,m,actual,other,f,grammar,out,head,dep)
    if actual is not code or GD.verify_code(a,m,base,code,revision=True) is not w:raise Invalid('fragment plan executable')
    return target,layers,hole


def execute(a,m,t,cat,plan):
    target,layers,hole=checked_plan(a,m,t,cat,plan)
    _,base,code,w,contract,frags=plan.args
    found=PT.peel(a,m,code,target,layers);fs=frags.args
    rule,head,arity,ty,mhead,mp,ml,rr,bl=contract.args
    member_path=a.value(mp)
    needs=C.checked_premises(a,m,t,rule.atom,(w,))
    if len(needs)!=2 or needs[0].args[0].children[0] is not mhead or Q.at(needs[0].args[0],member_path) is not w or Q.at(needs[1].args[0],hole) is not w:
        raise Invalid('fragment actual source embedding')
    mem=[(f.args[6],(*member_path,*wp)) for f,(_,_,wp) in zip(fs,found)]
    body=[(f.args[7],(*hole,*wp)) for f,(_,_,wp) in zip(fs,found)]
    body.extend((f.args[8],layer[0]) for f,layer in reversed(tuple(zip(fs,layers))))
    end=fs[0];body.append((end.args[10],()))
    p0,r0=PT.instantiate_chain(a,m,needs[0],mem,end.args[9])
    p1,r1=PT.instantiate_chain(a,m,needs[1],body,end.args[11])
    p=C.proof(a,t,rule.atom,(w,),(p0,p1));C.replay(a,m,t,p)
    return a.call('fragment/execution',plan,a.seq(r0,r1),p)
