"""Task-relative representations of observed proof obligations, not math models.

Recover V38 retention and V47 profile separation on CP16's exact frozen
structural cube. A bit refers to a requested B proof, never a math value.
All conclusions are relative to these recorded routes, not all proofs.
"""
from . import base_objects as O, information_tasks as I
from .program_kernel import Invalid


def task(a,record):
    q,v,p=O.need(record,'task/result',3)
    if v is not I.binding(a,q,p):raise Invalid('representation information binding')
    return a.call('task/representation',q.args[0],record)


def parts(a,t):
    anchor,record=O.need(t,'task/representation',2)
    q,v,p=O.need(record,'task/result',3)
    I.parts(a,q)
    if anchor is not q.args[0] or v is not I.binding(a,q,p):
        raise Invalid('representation anchor or source')
    return anchor,record,q,p


def admitted(a,t,memo,offers):
    anchor,record,q,p=parts(a,t)
    return q in offers and memo.get(q) is record and bool(p.args[1].args)


def vectors(a,m,p):
    boundary=p.args[1].args;profiles=p.args[2].args
    if not 0<len(boundary)<=I.MAX_BOUNDARY:raise Invalid('representation boundary cap')
    n=1<<len(boundary);index={q:1<<i for i,q in enumerate(boundary)}
    families=[]
    for profile in profiles:
        _,_,supports,_=O.need(profile,'information/goal-profile',4)
        masks=[]
        for family in supports.args:
            m.pay('representation_support_mask',1+len(family.args))
            mask=0
            for q in family.args:
                if q not in index:raise Invalid('foreign representation coordinate')
                mask|=index[q]
            masks.append(mask)
        families.append(masks)
    route_masks=p.args[3].args[1].args
    if len(route_masks)!=2 or any(type(x.atom) is not int or not 0<=x.atom<(1<<n) for x in route_masks):
        raise Invalid('representation routes')
    out=[]
    for s in range(n):
        vector=0
        for j,fam in enumerate(families):
            m.pay('representation_profile_test',1+len(fam))
            if any(s&mask==mask for mask in fam):vector|=1<<j
        for j,bits in enumerate(route_masks,len(families)):
            m.pay('representation_route_test')
            if bits.atom&(1<<s):vector|=1<<j
        out.append(vector)
    return boundary,tuple(out),len(profiles)


def compute(a,m,t,memo):
    anchor,record,q,p=parts(a,t)
    if memo.get(q) is not record:raise Invalid('representation requires actual information result')
    boundary,vs,nprofiles=vectors(a,m,p)
    return a.call('evidence/representation',t,*analyse(a,m,boundary,vs,nprofiles))

def analyse(a,m,boundary,vs,nprofiles):
    """General structural representation analysis of a supplied route vector.
    The caller binds the vector to its own checked source evidence."""
    # Projection by forgetting exact request coordinates. Exhaust every
    # paired structural scenario once. If toggling a coordinate can change
    # even one retained route component, forgetting it loses information.
    keep=[];forgot=[];questions=[]
    for i,b in enumerate(boundary):
        bit=1<<i;witness=None;hidden=None;score=0
        for s,v in enumerate(vs):
            if s&bit:continue
            w=vs[s|bit];m.pay('representation_coordinate_contrast')
            delta=v^w
            if not delta:continue
            score+=(delta>>nprofiles).bit_count()
            row=a.seq(a.atom(s),a.atom(s|bit),a.atom(v),a.atom(w))
            if witness is None:witness=row
            if hidden is None and not delta&1:hidden=row
        if witness is None:forgot.append(b);continue
        keep.append(b)
        # Prefer a witness where root availability alone is unchanged,
        # but a distinct blocked route or child profile changes.
        questions.append(a.call('representation/question',b,hidden if hidden is not None else witness,a.atom(score)))
    projection=a.call('representation/projection',a.seq(*keep),a.seq(*forgot))
    classes={}
    for s,v in enumerate(vs):
        m.pay('representation_quotient_class')
        classes.setdefault(v,[]).append(a.atom(s))
    quotient=a.seq(*(a.call('representation/class',a.atom(v),a.seq(*ss)) for v,ss in classes.items()))
    # A second, coarse abstraction keeps only root reach. Record a witness
    # whenever it confuses two structurally different route vectors.
    first={};contrast=a.atom(None)
    for s,v in enumerate(vs):
        m.pay('representation_coarse_contrast')
        prior=first.setdefault(v&1,(s,v))
        if prior[1]!=v:
            contrast=a.seq(a.atom(prior[0]),a.atom(s),a.atom(prior[1]),a.atom(v));break
    # Interaction is conditional on all the other exact proof requests.
    # Record one witnessed joint-needed and one substitutable interaction
    # per coordinate pair, retaining a bitmask of affected route components.
    interactions=[]
    for i,b in enumerate(boundary):
        for j,c in enumerate(boundary[i+1:],i+1):
            x,y=1<<i,1<<j;found=set()
            for s,v in enumerate(vs):
                if s&(x|y):continue
                vx,vy,vxy=vs[s|x],vs[s|y],vs[s|x|y]
                m.pay('representation_interaction_test')
                for label,bits in (('joint-needed',vxy&~(v|vx|vy)),('substitutable',vx&vy&~v)):
                    if bits and label not in found:
                        found.add(label)
                        interactions.append(a.call('representation/interaction',b,c,a.symbol(label),a.atom(s),a.atom(bits)))
    # Preserve every exact boundary identity and any checked transport
    # receipt in the frozen CP16 record. The quotient is not a task merger.
    return projection,quotient,contrast,a.seq(*questions),a.seq(*interactions)


def binding(a,t,p):
    bound,*_=O.need(p,'evidence/representation',6)
    if bound is not t:raise Invalid('foreign representation result')
    return a.call('result/observed-representation',p)


def order_plans(a,m,record,plans,profile=None):
    """Choose discriminating actual proof requests first; never drop a plan."""
    t,_,p=O.need(record,'task/result',3)
    if record.args[1] is not binding(a,t,p):raise Invalid('foreign representation plan input')
    if profile is not None:
        if profile is not p:raise Invalid('foreign acquired representation profile')
        p=profile
    _,projection,classes,contrast,questions,interactions=p.args
    scores={b:score.atom for b,witness,score in (O.need(x,'representation/question',3) for x in questions.args)}
    ranked=[]
    for plan in plans.args:
        support,requests=O.need(plan,'information/plan',2)
        pairs=list(zip(support.args,requests.args))
        m.pay('representation_plan_order',1+len(pairs))
        pairs.sort(key=lambda pair:-scores.get(pair[0],0))
        best=max((scores.get(b,0) for b,_ in pairs),default=0)
        ranked.append((best,a.call('information/plan',a.seq(*(b for b,_ in pairs)),a.seq(*(r for _,r in pairs)))))
    return a.seq(*(plan for _,plan in sorted(ranked,key=lambda row:-row[0])))


def question_for(m,record,b):
    for q in record.args[2].args[4].args:
        m.pay('representation_question_lookup')
        if q.args[0] is b:return q
    return None
