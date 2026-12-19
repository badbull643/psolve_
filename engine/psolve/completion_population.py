"""CP44: compare actual bounded completion interfaces, not candidate values.

A population is made of owned progress receipts at one exact anchor.
Availability scenarios refer only to exact next B requests. Cross-source
proof lifts and exact checked receipts are potential routes, not proof of
the remaining claim. Arbitrary service results are never equated.
"""
from . import base_objects as O, completion_tasks as CT, completion_feedback as CF
from . import dependent_build as DB, scoped_proof as C, information_tasks as I
from . import representation_tasks as RP
from .program_kernel import Invalid

KIND='task/completion-population'
MAX_ORIGINS=12
MAX_ANCHOR=6
MAX_BATCH=3
MAX_PROPOSALS=3
MAX_NODES=128

def request(a,anchor,records):
    return a.call(KIND,anchor,a.seq(*records))

def parts(a,m,t,memo):
    anchor,rows=O.need(t,KIND,2);C.validate_task(a,anchor)
    if rows.kind!='tuple' or not 2<=len(rows.args)<=MAX_BATCH or len(set(rows.args))!=len(rows.args):raise Invalid('completion population size')
    out=[]
    for r in rows.args:
        q,_,_=DB.checked(r,memo)
        p=CT.checked(a,m,q,r,memo)
        if q.args[0] is not anchor or p.args[2] is not a.symbol('bounded'):raise Invalid('population foreign or nonbounded source')
        debt,_=O.need(p.args[3],'completion/debt',2)
        out.append((r,p.args[1].args,debt))
    return anchor,tuple(out)

def nodes(m,x):
    """Bounded exact B-DAG footprint; no operation-specific interpretation."""
    todo=[x];seen=set();out=set()
    while todo and len(seen)<MAX_NODES:
        q=todo.pop()
        if q in seen:continue
        m.pay('population_structure_visit');seen.add(q)
        if q.args:
            out.add(q);todo.extend(reversed(q.args))
    return out

def compute(a,m,t,memo):
    anchor,rows=parts(a,m,t,memo)
    # Prefix receipts remain bound to each source; only exact checked
    # request identities can be shared. Later external memo growth cannot
    # silently change the frozen population analysis.
    sources=dict.fromkeys(r for _,prefix,_ in rows for r in prefix)
    owned={r.args[0]:r for r in sources}
    coords=tuple(dict.fromkeys(debt for _,_,debt in rows))
    n=1<<len(coords);bits=[];universe=(1<<n)-1
    for _,_,debt in rows:
        mask=0
        for s in range(n):
            m.pay('population_route_scenario')
            if debt in owned or s&(1<<coords.index(debt)):mask|=1<<s
        bits.append(mask)
    union=0
    for b in bits:union|=b
    profile=I.goal_profile(a,m,t,coords,union)
    vector=[]
    for s in range(n):
        v=0
        for i,b in enumerate(bits):
            m.pay('population_representation_scenario')
            if b&(1<<s):v|=1<<(i+1)
        vector.append(v|bool(v))
    representation=a.call('population/representation',*RP.analyse(a,m,coords,tuple(vector),1))
    cuts={q for fam in profile.args[3].args for q in fam.args}
    keep=set(representation.args[0].args[0].args)
    proof_sources=tuple(r for r in sources if r.args[0].op=='task/prove')
    proof_debts=tuple(d for d in coords if d.op=='task/prove')
    links=I.transport_links(a,m,proof_debts,proof_sources)
    distinctions=[]
    for i,(r,p,d) in enumerate(rows):
        for s,q,e in rows[:i]:
            m.pay('population_route_contrast')
            distinctions.append(a.call('population/contrast',s,r,a.atom(d is e),a.seq(*(x for x in q if x in p)),a.seq(*(x for x in p if x not in q)),a.seq(*(x for x in q if x not in p))))
    proposals=[]
    for i,(r,p,debt) in enumerate(rows):
        if debt in owned:
            proposals.append((3,0,i,a.call('population/proposal',r,debt,owned[debt],a.symbol('exact-checked-debt'),a.atom(0))))
            continue
        if debt not in keep or debt not in cuts or debt.op!='task/prove':continue
        # Consider checked receipts from the other routes, not only the
        # incumbent prefix. Actual transport links outrank mere structural
        # overlap; overlap itself is not a claim of semantic usefulness.
        dnodes=nodes(m,debt.args[0]);candidates=[]
        for src in proof_sources:
            alt=CF.lifts(a,m,anchor,debt,(src,))
            if not alt:continue
            lift=src.args[0]
            score=len(dnodes & nodes(m,lift.args[0]))
            linked=any(l.args[0] is src and debt in l.args[1:3] for l in links)
            cross=src not in p
            # A nonoverlapping cross receipt is not a reason to prefer it
            # over an overlapping local one. No mathematical operation tag.
            rank=2 if linked else 1 if cross and score else 0
            candidates.append((rank,score,cross,alt[0],src))
        if not candidates:continue
        rank,score,cross,alt,src=max(candidates,key=lambda x:x[:3])
        label='checked-transport-lift' if rank==2 else 'cross-source-lift' if cross else 'local-lift'
        proposals.append((rank,score,i,a.call('population/proposal',r,alt,src,a.symbol(label),a.atom(score))))
    # One independent proposal per distinct source. Ties offer the newest
    # observed interface first, but no route owns all subsequent attempts.
    proposals.sort(key=lambda x:x[:3],reverse=True)
    return a.call('evidence/completion-population',t,a.seq(*coords),profile,a.seq(*(a.atom(b) for b in bits)),representation,a.seq(*links),a.seq(*distinctions),a.seq(*(x[3] for x in proposals[:MAX_PROPOSALS])))

def binding(a,t,p):
    O.need(p,'evidence/completion-population',8)
    if p.args[0] is not t:raise Invalid('foreign population profile')
    return a.call('result/completion-population',p)

def revised(a,m,o,record,proposal,memo):
    t,edge,k,q=O.need(o,'feedback/origin',4)
    pop,v,p=DB.checked(record,memo)
    if pop.op!=KIND or pop.args[0] is not t or v is not binding(a,pop,p) or proposal not in p.args[7].args:raise Invalid('population foreign proposal')
    source,alt,lift,label,score=O.need(proposal,'population/proposal',5)
    cp=CT.checked(a,m,q,source,memo)
    rows=cp.args[1].args;needs=edge.args[2].args;pos=len(rows)
    if cp.args[2] is not a.symbol('bounded') or not k.atom<=pos<len(needs) or cp.args[3].args[0] is not needs[pos]:raise Invalid('population origin debt')
    DB.checked(lift,memo)
    if label is a.symbol('exact-checked-debt'):
        if alt is not needs[pos] or lift.args[0] is not alt:raise Invalid('population foreign checked debt')
        return CT.resume(a,m,source,memo)
    if alt.op!='task/return' or alt.args!=(needs[pos],lift.args[0]):raise Invalid('population foreign proof lift')
    return CT.vector_interface(a,m,t,(*needs[:pos],alt,*needs[pos+1:]),rows,memo)
