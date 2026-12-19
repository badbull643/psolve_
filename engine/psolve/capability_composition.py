"""CP61: competing named compositions and use-based capability selection.

A hypothesis is an exact portable call to a new typed composition of admitted
names. Successful binding is not a proof; only a consumed checked root
origin can promote a new composite to the inherited acquisition pool.
"""
from fractions import Fraction
from . import hypergraph_capabilities as HC,hypergraph_programs as GP
from . import hypergraph_composition as GC,hypergraph_interfaces as HI
from .program_kernel import Invalid

BASE_CANDIDATE_CAP=32
COMPOSE_ATTEMPTS=24
COMPOSE_PORTS=8

def calls(p):
    return tuple(dict.fromkeys(q.args[0] for q in GC.nodes(p) if q.op=='gp/invoke'))

def selection(a,m,cat):
    from . import construction_learning as CL,occurrence_interfaces as OI
    # CP60 recurrent proper subtrees remain eligible. The new evidence
    # path also retains a composed name after actual checked consumption.
    eligible={x.args[0]:(list(x.args[1].args),x.args[2].atom) for x in HC.acquire(a,m,cat,BASE_CANDIDATE_CAP)}
    _,entries=CL.catalogue_parts(cat)
    offered={};refused={};consumed={}
    for e in entries:
        m.pay('hc_select_origin')
        if e.op!='definition/choice-origin-occurrence':continue
        receipt=e.args[3].args[1];f=receipt.args[1]
        if len(f.args)!=11:continue
        selected={x.args[0]:x.args[2].atom for x in f.args[9].args[2].args}
        used=set();present=set();failed=set()
        for leaf in OI.leaves(a,receipt.args[3].args[0]):
            if leaf.op!='choice/hyper-program':continue
            for d in calls(leaf.args[0]):
                m.pay('hc_select_use')
                if d in used:continue
                used.add(d);owners,price=eligible.setdefault(d,([],0))
                if e not in owners:owners.append(e);eligible[d]=(owners,price+selected[leaf])
        for measure in f.args[6].args:
            for d in calls(measure.args[0].args[0]):
                m.pay('hc_select_offer');present.add(d)
        if len(f.args[10].args)>=4:
            for row in f.args[10].args[3].args[1].args:
                m.pay('hc_select_trial')
                if row.args[1].atom=='binding-refused':failed.add(row.args[0])
        for d in used:consumed[d]=consumed.get(d,0)+1
        for d in present:offered[d]=offered.get(d,0)+1
        for d in failed:refused[d]=refused.get(d,0)+1
    ranked=[]
    for d,(owners,price) in eligible.items():
        m.pay('hc_select_rank')
        uses=consumed.get(d,0);seen=offered.get(d,0);fails=refused.get(d,0)
        # All eligible have positive checked ownership. Non-use is censored,
        # not a refutation. Prefer repeatedly consumed names at low observed
        # source price; actual binding refusals reduce selection priority.
        score=Fraction(price*(1+fails),len(owners)*(1+len(owners)+uses))
        ranked.append((score,-uses,-len(owners),d,owners,price,uses,seen,fails))
    ranked.sort(key=lambda row:row[:3])
    acquired=[];profiles=[]
    for rank,(_,_,_,d,owners,price,uses,seen,fails) in enumerate(ranked):
        row=a.call('hc/acquired',d,a.seq(*owners),a.atom(price))
        profiles.append(a.call('hc/profile',d,a.seq(*owners),a.atom(price),a.atom(uses),a.atom(seen),a.atom(fails),a.atom(rank<HC.CAP)))
        if rank<HC.CAP:acquired.append(row)
    return tuple(acquired),tuple(profiles)

def proposals(a,acquired):
    """Generic typed joins and folds, not a hand-selected arithmetic head."""
    nums=[HC.invocation(a,x) for x in acquired if x.args[0].args[2].atom=='numeric']
    sets=[HC.invocation(a,x) for x in acquired if x.args[0].args[2].atom=='set']
    heads=HI.reducers(a)
    def pairs():
        for i,x in enumerate(nums):
            for y in nums[i+1:]:
                for h in heads:
                    yield GP.combine(a,h,x,y);yield GP.combine(a,h,y,x)
        for x in nums:
            for h in heads:yield GP.combine(a,h,x,x)
    def folds():
        for x in sets:
            for h in heads:yield GP.fold(a,h,x)
    def joined():
        for i,x in enumerate(sets):
            for y in sets[i+1:]:
                for op in GP.SET_HEADS:
                    for h in heads:
                        yield GP.fold(a,h,GP.join(a,op,x,y))
                        yield GP.fold(a,h,GP.join(a,op,y,x))
    streams=[iter(pairs()),iter(folds()),iter(joined())]
    while streams:
        more=[]
        for g in streams:
            try:p=next(g)
            except StopIteration:continue
            more.append(g);yield p
        streams=more

def compose(a,m,hg,cat,acquired):
    from . import hypergraph_economics as EC
    if not acquired:return (),a.call('gc/closure',a.seq(),a.seq(),a.seq(),a.atom(False)),()
    seen=set();expanded={HC.expand(a,m,x.args[0].args[0]) for x in EC.source_rows(a,m,cat)}
    expanded.update(HC.expand(a,m,x.args[0].args[1]) for x in acquired)
    run,receipt=GC.measured_runner(a,m,hg);out=[];rows=[];trials=[];values=set();quote=0;failed=0;dups=0
    def support(v):
        m.pay('hc_compose_support')
        if v.args[1].kind=='tuple':return frozenset(v.args[1].args)
        return frozenset().union(*(support(c) for c in v.args[2].args))
    for i,p in enumerate(proposals(a,acquired)):
        if i>=COMPOSE_ATTEMPTS or len(out)>=COMPOSE_PORTS:break
        m.pay('hc_compose_proposal')
        if p in seen:continue
        seen.add(p)
        try:d=HC.definition(a,m,p)
        except Invalid:continue
        plain=HC.expand(a,m,p)
        if plain in expanded:
            trials.append(a.call('hc/trial',d,a.symbol('known-structure'),a.atom(0),a.atom(None)));dups+=1;continue
        expanded.add(plain);call=a.call('gp/invoke',d)
        r,price=run(call);quote+=price
        if r is None:
            failed+=1;trials.append(a.call('hc/trial',d,a.symbol('binding-refused'),a.atom(price),a.atom(None)));continue
        try:rec=receipt(call)
        except Invalid:
            failed+=1;trials.append(a.call('hc/trial',d,a.symbol('binding-refused'),a.atom(price),a.atom(None)));continue
        vs=support(r);key=(r.args[1],vs)
        if key in values:
            dups+=1;trials.append(a.call('hc/trial',d,a.symbol('same-target-result'),a.atom(price),rec));continue
        values.add(key);out.append(rec)
        rows.append(a.call('gc/selected',rec.args[0],a.atom(len(out)-1),a.atom(price),a.atom(len(vs))))
        trials.append(a.call('hc/trial',d,a.symbol('offered'),a.atom(price),rec))
    stats=(('set_trials',0),('scalar_trials',len(seen)),('failed_trials',failed),('evaluation_quote',quote),('duplicate_results',dups),('pair_trials',0),('owned_bindings',len(out)))
    return tuple(out),a.call('gc/closure',a.seq(),a.seq(*(a.call('gc/stat',a.symbol(k),a.atom(v)) for k,v in stats)),a.seq(*rows),a.atom(False)),tuple(trials)
