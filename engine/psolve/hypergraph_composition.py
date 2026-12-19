"""CP58: bounded typed closure over incidence programs.

The grammar and structural ranking are supplied, not a pair-of-regions AST.
No goal/witness/literal arithmetic is inspected. Exact local receipts determine
set support and numeric alternatives; consumed source subtrees provide positive
ownership evidence and their observed (declared runtime) prices. All target
programs, including inherited subtrees, are re-evaluated on the target graph.
"""
from fractions import Fraction
from heapq import heappush,heappop
from . import hypergraph_programs as GP,hypergraph_interfaces as HI
from .program_kernel import Invalid

SET_CAP=18
SET_ATTEMPTS=96
SCALAR_CAP=64
FOLD_CAP=26
PAIR_CAP=600
SCALAR_ATTEMPTS=72
EXTRA_REGIONS=4
PORT_CAP=24
SOURCE_CAP=32

def children(p):
    if p.op=='gp/bind':return (p.args[2],)
    if p.op=='gp/invoke':return (p.args[0].args[1],)
    if p.op=='gp/fold':return (p.args[1],)
    if p.op in ('gp/set','gp/scalar'):return p.args[1:]
    return ()

def nodes(p):
    yield p
    for q in children(p):yield from nodes(q)

class Quote:
    """Canonical observed direct work; every charge still reaches the ledger.
    B transport/cache prices depend on history and must not affect a portable
    structural receipt. Count evaluator and elementary steps for ranking.
    """
    def __init__(self,m):self.m=m;self.paid=0
    def pay(self,k,n=1):
        self.m.pay(k,n)
        if k.startswith(('gp_','hc_','pi_')) or k=='elementary_step':self.paid+=n

def measured_runner(a,m,hg):
    """Meter actual evaluator work even when memoized; no unpaid trial."""
    meter=Quote(m);old=a.m;a.m=meter
    try:measure,run=GP.evaluator(a,meter,hg,True)
    finally:a.m=old
    def evaluate(p):
        before=meter.paid;old=a.m;a.m=meter
        try:
            try:return run(p),meter.paid-before
            except Invalid:return None,meter.paid-before
        finally:a.m=old
    def receipt(p):
        old=a.m;a.m=meter
        try:return measure(GP.wrap(a,p))
        finally:a.m=old
    return evaluate,receipt

def learned(a,m,cat):
    """Re-price checked source subtrees, count distinct consumed origins.
    Prices are observed direct evaluator work, not promises of target savings.
    """
    from . import construction_learning as CL,occurrence_interfaces as OI
    _,entries=CL.catalogue_parts(cat);history={}
    for e in entries:
        m.pay('gc_source_scan')
        if e.op!='definition/choice-origin-occurrence':continue
        receipt=e.args[3].args[1];f=receipt.args[1]
        if len(f.args)!=10:continue
        run,_=measured_runner(a,m,f.args[4]);seen=set()
        for leaf in OI.leaves(a,receipt.args[3].args[0]):
            if leaf.op!='choice/hyper-program':continue
            for p in nodes(leaf.args[0]):
                m.pay('gc_source_node')
                if p in seen:continue
                seen.add(p)
                if len(history)>=SOURCE_CAP and p not in history:continue
                r,price=run(p)
                if r is None:raise Invalid('gc source subtree invalid')
                es,paid=history.setdefault(p,([],0))
                es.append(e);history[p]=(es,paid+price)
    # Positive evidence per measured price. Tie by acquisition order.
    return tuple(a.call('gc/owned-subprogram',p,a.seq(*owners),a.atom(paid))
                 for p,(owners,paid) in sorted(history.items(),key=lambda kv:(Fraction(kv[1][1],len(kv[1][0])),-len(kv[1][0]))))

def synthesize(a,m,hg,cat,learning,profile=2,acquired=()):
    set_cap,fold_cap,pair_cap,attempt_cap,port_cap,extra_regions=(14,16,200,32,12,0) if profile==1 else (SET_CAP,FOLD_CAP,PAIR_CAP,SCALAR_ATTEMPTS,PORT_CAP,EXTRA_REGIONS)
    run,receipt=measured_runner(a,m,hg)
    inc,regions=GP.seeds(a,m,hg);heads=HI.reducers(a)
    owned=learned(a,m,cat) if learning else ();prior={r.args[0]:r for r in owned}
    sets=[];scalars=[];setkeys=set();scalarkeys=set();seen=set()
    offers=[];selected=set();offer_rows=[];stats={k:0 for k in ('set_trials','scalar_trials','failed_trials','evaluation_quote','duplicate_results','pair_trials','owned_bindings')}
    # Each row's support is the exact set of occurrence vertices read.
    # For scalar joins this is the union of its dependency supports.
    def evaluate(p):
        if p in seen:return None
        seen.add(p);r,price=run(p)
        kind='set_trials' if p.op in ('gp/set','gp/incident','gp/reach') or p.op=='gp/invoke' and p.args[0].args[2].atom=='set' else 'scalar_trials'
        stats[kind]+=1;stats['evaluation_quote']+=price
        if r is None:stats['failed_trials']+=1;return None
        if r.args[1].kind=='tuple':
            v=frozenset(r.args[1].args);key=v
            if not v or key in setkeys:stats['duplicate_results']+=1;return None
            if len(sets)>=set_cap:return None
            setkeys.add(key);row=(p,r,v,price);sets.append(row)
        else:
            def support(q):
                m.pay('gc_support_node')
                if q.args[1].kind=='tuple':return frozenset(q.args[1].args)
                return frozenset().union(*(support(c) for c in q.args[2].args))
            v=support(r);key=(v,r.args[1])
            if key in scalarkeys:stats['duplicate_results']+=1;return None
            if len(scalars)>=SCALAR_CAP:return None
            scalarkeys.add(key);row=(p,r,v,price);scalars.append(row)
        return row
    def offer(row):
        if row is None or len(offers)>=port_cap:return
        p,r,vs,price=row
        if p in selected:return
        try:rec=receipt(p)
        except Invalid:return
        selected.add(p);offers.append(rec);offer_rows.append((price,len(vs)))
    # Whole programs with actual checked consumption retain a first opportunity.
    # Subprograms also compete as ordinary operands, even when their parent
    # cannot bind. No whole recipe or source numeric value is copied.
    for code,_ in GP.sources(a,m,cat):
        row=evaluate(code.args[0])
        if row:stats['owned_bindings']+=1;offer(row)
    if acquired:
        from . import hypergraph_capabilities as HC
        for x in acquired:
            p=HC.invocation(a,x);row=evaluate(p)
            if row:
                stats['owned_bindings']+=1
                if row[1].args[1].kind!='tuple':offer(row)
    for p in (*inc,*regions):evaluate(p)
    for x in owned:
        p=x.args[0];row=evaluate(p)
        if row:stats['owned_bindings']+=1
    # All exact occurrence anchors are legitimate, but only a bounded
    # deterministic breadth-first set of nested regions enters the closure.
    paths=sorted((v.args[0] for v in hg.args[1].args if len(v.args[0].args)>2),
                 key=lambda path:(len(path.args),tuple(x.atom for x in path.args)))
    extra=0
    for path in paths:
        if extra>=extra_regions:break
        p=a.call('gp/reach',path)
        if p in seen:continue
        evaluate(p);extra+=1
    seed_edges={frozenset(e.args[2].args) for e in hg.args[2].args}
    # Typed set closure: all set heads and both operand orders; newly
    # constructed sets enter the same pool. Depth is enforced by evaluator.
    set_pairs=set();attempts=0
    while len(sets)<set_cap and attempts<SET_ATTEMPTS:
        added=False
        for i,l in enumerate(tuple(sets)):
            for j,r in enumerate(tuple(sets)):
                if l[0] is r[0] or (l[0],r[0]) in set_pairs:continue
                set_pairs.add((l[0],r[0]));added=True
                for h in GP.SET_HEADS:
                    m.pay('gc_set_proposal');attempts+=1
                    evaluate(GP.join(a,h,l[0],r[0]))
                    if len(sets)>=set_cap or attempts>=SET_ATTEMPTS:break
                if len(sets)>=set_cap or attempts>=SET_ATTEMPTS:break
            if len(sets)>=set_cap or attempts>=SET_ATTEMPTS:break
        if not added:break
    # Any set is eligible for any numeric fold. Enumerate cost-independent
    # first representations, then preserve diversity by exact (support,
    # evaluated value) on this graph. This is not cross-graph equivalence.
    direct=[]
    for h in heads:
        for row in sets:
            m.pay('gc_fold_proposal')
            found=evaluate(GP.fold(a,h,row[0]))
            if found:direct.append(found)
            if len(scalars)>=fold_cap:break
        if len(scalars)>=fold_cap:break
    # Numeric binary composition is generic over ALL scalar nodes. A
    # supplied structural heuristic favours disjoint dependencies covering
    # an actual hyperedge; no check of equation head, operand role, value
    # difference, or witness. Cost and actual ownership break ties.
    def rank(l,r):
        m.pay('gc_pair_rank')
        union=l[2]|r[2];partition=not l[2]&r[2] and union in seed_edges
        support_evidence=sum(len(prior[x[0]].args[1].args) for x in (l,r) if x[0] in prior)
        quote=l[3]+r[3]
        return (not partition,-len(union) if partition else 0,Fraction(quote,1+support_evidence))
    initial=[];new=[];enqueued=set()
    def enqueue(queue,i,j):
        if i>=j or (i,j) in enqueued or len(enqueued)>=pair_cap:return
        enqueued.add((i,j));stats['pair_trials']+=1
        heappush(queue,(rank(scalars[i],scalars[j]),i,j))
    for i in range(len(scalars)):
        for j in range(i+1,len(scalars)):enqueue(initial,i,j)
    # Every newly produced scalar enables the same binary productions with
    # all previously produced scalars. A fair queue alternates initial and
    # newly enabled pairs, ranked by the same generic structural quote.
    di=0;attempts=0;turn=0
    while (initial or new) and len(offers)<port_cap and attempts<attempt_cap:
        queue=(initial if turn%2==0 else new)
        if not queue:queue=new if initial is queue else initial
        turn+=1;_,i,j=heappop(queue);l,r=scalars[i],scalars[j]
        if di<min(len(direct),8):offer(direct[di]);di+=1
        for h in heads:
            for x,y in ((l,r),(r,l)):
                if len(offers)>=port_cap or attempts>=attempt_cap:break
                m.pay('gc_scalar_proposal');attempts+=1
                p=GP.combine(a,h,x[0],y[0]);old=len(scalars)
                row=evaluate(p)
                if row:
                    offer(row)
                    if profile!=1:
                        for k in range(old):enqueue(new,k,old)
            if len(offers)>=port_cap or attempts>=attempt_cap:break
    for row in direct:
        if len(offers)>=port_cap:break
        offer(row)
    # Exact admitted programs, source owners and total measured trial debt
    # are retained; proof search independently checks every consumed value.
    trace=a.call('gc/closure',a.seq(*owned),
                 a.seq(*(a.call('gc/stat',a.symbol(k),a.atom(v)) for k,v in stats.items())),
                 a.seq(*(a.call('gc/selected',r.args[0],a.atom(i),a.atom(offer_rows[i][0]),a.atom(offer_rows[i][1])) for i,r in enumerate(offers))),a.atom(learning))
    return tuple(offers),trace
