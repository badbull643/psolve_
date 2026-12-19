"""General structural call-tree revision under a checked consumer observation.

The coordinates are B child paths and acquired service identities. A blocked
consumer is an empirical event, never a false proposition. No domain semantics
or arithmetic evaluator is used. The caller supplies the typed adapter.
"""
from itertools import combinations
from . import base_objects as O, dependent_build as DB, goal_construction as GD, information_tasks as I
from .program_kernel import Invalid

MAX_REVISIONS=8
MAX_ROUNDS=2
MAX_VARIANTS=4
MAX_STREAMS=48

def leaves(a,m,tree):
    m.pay('revision_tree_path')
    if tree.op=='compose/leaf':return (O.need(tree,tree.op,1)[0],)
    row,children=O.need(tree,'compose/call',2)
    if children.kind!='tuple' or len(children.args)!=len(row.args[2].args):raise Invalid('revision tree shape')
    return tuple(p for c in children.args for p in leaves(a,m,c))

def support_profile(a,m,tree,paths):
    """Reuse observed support/avoidance profiles on the exact call DAG.

    A coordinate is an input path, not a mathematical variable. A cut
    obstructs reproduction of this particular call tree, not its result
    in all representations. Distinct paths remain distinct even if their
    B values are identical.
    """
    if len(paths)>GD.MAX_SEEDS or len(set(paths))!=len(paths):raise Invalid('revision support boundary')
    rows=[]
    def go(t):
        ps=leaves(a,m,t)
        if len(set(ps))!=len(ps) or not set(ps)<=set(paths):raise Invalid('revision source support')
        needed=sum(1<<paths.index(p) for p in ps)
        bits=0
        for mask in range(1<<len(paths)):
            m.pay('revision_support_scenario')
            if mask&needed==needed:bits|=1<<mask
        rows.append(I.goal_profile(a,m,t,paths,bits))
        if t.op=='compose/call':
            for c in t.args[1].args:go(c)
    go(tree)
    return a.seq(*rows)

def variants(a,m,d,typ,profile=None):
    """A different source representation must be a typed descendant or
    a proper subset of the old support. No new data and no path invented
    outside the admitted source. Preserve the source and grammar.
    """
    g,seeds,grammar,out=GD.parts(a,m,d);result=[d]
    def add(rows):
        if not 2<=len(rows)<=GD.MAX_SEEDS or len({r.args[0] for r in rows})!=len(rows):return
        candidate=a.call('goal/demand',g,a.seq(*rows),a.seq(*grammar),out)
        if candidate not in result:result.append(candidate)
    # An observed minimal collective cut identifies an exact source path
    # whose removal changes reproduction of the old call tree. Explore
    # alternate representations at these coordinates before unrelated ones.
    cuts=() if profile is None else tuple(p for f in profile.args[0].args[3].args for p in f.args)
    order=sorted(range(len(seeds)),key=lambda i:seeds[i].args[0] not in cuts)
    for i in order:
        row=seeds[i];path,ty=row.args;obj=GD.at(g,tuple(x.atom for x in path.args))
        fresh=[]
        for n,child in enumerate(obj.children):
            m.pay('revision_source_child')
            try:DB.typecheck(a,m,typ,child,{})
            except Invalid:continue
            fresh.append(a.call('goal/source',a.seq(*path.args,a.atom(n)),ty))
        if fresh:
            add((*seeds[:i],*fresh,*seeds[i+1:]))
        if len(result)>=MAX_VARIANTS:return tuple(result)
    if len(seeds)>2:
        for i in order:
            add((*seeds[:i],*seeds[i+1:]))
            if len(result)>=MAX_VARIANTS:break
    return tuple(result)

def streams(a,m,paths,callables,trees):
    """Distinct recursive interface partitions are given a first opportunity.

    Each stream fixes an acquired root callable and an ordered proper
    partition; children are independently constructed recursive calls.
    """
    for row in callables.args:
        n=len(row.args[2].args)
        if not 2<=n<=len(paths):continue
        for cuts in combinations(range(1,len(paths)),n-1):
            bounds=(0,*cuts,len(paths))
            def branch(row=row,bounds=bounds,n=n):
                def go(i,prefix):
                    m.pay('revision_partition')
                    if i==n:
                        yield a.call('compose/call',row,a.seq(*prefix));return
                    for c in trees(a,m,paths[bounds[i]:bounds[i+1]],callables.args):
                        yield from go(i+1,(*prefix,c))
                yield from go(0,())
            yield branch()

def candidates(a,m,d,parent,callables,typ,trees,compile_tree,limit=MAX_REVISIONS,profile=None):
    """Diversify call association and representational support, rather than
    walking the failed flat cursor. Each result is independently compiled
    into an ordinary typed service; no proof payload is inferred.
    """
    if not 1<=limit<=MAX_REVISIONS:raise Invalid('revision candidate cap')
    old_tree=parent.args[0];old_code=parent.args[2]
    old_paths=leaves(a,m,old_tree);old_root=old_tree.args[0]
    # Compare exact support and recursive interfaces, never operation names.
    # Re-use the actual leaf order of the observed route first.
    if profile is None:profile=support_profile(a,m,old_tree,tuple(x.args[0] for x in d.args[1].args))
    support=profile.args[0].args[2].args
    if len(support)!=1 or set(support[0].args)!=set(old_paths):raise Invalid('revision observed collective support')
    ds=variants(a,m,d,typ,profile);groups=[]
    for v in ds:
        _,rows,_,_=GD.parts(a,m,v);ps=tuple(x.args[0] for x in rows)
        ordered=tuple(p for p in old_paths if p in ps)+tuple(p for p in ps if p not in old_paths)
        for order in dict.fromkeys((ordered,tuple(reversed(ordered)))):
            it=tuple(streams(a,m,order,callables,trees))[:MAX_STREAMS]
            if it:groups.append((v,it))
    # Exact root-service identity and partition are separate coordinates.
    # Try each alternative recursive interface on the old collective
    # support before flooding the bounded agenda with smaller supports.
    pools=[]
    for v,it in groups:
        buckets={}
        for stream in it:
            for tree in stream:
                m.pay('revision_interface_try')
                try:p=compile_tree(v,tree)
                except Invalid:continue
                if p.args[2] is old_code:continue
                buckets.setdefault(tree.args[0],[]).append(p);break
        roots=sorted(buckets,key=lambda row:row is old_root)
        bucket=[]
        for i in range(MAX_STREAMS):
            for row in roots:
                if i<len(buckets[row]):bucket.append(buckets[row][i])
        pools.append((v,bucket))
    same=[(v,pool) for v,pool in pools if v is d]
    other=[(v,pool) for v,pool in pools if v is not d]
    def weave(rs):
        for i in range(MAX_STREAMS):
            for v,pool in rs:
                if i<len(pool):yield v,pool[i]
    # A bounded full-support exploration and a bounded altered-support
    # exploration both get opportunities. This is independent of data values.
    seen={old_code};out=[]
    def consume(it,cap):
        for v,p in it:
            if p.args[2] in seen:continue
            seen.add(p.args[2]);out.append(a.call('compose/revision-candidate',v,p))
            if len(out)>=cap:break
    full=weave(same);changed=weave(other)
    consume(full,max(1,limit-2))
    if len(out)<limit:consume(changed,limit)
    if len(out)<limit:consume(full,limit)
    return a.seq(*out)
