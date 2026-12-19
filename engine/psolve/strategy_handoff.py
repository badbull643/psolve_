"""Demand-driven structural self-application at live continuation boundaries.

A worklet that already owns an ordinary B dependency can ask its own grammar
to construct an executable projection of that dependency from its actual
continuation. No task value, proof, or mathematical method is inferred by
the projection. The original request is dispatched only after exact binding;
bounded optional construction failures retain the original route.
"""
from . import base_objects as O, construction as GC, dependent_build as DB
from . import operation_algebra as A
from .program_kernel import Invalid

# General structural observation interface rather than an engine-role or
# mathematical-domain dispatch table. The live handoff uses "separate";
# other observations can be built through the same demand constructor.
def observation_demand(a,anchor,code,operands):
    if code not in A.SPECS or code in A.DIRECT:raise Invalid('not a structural observation')
    kinds=A.SPECS[code][1]
    if len(kinds)!=len(operands):raise Invalid('structural observation input arity')
    pattern=a.call('synth/observes',a.symbol(code),a.seq(*(a.call('synth/source',a.atom(i+1)) for i in range(len(kinds)))))
    return GC.request(a,anchor,tuple(A.typ(a,k) for k in kinds),operands,pattern)

def is_projection(t):
    if t.op!='task/synthesize' or len(t.args)!=4:return False
    pattern=t.args[3]
    return pattern.op=='synth/observes' and pattern.args[0].atom=='separate' and len(t.args[2].args)==2

# Do not reflexively reflect the grammar's internal proof of its own
# projection. Ordinary dependency production remains unchanged, including
# proof producers and the existing independent meta-trial coordinators.
def eligible(j,t):
    return j.kind not in ('synthesis','strategy-node','strategy-request','policy-trial','portfolio-trial','construction-policy') and t.op not in ('task/fuse',) and not is_projection(j.task)

MAX_NODES=48
MAX_DEPTH=3

def locate(a,state,t):
    """Bounded traversal of the actual continuation's B storage edges."""
    queue=[(state,0)];seen=set();cursor=0
    while cursor<len(queue) and cursor<MAX_NODES:
        x,depth=queue[cursor];cursor+=1
        a.pay('handoff_source_visit')
        if x in seen:continue
        seen.add(x)
        for i,y in enumerate(x.children):
            a.pay('handoff_source_edge')
            if y is t:return x,a.atom(i)
            if depth<MAX_DEPTH and len(queue)<MAX_NODES and y.children:
                queue.append((y,depth+1))
    return None

def demand(a,j,t,anchor):
    if not eligible(j,t):return None
    found=locate(a,j.state,t)
    if found is None:return None
    return observation_demand(a,anchor,'separate',found)

def checked(a,q,r,memo,expected):
    if memo.get(q) is not r or DB.checked(r,memo)[0] is not q:raise Invalid('unowned handoff synthesis')
    definition,receipt=O.need(r.args[1],'result/synthesis',2)
    if DB.checked(receipt,memo)[0] is not GC.invocation(a,q,definition):raise Invalid('foreign handoff invocation')
    observation,=O.need(receipt.args[1],'result/checked-service',1)
    if observation.args[1] is not q.args[2]:raise Invalid('foreign handoff operands')
    value=A.checked_observation(a,observation,'separate',memo)
    if value is not expected:raise Invalid('handoff changed actual continuation')
    return value,definition

def route(a,q,tasks):
    """Select a checked name from actual prior acquisition, never a program literal.

    Existing in-flight/checked synthesis has precedence, so an unrelated
    newly settled origin cannot rebind a currently suspended worklet.
    """
    if q is None or q in tasks.memo or tasks.is_active(q) or q in tasks.unresolved:return q,None
    for record in tasks.construction_index['task/synthesize']:
        a.pay('handoff_name_scan')
        prior=record.args[0]
        if not is_projection(prior) or prior.args[1] is not q.args[1] or prior.args[3] is not q.args[3]:continue
        d=O.need(record.args[1],'result/synthesis',2)[0]
        name=a.call('synth/checked-task-name',prior,d)
        A.from_origin(a,name,tasks.memo)
        return GC.invocation(a,q,d),name
    return q,None

def checked_reuse(a,q,invocation,r,name,memo,expected):
    descriptor=A.from_origin(a,name,memo);d=descriptor.args[3]
    if invocation is not GC.invocation(a,q,d) or DB.checked(r,memo)[0] is not invocation:
        raise Invalid('foreign strategy name invocation')
    observation,=O.need(r.args[1],'result/checked-service',1)
    GC.matches(a,q,observation,memo)
    value=A.checked_observation(a,observation,'separate',memo)
    if value is not expected:raise Invalid('reused handoff changed actual continuation')
    return value,d
