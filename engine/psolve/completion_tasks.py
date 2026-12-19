"""CP42 general resumable typed task interfaces.

Reuse the existing dependent service register language. A progress
receipt reports actual checked children and a remaining open request,
or an independently dispatched and checked full service result. It is
never a proof of the anchor and never a negative proof of a bounded debt.
"""
from . import base_objects as O, dependent_build as DB, scoped_proof as C
from .program_kernel import Invalid

KIND='task/complete'

def request(a,plan,rows=()):
    anchor=O.need(plan,'task/service',3)[0]
    return a.call(KIND,anchor,plan,a.seq(*rows))

def parts(a,m,t,memo):
    anchor,plan,prefix=O.need(t,KIND,3)
    if O.need(plan,'task/service',3)[0] is not anchor or prefix.kind!='tuple':
        raise Invalid('completion interface anchor or prefix')
    DB.prefix(a,m,plan,prefix.args,memo)
    return anchor,plan,prefix

def next_request(a,m,t,rows,memo):
    _,plan,prefix=parts(a,m,t,memo)
    if tuple(rows[:len(prefix.args)])!=prefix.args:raise Invalid('completion lost source prefix')
    q=DB.next_request(a,m,plan,rows,memo)
    return plan if q is None else q

def certificate(a,m,t,rows,memo,record=None,debt=None,reason=None,unresolved=None):
    _,plan,_=parts(a,m,t,memo)
    q=next_request(a,m,t,rows,memo)
    if record is not None:
        if debt is not None or reason is not None or q is not plan:
            raise Invalid('completion not at full return')
        bound,v,p=DB.checked(record,memo)
        if bound is not plan or v is not DB.binding(a,m,plan,p,memo) or p.args[1].args!=rows:
            raise Invalid('foreign completed interface result')
        return a.call('evidence/task-completion',t,a.seq(*rows),a.symbol('complete'),record)
    if debt is not q or reason is None or reason.kind!='atom' or type(reason.atom) is not str or not reason.atom:
        raise Invalid('completion unbound outstanding task')
    if unresolved is not None and (unresolved.get(debt) is not reason or debt in memo):
        raise Invalid('completion requires actual bounded outcome')
    return a.call('evidence/task-completion',t,a.seq(*rows),a.symbol('bounded'),a.call('completion/debt',debt,reason))

def result(a,t,p):
    bound,rows,status,out=O.need(p,'evidence/task-completion',4)
    if bound is not t:raise Invalid('foreign completion result')
    return a.call('result/task-progress',p)

def binding(a,m,t,p,memo):
    bound,rows,status,out=O.need(p,'evidence/task-completion',4)
    if bound is not t or rows.kind!='tuple':raise Invalid('completion result shape')
    if status is a.symbol('complete'):expected=certificate(a,m,t,rows.args,memo,record=out)
    elif status is a.symbol('bounded'):
        q,reason=O.need(out,'completion/debt',2)
        # Historical label is not proof of falsity; a later check may
        # settle the debt. Live settlement independently checks unresolved.
        expected=certificate(a,m,t,rows.args,memo,debt=q,reason=reason)
    else:raise Invalid('completion result status')
    if expected is not p:raise Invalid('completion checkpoint mismatch')
    return result(a,t,p)

def checked(a,m,t,r,memo):
    bound,v,p=DB.checked(r,memo)
    if bound is not t or v is not binding(a,m,t,p,memo):raise Invalid('foreign completion receipt')
    return p

def resume(a,m,r,memo):
    """A fresh interface needs an actual newly checked child.

    No decrementing cursors or speculative repeated retry. If the final
    service itself was bounded, use its independently checked receipt
    directly when it later exists, rather than making an identical task.
    """
    t,_,_=DB.checked(r,memo);p=checked(a,m,t,r,memo)
    if p.args[2] is not a.symbol('bounded'):raise Invalid('completed interface has no outstanding task')
    q,_=O.need(p.args[3],'completion/debt',2);plan=t.args[1]
    next_record=memo.get(q)
    if next_record is None or q is plan:raise Invalid('completion has no fresh checked dependency')
    r2=request(a,plan,(*p.args[1].args,next_record))
    parts(a,m,r2,memo)
    if r2 is t:raise Invalid('completion did not advance')
    return r2

def proof_interface(a,m,t,edge,k,memo):
    """Adapter from an actual admitted inference edge to the SAME service
    language used by heterogeneous data tasks. No new proof or rule.
    Exact scoped task descriptors are inputs, not literal solution values.
    """
    rule,payload,needs=O.need(edge,'agenda/edge',3)
    if not 1<=k<len(needs.args)<=DB.MAX_STEPS or C.checked_premises(a,m,t,rule.atom,payload.args)!=needs.args:raise Invalid('completion proof interface edge')
    if any(q not in memo for q in needs.args[:k]):raise Invalid('completion proof interface unchecked prefix')
    return vector_interface(a,m,t,needs.args,tuple(memo[r] for r in needs.args[:k]),memo)

def vector_interface(a,m,anchor,requests,prefix,memo):
    """Ordinary executable request vector, with an exact checked prefix."""
    if not 1<=len(requests)<=DB.MAX_STEPS:raise Invalid('completion vector size')
    ty=a.call('type/task-request');receipt=a.call('type/receipt')
    body=tuple(a.call('build/input',a.atom(i)) for i in range(len(requests)))
    out=a.call('build/tuple',a.seq(*(a.call('build/ref',a.atom(i)) for i in range(len(requests)))))
    definition=DB.service_definition(a,(ty,)*len(body),body,out,a.call('type/tuple',a.seq(*(receipt for _ in body))))
    plan=DB.service_task(a,anchor,definition,requests)
    q=request(a,plan,prefix);parts(a,m,q,memo);return q
