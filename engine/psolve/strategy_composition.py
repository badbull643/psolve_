"""Checked local strategy names and second-order transport composition.

A name is not a proof or a new mathematical operation. It resolves only
against the already checked, insertion-ordered runtime memo. Compare two
actual canonical transports of an acquired policy, using prior observed
recurrence as a conditional acquisition test. The two original frontier
arms and every later concrete synthesis check remain authoritative.
"""
import hashlib,json
from . import base_objects as O
from .program_kernel import Invalid


class PriceMeter:
    def __init__(self,outer):
        self.outer=outer;self.paid=0
        self.deadline=outer.deadline if outer is not None else float('inf')

    def pay(self,k,n=1):
        if self.outer is not None:self.outer.pay(k,n)
        self.paid+=n


class Memo(dict):
    """Derived index, rebuilt from already independently checked memo rows.

    Only acquired economic frontier policies are currently admitted by the
    caller. Positions are memo-local, not arena slots; canonical content
    commitment prevents rebinding a same-position name to another receipt.
    """
    def __init__(self,enabled=False):
        super().__init__();self.enabled=enabled
        self.names={};self.positions={};self.reports={}

    def register(self,a,r):
        q,v,p=O.need(r,'task/result',3)
        if not self.enabled or q.op!='task/construction-policy' or len(q.args)!=10:return
        if self.get(q) is not r or r in self.reports:raise Invalid('strategy receipt ownership')
        _,_,chosen,why=O.need(p,'evidence/construction-policy',4)
        if why.atom!='checked-prefix-improvement':return
        # Called directly on settlement, or in ordered restoration. No
        # opportunistically warmed cache changes either measured arm.
        pos=len(self)-1
        outer=a.m;frozen=a.frozen_export
        meter=PriceMeter(outer);a.m=meter;a.frozen_export=True
        try:
            direct=a.pack(r);n=len(direct['nodes'])
            a.pay('strategy_reference_commitment',n)
            digest=hashlib.sha256(json.dumps(direct,sort_keys=True,separators=(',',':')).encode()).hexdigest()
            reference=a.call('strategy/receipt-reference',a.atom(pos),a.atom(digest),a.symbol(q.op))
            fallback=a.call('strategy/prefix-step',a.atom(1),q.args[5])
            candidate=a.call('strategy/guarded-composition',reference,chosen,fallback)
            c=len(a.pack(candidate)['nodes'])
        finally:a.m=outer;a.frozen_export=frozen
        # Prior recurrence is observed, not a forecast or a guarantee.
        # One potential lookup per use and the real paid preparation work.
        recurrence=len(q.args[8].args[2].args)
        saving=max(0,n-c-1)
        admitted=recurrence*saving>meter.paid
        arms=p.args[1].args
        # Known arm-local price plus this actual extra composition preparation.
        # Not an estimate of shared downstream work, nor an additive saving.
        purchased=sum(x.args[5].atom for x in arms)
        report=a.call('evidence/strategy-composition',candidate,a.atom(n),a.atom(c),
                      a.atom(meter.paid),a.atom(recurrence),a.atom(admitted),a.atom(purchased),a.atom(purchased+meter.paid))
        self.reports[r]=report
        if admitted:
            self.names[r]=candidate
            self.positions[pos]=(r,candidate)

    def representation(self,r):
        return self.names.get(r,r)


def resolve(a,x,memo):
    if x.op!='strategy/guarded-composition':return x
    name,frontier,incumbent=O.need(x,'strategy/guarded-composition',3)
    pos,digest,kind=O.need(name,'strategy/receipt-reference',3)
    a.pay('strategy_reference_lookup')
    if not isinstance(memo,Memo) or not memo.enabled or type(pos.atom) is not int:
        raise Invalid('strategy reference outside owning runtime')
    item=memo.positions.get(pos.atom)
    if item is None:raise Invalid('unadmitted strategy reference')
    receipt,definition=item
    if definition is not x or memo.get(receipt.args[0]) is not receipt:
        raise Invalid('foreign strategy name or receipt')
    return receipt

def next_prefix(a,composition,current,cap,memo):
    """Apply the learned guarded composition to its actual exhausted prefix.
    The supplied one-position expansion primitive is bound to the original
    independently checked full-frontier incumbent; no candidate is skipped.
    """
    resolve(a,composition,memo)
    _,chosen,fallback=O.need(composition,'strategy/guarded-composition',3)
    step,base=O.need(fallback,'strategy/prefix-step',2)
    if step.atom!=1 or base.op!='strategy/construction-frontier' or base.args[0].atom!=cap or not chosen.args[0].atom<=current<cap:
        raise Invalid('foreign composed fallback')
    a.pay('strategy_prefix_extension')
    return min(cap,current+step.atom)
