"""Observed prices for structural construction strategy acquisition.

Prices originate in ordinary full incumbent planner executions, not in
mathematical evaluation or a supplied model of a mathematical problem.
Only successful owned synthesis receipts enter the gate. The prior count
is evidence of past recurrence, not a prediction or a purchase guarantee.
"""
from . import base_objects as O, construction as GC
from .program_kernel import Invalid

MAX_OBSERVATIONS=64


class PriceMeter:
    """Cache-neutral local observation forwarding every paid unit unchanged."""
    def __init__(self,outer):
        self.outer=outer;self.paid=0
        self.deadline=outer.deadline if outer is not None else float('inf')
    def pay(self,k,n=1):
        if self.outer is not None:self.outer.pay(k,n)
        self.paid+=n


def measure(a,t,memo,cut):
    previous=a.m
    try:export=a.frozen_export
    except AttributeError:export=False
    pm=PriceMeter(previous);prices=[]
    def observe(n):
        # Arena.seq costs one B node plus its child count. This is the
        # exact return-vector construction charge at this early exit.
        pm.pay('construction_price_observation')
        prices.append(pm.paid+n+1)
    a.m=pm;a.frozen_export=True
    try:
        origins,defs=GC.plan(a,t,memo,cut,observe=observe)
    finally:a.m=previous;a.frozen_export=export
    # Every observation was paid. Prefix price includes the measurements
    # through that position; a later replay must reproduce all values.
    price=a.call('evidence/construction-price',t,a.atom(cut),origins,defs,
                 a.seq(*(a.atom(x) for x in prices)),a.atom(pm.paid))
    return origins,defs,price


def price_parts(a,t,cut,origins,defs,price):
    task,c,o,d,prices,total=O.need(price,'evidence/construction-price',6)
    if (task,c,o,d)!=(t,cut,origins,defs) or prices.kind!='tuple' or len(prices.args)!=len(defs.args):
        raise Invalid('construction price binding')
    a.pay('construction_price_binding',1+len(prices.args))
    if type(total.atom) is not int or total.atom<0 or any(type(v.atom) is not int or not 0<v.atom<=total.atom for v in prices.args):
        raise Invalid('construction price range')
    if any(x.atom>=y.atom for x,y in zip(prices.args,prices.args[1:])):
        raise Invalid('construction price order')
    return prices.args,total.atom


def quote(a,t,rows,n,previous=None):
    """Derive a conservative recurrence gate from exact owned prefix rows.

    The quote uses a lower observed saving and an upper observed total
    incumbent/prefix cost, with an explicit supplied coordination reserve.
    Every eligible sample covers the proposed prefix and is distinct.
    No past work is counted as recovered acquisition cost.
    """
    eligible=[];seen=set()
    for r in rows:
        a.pay('construction_economic_scan')
        q,v,p=O.need(r,'task/result',3)
        if q.op!='task/synthesize' or q is t or q.args[1] is not t.args[1] or q.args[3] is not t.args[3]:continue
        inputs=(q.args[0],q.args[2])
        if inputs==(t.args[0],t.args[2]) or inputs in seen:continue
        seen.add(inputs)
        _,s,_=O.need(p,'evidence/synthesis',3)
        if s.op!='worklet/synthesis-priced' or s.args[3].atom>=n or len(s.args[2].args)<=n:continue
        prices,total=price_parts(a,q,*s.args[:3],s.args[5])
        # Remove the explicit paid observer count from the trace price;
        # the actual CP28 arms are independently metered without it.
        prefix=prices[n-1].atom-n
        total-=len(prices) # remove the paid observer itself from the quote
        if prefix>=total:continue
        eligible.append((r,total,prefix,total-prefix))
    eligible=eligible[-MAX_OBSERVATIONS:]
    a.pay('construction_quote_aggregate',1+len(eligible))
    if eligible:
        saving=min(row[3] for row in eligible)
        full=max(row[1] for row in eligible);short=max(row[2] for row in eligible)
        # Supplied structural risk reserve, not an empirical upper bound.
        reserve=(full+1)//2;estimate=full+short+reserve
        if previous is not None:
            prior=previous.args[2].args[1].args
            estimate=max(estimate,sum(row.args[5].atom for row in prior)+reserve)
        need=(estimate+saving-1)//saving
    else:saving=estimate=need=0
    # Keep exact request identities, not recursively copied receipt bodies.
    # The policy verifier resolves this ordered vector from the frozen
    # runtime memo and recomputes the prices; it is not a portable cache.
    return a.call('evidence/construction-purchase',t,a.atom(n),
                  a.seq(*(r[0].args[0] for r in eligible)),a.atom(saving),a.atom(estimate),a.atom(need),
                  a.symbol('purchase' if need and len(eligible)>=need else 'defer'))


def summary(q):
    _,n,rows,saving,estimate,need,decision=O.need(q,'evidence/construction-purchase',7)
    return dict(prefix=n.atom,observed=len(rows.args),saving_floor=saving.atom,
                price_estimate=estimate.atom,conditional_uses=need.atom,decision=decision.atom)
