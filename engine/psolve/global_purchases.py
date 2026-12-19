"""CP60 globally competing paid observations (root-local, bounded).
No mathematical features. The marginal dispatch quote is scaled by recent
checked returns per paid unit in competing families, clamped to [1/2,2].
"""
from .program_kernel import Invalid

FAMILIES=('structure-0','structure-1','structure-2','structure-3','cold','ordinary','meta')
WINDOW=16

def family(j):
    if j.state.op=='worklet/economic-search':
        return 'structure-'+str(j.state.args[1].args[1].args[10].args[0].atom)
    if j.lane.startswith('cold-'):return 'cold'
    if j.lane=='meta':return 'meta'
    return 'ordinary'

class Observations:
    def __init__(self):
        self.rows={};self.sums={}
    def add(self,f,delta,checked):
        if f not in FAMILIES or type(delta) is not int or delta<0 or type(checked) is not int or checked<0:raise Invalid('purchase observation')
        rows=self.rows.setdefault(f,[]);paid,progress=self.sums.get(f,(0,0))
        rows.append((delta,checked));paid+=delta;progress+=checked
        if len(rows)>WINDOW:
            p,c=rows.pop(0);paid-=p;progress-=c
        self.sums[f]=(paid,progress)
    def quote(self,f,delta):
        base=max(1,delta)
        if len(self.rows.get(f,()))<4:return base
        others=[(p,c) for k,(p,c) in self.sums.items() if k!=f and len(self.rows[k])>=4]
        if not others:return base
        paid,checked=self.sums[f];op=sum(p for p,_ in others);oc=sum(c for _,c in others)
        # Laplace-smoothed rate ratio; higher paid/return gets a larger
        # virtual priority increment. Never starve unproductive families.
        num=(paid+1)*(len(others)+oc);den=(checked+1)*(op+1)
        return max(1,base//2,min(2*base,(base*num+den-1)//den))
    def wire(self,a):
        return a.call('worklet/purchase-state',a.datum(tuple((f,tuple(self.rows[f])) for f in FAMILIES if f in self.rows)))
    @classmethod
    def restore(cls,a,wire):
        from . import base_objects as O
        raw,=O.need(wire,'worklet/progress-purchase-state' if cls is ProgressObservations else 'worklet/purchase-state',1);rows=a.value(raw);o=cls()
        if type(rows) is not tuple:raise Invalid('purchase snapshot rows')
        for f,items in rows:
            if f in o.rows or type(items) is not tuple or not 1<=len(items)<=WINDOW:raise Invalid('purchase snapshot window')
            for delta,checked in items:o.add(f,delta,checked)
        if o.wire(a) is not wire:raise Invalid('purchase snapshot canonical')
        return o

class ProgressObservations(Observations):
    """A conservative root-return purchase. No positive root progress means
    no virtual subsidy; credit is capped to one eighth of marginal paid.
    Internal checked-task volume is deliberately excluded."""
    def quote(self,f,delta):
        base=max(1,delta)
        if len(self.rows.get(f,()))<4:return base
        paid,progress=self.sums[f]
        if not progress:return base
        others=[(p,c) for k,(p,c) in self.sums.items() if k!=f and len(self.rows[k])>=4]
        if not others:return base
        op=sum(p for p,_ in others);oc=sum(c for _,c in others)
        # Competing root progress per actual paid unit. Only observed
        # positive relative progress purchases credit, and never a surcharge.
        if progress*(op+1)<=oc*(paid+1):return base
        return max(1,base-base//8)
    def wire(self,a):
        return a.call('worklet/progress-purchase-state',a.datum(tuple((f,tuple(self.rows[f])) for f in FAMILIES if f in self.rows)))

def root_dependencies(discovery):
    """Inspect only exact live proof dependencies of the original root."""
    t=discovery.root_task;tasks=discovery.tasks;m=discovery.m
    out=[]
    for k in tasks.children.get(t,()):
        m.pay('root_purchase_dependency_scan')
        _,q=tasks.links[k]
        if q.op in ('task/prove','task/return') and q not in tasks.memo and q not in out:out.append(q)
    return tuple(out)
