"""V150/151/154/155 exact already-checked acquisition regions.

These are engine-session provenance receipts, not a result cache for a
mathematical task. Only a successful original catalogue verifier followed
by publication may issue one. Nothing is accepted from a literal mission.
"""
from . import base_objects as O
from .program_kernel import Invalid

def catalogue_parts(cat):
    if cat.op!='session/catalogue' or len(cat.args) not in (4,5):raise Invalid('session catalogue shape')
    recursive=cat.args[4] if len(cat.args)==5 else None
    if recursive is not None and (recursive.op!='session/recursive' or len(recursive.args)!=1 or recursive.args[0].kind!='tuple' or not recursive.args[0].args):
        raise Invalid('recursive catalogue envelope')
    return (*cat.args[:4],recursive)

def activation_parts(p):
    if p.op!='session/activation' or len(p.args) not in (3,4):raise Invalid('session activation shape')
    return (*p.args[:3],p.args[3] if len(p.args)==4 else None)

def projection(a,cat):
    ps,gs,receipt,origin,recursive=catalogue_parts(cat)
    # V155 factoring: activation reads the dispatch state, grammar and
    # candidate policy, not the whole historical proof/experiment record.
    chosen=a.atom(None) if origin.kind=='atom' else O.need(origin,'session/policy-origin',2)[1].args[3]
    return a.call('session/activation',ps,gs,chosen,*((recursive,) if recursive is not None else ()))

class Book:
    """One retained immutable region, local to this live session."""
    def __init__(self,a,m,plan,config,enabled):
        self.a,self.m,self.enabled=a,m,enabled
        self.scope=a.call('session/acquisition-scope',a.symbol('v212-acquisition-check-v1'),plan,a.datum(config))
        self.record=None
    def lookup(self,cat):
        if not self.enabled:return None
        self.m.pay('acquisition_region_lookup')
        r=self.record
        if r is None or r.args[0] is not self.scope or r.args[1] is not cat:
            self.m.pay('acquisition_region_miss');return None
        self.m.pay('acquisition_projection_guard')
        scope,source,proj,ordinal=O.need(r,'session/checked-acquisition-region',4)
        ps,gs,receipts,origin,recursive=catalogue_parts(cat)
        p,g,chosen,rs=activation_parts(proj)
        want=origin if origin.kind=='atom' else O.need(origin,'session/policy-origin',2)[1].args[3]
        if p is not ps or g is not gs or chosen is not want or rs is not recursive or type(ordinal.atom) is not int or ordinal.atom<0:
            raise Invalid('foreign acquisition activation projection')
        self.m.pay('acquisition_region_hit');return r
    def publish_checked(self,cat,ordinal):
        # Private caller has just completed original/incremental verification.
        if not self.enabled:return
        if self.record is not None and self.record.args[1] is cat:return
        self.m.pay('acquisition_region_retain')
        self.record=self.a.call('session/checked-acquisition-region',self.scope,cat,projection(self.a,cat),self.a.atom(ordinal))
    def snapshot(self):
        return self.a.call('session/region-book',self.a.atom(self.enabled),self.scope,self.record or self.a.atom(None))
    def restore_checked(self,s,cat,ordinal):
        # Only called AFTER independent full catalogue validation and
        # history lineage checks. Recreate projection from checked source.
        enabled,scope,record=O.need(s,'session/region-book',3)
        a=self.a
        if type(enabled.atom) is not bool or enabled.atom!=self.enabled or scope is not self.scope:
            raise Invalid('foreign acquisition region scope')
        if not self.enabled or ordinal is None:
            if record is not a.atom(None):raise Invalid('unearned acquisition region')
            return
        want=a.call('session/checked-acquisition-region',self.scope,cat,projection(a,cat),a.atom(ordinal))
        if record is not want:raise Invalid('foreign acquisition region record')
        self.record=want

class PriorRegions:
    """Exact read dependencies of an already verified catalogue.

    Keys are complete immutable B rows, never digest or mathematical
    equivalence. Source proof checks include the precise provenance receipt.
    All guards are checked inside the current branch's arena.
    """
    def __init__(self,a,m,cat):
        self.m=m;self.cat=cat
        ps,gs,receipts,policy,recursive=catalogue_parts(cat)
        self.regions={
            'source':set(receipts.args),
            'program_example':set(ps.args[1].args),
            'program_origin':set(ps.args[0].args),
            'grammar_example':set(gs.args[1].args),
            'grammar_origin':set(gs.args[0].args),
            'policy_origin':{policy} if policy.kind!='atom' else set()}
        for kind,rows in self.regions.items():m.pay('acquisition_index_'+kind,len(rows))
    def hit(self,kind,row):
        self.m.pay('acquisition_lookup_'+kind)
        if row in self.regions[kind]:
            self.m.pay('acquisition_hit_'+kind);return True
        self.m.pay('acquisition_miss_'+kind);return False
