"""Representation-only optimization around the byte-identical V210 Arena.
Reuse its portable wire for the same immutable root; do not amortize math work.
"""
from collections import OrderedDict
from .base_objects import Arena,need
from .program_kernel import Invalid
# Structural resource ceilings, not mathematical parameters. Observations
# retain B references; resident wires retain at most this many DAG nodes.
MIN_NODES=257
MAX_NODES=8192
OBSERVATION_CAP=96
RESIDENT_CAP=48
NODE_CAP=32768

class RuntimeArena(Arena):
    def __init__(self,m=None):
        super().__init__(m)
        self.wires=OrderedDict()
        self.heads={}
        self.frozen_export=False
        self.evidence_enabled=False
        self.evidence_seen=OrderedDict()
        self.evidence_wires=OrderedDict()
        self.evidence_nodes=0
        self.evidence_hits=0
        self.evidence_avoided=0
        self.evidence_admissions=0
        self.evidence_evictions=0
    def pack(self,b):
        if self.m is None or self.frozen_export:return super().pack(b)
        if b in self.wires:
            self.pay('B_export_cache')
            self.wires.move_to_end(b)
            return self.wires[b]
        w=super().pack(b)
        # Bound retained wire bytes approximately by number of distinct nodes.
        if len(w['nodes'])<=256:
            self.wires[b]=w
            if len(self.wires)>2048:self.wires.popitem(last=False)
        return w

    def pack_evidence(self,b):
        """Trusted append-only event transport, never an operand or proof.
        Two demanded canonical exports establish exact recurrence and price.
        Only subsequent demands can consume a retained representation.
        No speculative exports, semantic equivalence or changed wire format.
        """
        if not self.evidence_enabled or self.m is None or self.frozen_export:
            return self.pack(b)
        if b in self.evidence_wires:
            self.pay('B_representation_lookup')
            self.pay('B_representation_hit')
            w,n=self.evidence_wires[b]
            self.evidence_wires.move_to_end(b)
            self.evidence_hits+=1;self.evidence_avoided+=n
            return w
        w=self.pack(b)
        n=len(w['nodes'])
        # The ordinary export/cache already pays for the root lookup.
        # Only eligible large-root policy work incurs the extra probe.
        if not MIN_NODES<=n<=MAX_NODES:return w
        self.pay('B_representation_lookup')
        self.pay('B_representation_observation')
        if b not in self.evidence_seen:
            self.evidence_seen[b]=n
            if len(self.evidence_seen)>OBSERVATION_CAP:
                self.pay('B_representation_forget')
                self.evidence_seen.popitem(last=False)
            return w
        if self.evidence_seen[b]!=n:raise Invalid('noncanonical representation price')
        # Both direct exports were required anyway. Admission costs a pointer
        # and accounting, not a third serialization. A hit costs two paid
        # units, against the independently observed n full export visits.
        self.pay('B_representation_admit')
        while len(self.evidence_wires)>=RESIDENT_CAP or self.evidence_nodes+n>NODE_CAP:
            self.pay('B_representation_evict')
            _,(_,old)=self.evidence_wires.popitem(last=False)
            self.evidence_nodes-=old;self.evidence_evictions+=1
        del self.evidence_seen[b]
        self.evidence_wires[b]=(w,n);self.evidence_nodes+=n;self.evidence_admissions+=1
        return w

    def evidence_stats(self):
        return dict(hits=self.evidence_hits,avoided_export_visits=self.evidence_avoided,
                    admissions=self.evidence_admissions,evictions=self.evidence_evictions,
                    observations=len(self.evidence_seen),resident=len(self.evidence_wires),
                    resident_nodes=self.evidence_nodes)

    def cache_state(self):
        a=self
        state=()
        if self.evidence_seen or self.evidence_wires or self.evidence_admissions:
            state=(a.call('representation/evidence-state',
                        a.seq(*(a.seq(b,a.atom(n)) for b,n in self.evidence_seen.items())),
                        a.seq(*(a.seq(b,a.atom(n)) for b,(_,n) in self.evidence_wires.items())),
                        a.datum((self.evidence_hits,self.evidence_avoided,self.evidence_admissions,self.evidence_evictions))),)
        return self.call('runtime/cache',self.seq(*self.wires),self.seq(*(self.seq(self.symbol(k),v) for k,v in self.heads.items())),*state)

    def restore_cache(self,state,enabled=None):
        parts=need(state,'runtime/cache')
        if len(parts) not in (2,3):raise Invalid('runtime cache arity')
        wires,heads=parts[:2]
        if len(wires.args)>2048:raise ValueError('wire cache cap')
        self.wires=OrderedDict((x,super(RuntimeArena,self).pack(x)) for x in wires.args)
        self.heads={q.args[0].atom:q.args[1] for q in heads.args}
        if enabled is not None:self.evidence_enabled=enabled
        self.evidence_seen=OrderedDict();self.evidence_wires=OrderedDict();self.evidence_nodes=0
        self.evidence_hits=self.evidence_avoided=self.evidence_admissions=self.evidence_evictions=0
        if len(parts)==2:return
        if enabled is False:raise Invalid('disabled representation state')
        if enabled is None:self.evidence_enabled=True
        seen,resident,stats=need(parts[2],'representation/evidence-state',3)
        if seen.kind!='tuple' or resident.kind!='tuple' or len(seen.args)>OBSERVATION_CAP or len(resident.args)>RESIDENT_CAP:
            raise Invalid('representation state cap')
        for rows,book,retain in ((seen,self.evidence_seen,False),(resident,self.evidence_wires,True)):
            for row in rows.args:
                if row.kind!='tuple' or len(row.args)!=2:raise Invalid('representation row')
                b,size=row.args;n=size.atom
                if b in self.evidence_seen or b in self.evidence_wires or size.kind!='atom' or type(n) is not int or not MIN_NODES<=n<=MAX_NODES:
                    raise Invalid('representation root or price')
                w=super().pack(b)
                if len(w['nodes'])!=n:raise Invalid('representation price mismatch')
                if retain:
                    self.evidence_nodes+=n
                    if self.evidence_nodes>NODE_CAP:raise Invalid('representation node cap')
                    book[b]=(w,n)
                else:book[b]=n
        counts=self.value(stats)
        if type(counts) is not tuple or len(counts)!=4 or any(type(n) is not int or n<0 for n in counts):
            raise Invalid('representation statistics')
        h,v,a,e=counts
        if a-e!=len(resident.args) or not MIN_NODES*h<=v<=MAX_NODES*h or (h and not a):
            raise Invalid('representation counter consistency')
        self.evidence_hits,self.evidence_avoided,self.evidence_admissions,self.evidence_evictions=counts
