"""Observed proof-graph avoidance, recovered from V17 closure/batch.

The vertices here are *actual B proof obligations*, not possible values,
model rows or elements of a mathematical domain. Edges are explicit
admitted local inference instances. A finite observed graph obstruction
is not an impossibility theorem about a mathematical goal. No semantic
rule discovery (V17 rules_for/masks) is installed.
"""
from . import base_objects as O, proof_rules as Q, scoped_proof as C
from .program_kernel import Invalid


class ProofFrontier:
    def __init__(self,a,m,cap):
        self.a,self.m,self.cap=a,m,cap
        self.edges={};self.dropped=0

    def append(self,g,rule,payload,needs):
        """Caller has checked this exact rule instance; no premise assumed."""
        self.m.pay('observed_edge')
        if len(self.edges)>=self.cap:
            self.dropped+=1;return
        a=self.a
        edge=a.call('evidence/inference',g,a.symbol(rule),a.seq(*payload),a.seq(*needs))
        self.edges.setdefault(edge,None)

    def append_scoped(self,t,rule,payload,needs):
        self.m.pay('observed_scoped_edge')
        if len(self.edges)>=self.cap:
            self.dropped+=1;return
        a=self.a
        e=a.call('evidence/inference-scoped',t,a.symbol(rule),a.seq(*payload),a.seq(*needs))
        self.edges.setdefault(e,None)

    def snapshot(self):
        return self.a.call('evidence/observed-graph',self.a.seq(*self.edges),self.a.atom(self.dropped))

    @classmethod
    def restore(cls,a,m,cap,s):
        edges,dropped=O.need(s,'evidence/observed-graph',2)
        if edges.kind!='tuple' or len(edges.args)>cap or len(set(edges.args))!=len(edges.args):
            raise Invalid('observed graph size')
        if dropped.kind!='atom' or type(dropped.atom) is not int or dropped.atom<0:
            raise Invalid('observed graph dropped count')
        g=cls(a,m,cap);g.dropped=dropped.atom
        for e in edges.args:
            if e.op not in ('evidence/inference','evidence/inference-scoped'):raise Invalid('observed edge kind')
            goal,rule,payload,needs=O.need(e,e.op,4)
            if e.op=='evidence/inference-scoped':O.need(goal,'task/prove',2)
            if rule.kind!='symbol' or payload.kind!='tuple' or needs.kind!='tuple':raise Invalid('observed edge shape')
            g.edges[e]=None
        return g

    def avoid(self,goal,ban):
        """Bounded by the shared meter. A successful witness is replayable.

        This is a structural query on the frozen observed graph, never a
        search over values of the mathematical input. The ban may contain
        several proof obligations jointly (collective avoidance). A failed
        route reports only non-reachability in this observed graph.
        """
        a=self.a;m=self.m
        if ban.kind!='tuple' or len(set(ban.args))!=len(ban.args) or goal in ban.args:
            raise Invalid('invalid avoidance request')
        denied=set(ban.args);proofs={}
        graph=self.snapshot()
        # V17 closure, generalized from a fixed two-parent edge to the
        # explicit ordered premise vector of the recovered B proof kernel.
        # Recheck every retained edge before using a restored graph.
        legal=[]
        for e in self.edges:
            m.pay('avoidance_edge_check')
            if e.op!='evidence/inference':continue
            g,rule,payload,needs=O.need(e,'evidence/inference',4)
            if Q.checked_premises(a,m,g,rule.atom,payload.args)!=needs.args:
                raise Invalid('observed edge premise mismatch')
            legal.append((g,rule,payload,needs))
        while True:
            changed=False
            for g,rule,payload,needs in legal:
                m.pay('avoidance_graph_step',1+len(needs.args))
                if g in denied or g in proofs or any(x not in proofs for x in needs.args):continue
                proofs[g]=Q.proof(a,g,rule.atom,payload.args,tuple(proofs[x] for x in needs.args))
                changed=True
            if goal in proofs:
                Q.replay(a,m,goal,proofs[goal])
                return a.call('evidence/avoidance',graph,goal,ban,
                              a.symbol('observed-witness'),proofs[goal])
            if not changed:
                return a.call('evidence/avoidance',graph,goal,ban,
                              a.symbol('observed-graph-no-route'),a.seq(*proofs))
