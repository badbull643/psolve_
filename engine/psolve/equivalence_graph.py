"""V122 proof-carrying class storage and V122 multi-cost dominance.

Adapted to exact B identity and the F3 explicit equality proof format.
No V121 polynomial interpretation, rewrite schemes, or semantic evaluator.
Only checked *closed numeric equality* is admitted; no sampled agreement.
The scoped matching consumer extends path replay without introducing a
new logical rule. Alias retention is mandatory; a profile comparison may propose
deferral but never certifies mathematical impossibility.
"""
from collections import deque
from . import base_objects as O, proof_rules as Q, terms as T
from .program_kernel import Invalid


class EqualityGraph:
    def __init__(self,a,m,cap):
        self.a,self.m,self.cap=a,m,cap
        self.nodes=[];self.ids={};self.parent=[];self.edges=[];self.adj={}

    def find(self,i):
        # V122 Graph.find, accounting for structural reference traversals.
        while self.parent[i]!=i:
            self.m.pay('equality_class_link')
            self.parent[i]=self.parent[self.parent[i]];i=self.parent[i]
        return i

    def intern(self,t):
        if t in self.ids:return self.ids[t]
        if len(self.nodes)>=self.cap:raise Invalid('equivalence graph cap')
        i=len(self.nodes);self.nodes.append(t);self.ids[t]=i
        self.parent.append(i);self.adj[i]=[]
        return i

    def _merge(self,l,r,p):
        # V122 Graph.merge: union only on an explanation; concrete aliases
        # remain in the graph even if their classes already coincide.
        i,j=self.intern(l),self.intern(r)
        x,y=self.find(i),self.find(j)
        if x==y:return False
        self.parent[max(x,y)]=min(x,y)
        self.edges.append(p);self.adj[i].append((j,p));self.adj[j].append((i,p))
        return True

    def observe(self,p):
        a=self.a;m=self.m
        g,rule,payload,children=O.need(p,'proof/step',4)
        if g.op!='term/eq':return False
        l,r=O.need(g,'term/eq',2)
        m.pay('equivalence_observe')
        if len(self.nodes)+len({l,r}-self.ids.keys())>self.cap:return False
        # Only prior explicit kernel proofs, and reject open symbolic terms.
        for t in (l,r):
            term=a.to_term(t)
            if not isinstance(term,T.Node) or T.free_vars(term) or any(u.op=='param' for u in T.walk(term)):
                return False
        Q.replay(a,m,g,p)
        return self._merge(l,r,p)

    def edge_goal(self,p):return O.need(p,'proof/step',4)[0]

    def replay_edge(self,g,p):Q.replay(self.a,self.m,g,p)

    def path_scope(self):return self.a.call('logic/empty')

    def explain(self,l,r):
        """V122 Graph.explain path, with explicit prior equality certificates.

        The result is a structural explanation, not a new proof/step usable
        by the mathematical kernel. Every edge is independently replayed.
        """
        a=self.a;m=self.m
        if l not in self.ids or r not in self.ids:return None
        i,j=self.ids[l],self.ids[r]
        if self.find(i)!=self.find(j):return None
        todo=deque([i]);prev={i:None}
        while todo and j not in prev:
            u=todo.popleft()
            for v,p in self.adj[u]:
                m.pay('equivalence_explanation_edge')
                if v not in prev:prev[v]=(u,p);todo.append(v)
        if j not in prev:raise Invalid('class without equality explanation')
        path=[];v=j
        while v!=i:
            u,p=prev[v];g=self.edge_goal(p)
            x,y=O.need(g,'term/eq',2)
            if not ((x is self.nodes[u] and y is self.nodes[v]) or (y is self.nodes[u] and x is self.nodes[v])):
                raise Invalid('foreign equality edge')
            self.replay_edge(g,p)
            path.append(a.call('evidence/equality-link',self.nodes[u],self.nodes[v],p))
            v=u
        return a.call('evidence/equality-path',self.path_scope(),l,r,a.seq(*reversed(path)))

    def snapshot(self):
        # Record all aliases including a checked reflexive singleton, and
        # exact checked union explanations, not union-find cache identities.
        return self.a.call('evidence/equality-classes',self.a.seq(*self.nodes),self.a.seq(*self.edges))

    @classmethod
    def restore(cls,a,m,cap,s):
        nodes,edges=O.need(s,'evidence/equality-classes',2)
        if nodes.kind!='tuple' or edges.kind!='tuple' or len(nodes.args)>cap or len(set(nodes.args))!=len(nodes.args):
            raise Invalid('equivalence graph snapshot')
        o=cls(a,m,cap)
        for t in nodes.args:o.intern(t)
        # Reconstitute the index structurally, without off-ledger reasoning.
        # Explanations replay their proof edges before any use.
        for p in edges.args:
            l,r=O.need(O.need(p,'proof/step',4)[0],'term/eq',2)
            if l not in o.ids or r not in o.ids:raise Invalid('foreign class alias')
            i,j=o.ids[l],o.ids[r]
            while o.parent[i]!=i:i=o.parent[i]
            while o.parent[j]!=j:j=o.parent[j]
            if i==j:raise Invalid('redundant union edge')
            o.parent[max(i,j)]=min(i,j);o.edges.append(p)
            u,v=o.ids[l],o.ids[r];o.adj[u].append((v,p));o.adj[v].append((u,p))
        return o


def observed_dominance(a,m,graph,left,right):
    """V122 dominance, narrowed to measured same-demand evidence.

    Each profile explicitly binds alias, demand, observed size/work, required
    inputs and reached obligations. The caller must provide real measured
    profiles, not their intended estimates. Returns a *deferral proposal*,
    not a semantic proof or authority to remove an alias.
    """
    l,d,ls,lw,ld,lr=O.need(left,'evidence/alias-profile',6)
    r,e,rs,rw,rd,rr=O.need(right,'evidence/alias-profile',6)
    if d is not e or l is r:return None
    if any(z.kind!='tuple' for z in (ld,lr,rd,rr)):raise Invalid('profile dependency vector')
    costs=tuple(a.value(z) for z in (ls,lw,rs,rw))
    if any(type(x) is not int or x<0 for x in costs):raise Invalid('profile cost')
    m.pay('equivalence_profile_compare',1+sum(len(z.args) for z in (ld,lr,rd,rr)))
    x,y,u,v=costs
    if not (x<=u and y<=v and set(ld.args)<=set(rd.args) and set(lr.args)>=set(rr.args)):return None
    if x==u and y==v and set(ld.args)==set(rd.args) and set(lr.args)==set(rr.args):return None
    why=graph.explain(l,r)
    if why is None:return None
    return a.call('evidence/defer-alias-proposal',left,right,why)
