"""V122 class matching over actual *scoped* checked comparison receipts.

Only the already admitted CP4 numeric-site transport rule is used. A
congruence match is a sequence of explicit checked site rewrites, not a
new equality axiom, evaluator or inference host. No mathematical domain
is traversed. The exact scope and concrete aliases are retained.
"""
from . import base_objects as O, scoped_proof as C
from .equivalence_graph import EqualityGraph
from .program_kernel import Invalid

MAX_SCOPES=4
MAX_NODES=32
MAX_LINKS=16
MAX_CANDIDATES=16
MAX_SITES=64
MAX_STEPS=8
MAX_OFFERS=8
COMPARISONS=('term/eq','term/ne','term/lt','term/le')


def receipt(a,r,memo):
    t,v,p=O.need(r,'task/result',3)
    g,c=O.need(t,'task/prove',2)
    if c is C.empty(a) or g.op not in COMPARISONS or memo.get(t) is not r or v is not C.result_value(a,t):
        raise Invalid('class match requires exact checked scoped comparison receipt')
    return t,g,c,p


class ScopedGraph(EqualityGraph):
    def __init__(self,a,m,c):
        super().__init__(a,m,MAX_NODES)
        self.scope=c;self.records={}

    def find(self,i):
        # Preserve the same metered parent paths after checkpoint restore.
        # Union direction remains the existing V122 deterministic rule.
        while self.parent[i]!=i:
            self.m.pay('equality_class_link');i=self.parent[i]
        return i

    def edge_goal(self,p):
        return O.need(O.need(p,'proof/scoped-step',4)[0],'task/prove',2)[0]

    def replay_edge(self,g,p):
        C.replay(self.a,self.m,C.task(self.a,g,self.scope),p)

    def path_scope(self):return self.scope

    def observe_record(self,r,memo):
        a,m=self.a,self.m;t,g,c,p=receipt(a,r,memo)
        if c is not self.scope or g.op!='term/eq':raise Invalid('foreign scoped equality')
        l,h=O.need(g,'term/eq',2)
        if l is h or len(self.edges)>=MAX_LINKS or len(self.nodes)+len({l,h}-self.ids.keys())>MAX_NODES:return False
        if not all(C.numeric_syntax(a,m,x) for x in (l,h)):return False
        C.replay(a,m,t,p)
        if not self._merge(l,h,p):return False
        self.records[p]=r
        return True


def align(a,m,graph,left,right):
    """V122 class match/congruence at existing numeric syntax sites.

    Repeated equivalence paths are allowed at distinct locations. No
    generated equivalence edge or assumed equality is inserted. Returns
    only the bounded oriented source edges needed at each concrete site.
    """
    rows=[];visited=0
    def walk(x,y,path):
        nonlocal visited
        visited+=1;m.pay('class_match_site')
        if visited>MAX_SITES or len(path)>MAX_SITES:raise Invalid('class match site cap')
        if x is y:return
        why=graph.explain(x,y)
        if why is not None:
            scope,l,r,links=O.need(why,'evidence/equality-path',4)
            if scope is not graph.scope or l is not x or r is not y or not links.args:raise Invalid('class explanation shape')
            for link in links.args:
                src,dst,p=O.need(link,'evidence/equality-link',3)
                eq=graph.edge_goal(p)
                direction=0 if eq.args==(src,dst) else 1
                if len(rows)>=MAX_STEPS:raise Invalid('class match step cap')
                rows.append((graph.records[p],path,direction))
            return
        # Only a shared constructor permits a congruence descent.
        # C.transport validates all numeric syntax on each actual rewrite.
        if x.kind!='apply' or x.op!=y.op or x.op=='term/const' or len(x.args)!=len(y.args) or not x.args:
            raise Invalid('class match missing proof path')
        for i,(u,v) in enumerate(zip(x.args,y.args)):walk(u,v,path+(i,))
    if left.op not in COMPARISONS or right.op!=left.op or len(left.args)!=2 or len(right.args)!=2:
        raise Invalid('class match comparison head')
    for i,(x,y) in enumerate(zip(left.args,right.args)):walk(x,y,(i,))
    return tuple(rows)


def make_plan(a,m,graph,demand,source,memo):
    t,g,c,p=receipt(a,source,memo)
    target,scope=O.need(demand,'task/prove',2)
    if t is demand or scope is not c or c is not graph.scope:raise Invalid('class match scope or identity')
    rewrites=align(a,m,graph,target,g)
    if not rewrites:raise Invalid('class match exact duplicate belongs to ordinary memo')
    before=demand;rows=[];seen={before}
    for r,path,direction in rewrites:
        eq=r.args[0].args[0]
        payload=(eq,a.datum(path),a.atom(direction))
        needs=C.checked_premises(a,m,before,C.TRANSPORT_RULE,payload)
        if needs[0] is not r.args[0] or needs[1] in seen:raise Invalid('class rewrite dependency or cycle')
        after=needs[1];rows.append(a.call('evidence/class-rewrite',before,r,payload[1],payload[2],after))
        seen.add(after);before=after
    if before is not t:raise Invalid('class reconstruction did not reach checked source')
    return a.call('evidence/class-match-plan',demand,source,a.seq(*rows))


def reconstruct(a,m,graph,plan,memo):
    demand,source,rows=O.need(plan,'evidence/class-match-plan',3)
    t,g,c,p=receipt(a,source,memo)
    target,scope=O.need(demand,'task/prove',2)
    if scope is not c or c is not graph.scope or rows.kind!='tuple' or not 1<=len(rows.args)<=MAX_STEPS or target.op not in COMPARISONS:
        raise Invalid('class plan scope or bound')
    before=demand;seen={before};checked=[]
    for row in rows.args:
        m.pay('class_match_reconstruct')
        bound,r,path,direction,after=O.need(row,'evidence/class-rewrite',5)
        eqtask,eq,ec,ep=receipt(a,r,memo)
        if bound is not before or ec is not c or graph.records.get(ep) is not r or eq.op!='term/eq' or after in seen:
            raise Invalid('class plan checked equality binding')
        payload=(eq,path,direction)
        if C.checked_premises(a,m,bound,C.TRANSPORT_RULE,payload)!=(eqtask,after):
            raise Invalid('class plan rewrite mismatch')
        checked.append((bound,payload,ep));seen.add(after);before=after
    if before is not t:raise Invalid('class plan checked source mismatch')
    for bound,payload,ep in reversed(checked):
        p=C.proof(a,bound,C.TRANSPORT_RULE,payload,(ep,p))
    C.replay(a,m,demand,p)
    return p


class Book:
    def __init__(self,a,m):
        self.a,self.m=a,m;self.graphs={};self.sources=[];self.offers=[];self.uses=[];self.retired=[]

    def observe(self,r,memo):
        a,m=self.a,self.m;t=r.args[0]
        if t.op!='task/prove' or t.args[0].op!='term/eq' or t.args[1] is C.empty(a):return False
        graph=self.graphs.get(t.args[1])
        if graph is None:
            if len(self.graphs)>=MAX_SCOPES:return False
            graph=ScopedGraph(a,m,t.args[1])
        try:
            if not graph.observe_record(r,memo):return False
        except Invalid:return False
        self.graphs.setdefault(graph.scope,graph);self.sources.append(r)
        return True

    def offer(self,t,memo):
        a,m=self.a,self.m
        if t.op!='task/prove' or t.args[0].op not in COMPARISONS:return None
        graph=self.graphs.get(t.args[1])
        if graph is None or len(self.offers)>=MAX_OFFERS or any(o.args[0].args[0] is t for o in self.offers):return None
        start=m.paid;best=None;examined=0
        for q,r in memo.items():
            m.pay('class_match_source_scan')
            if q.op!='task/prove' or q.args[1] is not graph.scope or q is t or q.args[0].op!=t.args[0].op:continue
            examined+=1
            if examined>MAX_CANDIDATES:break
            try:p=make_plan(a,m,graph,t,r,memo)
            except Invalid:continue
            if best is None or len(p.args[2].args)<len(best.args[2].args):best=p
            if len(best.args[2].args)==1:break
        if best is None:return None
        o=a.call('evidence/class-match-offer',best,a.atom(m.paid-start));self.offers.append(o)
        return o

    def admitted(self,t,o,memo):
        plan,cost=O.need(o,'evidence/class-match-offer',2)
        demand,_,_=O.need(plan,'evidence/class-match-plan',3)
        if o not in self.offers or demand is not t or any(u.args[0] is o for u in (*self.uses,*self.retired)):
            raise Invalid('unadmitted or consumed class match')
        graph=self.graphs.get(t.args[1])
        if graph is None:raise Invalid('class match missing scope')
        return reconstruct(self.a,self.m,graph,plan,memo)

    def consume(self,t,o,r,work,memo,p):
        if type(work) is not int or work<=0 or memo.get(t) is not r or r.args[2] is not p or o not in self.offers or o.args[0].args[0] is not t or any(u.args[0] is o for u in (*self.uses,*self.retired)):
            raise Invalid('class match must settle actual demand')
        self.uses.append(self.a.call('evidence/class-match-use',o,r,self.a.atom(work)))

    def retire(self,t,o,r,memo):
        a=self.a
        if o not in self.offers or o.args[0].args[0] is not t or any(u.args[0] is o for u in (*self.uses,*self.retired)):
            raise Invalid('foreign completed class offer')
        # A different route actually settled the exact demand, or the
        # work was cancelled without a checked outcome. Do not conflate
        # cancellation or equality of values with redundancy of a proof.
        if r is not None:
            bound,_,_,_=receipt(a,r,memo)
            if bound is not t:raise Invalid('class offer alternate result')
        row=a.call('evidence/class-match-retired',o,r if r is not None else a.atom(None))
        self.retired.append(row);return row

    def snapshot(self):
        a=self.a
        return a.call('library/class-matches',a.seq(*self.sources),a.seq(*self.offers),a.seq(*self.uses),a.seq(*self.retired))

    def has_state(self):return bool(self.sources or self.offers)

    @classmethod
    def restore(cls,a,m,wire,memo):
        b=cls(a,m)
        if wire is None:return b
        sources,offers,uses,retired=O.need(wire,'library/class-matches',4)
        if any(x.kind!='tuple' for x in (sources,offers,uses,retired)) or len(sources.args)>MAX_SCOPES*MAX_LINKS or len(offers.args)>MAX_OFFERS or len(uses.args)+len(retired.args)>len(offers.args):
            raise Invalid('class match checkpoint cap')
        for r in sources.args:
            receipt(a,r,memo)
            if not b.observe(r,memo):raise Invalid('class match checkpoint equality origin')
        for o in offers.args:
            plan,cost=O.need(o,'evidence/class-match-offer',2);t,source,rows=O.need(plan,'evidence/class-match-plan',3)
            O.need(t,'task/prove',2)
            if type(cost.atom) is not int or cost.atom<=0 or any(x.args[0].args[0] is t for x in b.offers):raise Invalid('class match checkpoint offer')
            b.offers.append(o);b.admitted(t,o,memo)
        for u in uses.args:
            o,r,cost=O.need(u,'evidence/class-match-use',3);t,_,_,_=receipt(a,r,memo)
            if type(cost.atom) is not int or cost.atom<=0:raise Invalid('class match checkpoint work')
            p=b.admitted(t,o,memo);b.consume(t,o,r,cost.atom,memo,p)
        for row in retired.args:
            o,r=O.need(row,'evidence/class-match-retired',2)
            if o not in b.offers:raise Invalid('class match checkpoint retirement')
            t=o.args[0].args[0]
            if r is a.atom(None):r=None
            else:
                bound,_,_,p=receipt(a,r,memo)
                if bound is not t:raise Invalid('class match checkpoint alternate result')
                C.replay(a,m,t,p)
            b.retire(t,o,r,memo)
        return b
