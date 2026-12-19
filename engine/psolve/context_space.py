"""V117/V175 explicit-fact agenda, adapted to B candidate proof edges.

This queue inspects only syntax of assumptions and generated statements.
A candidate fact is not evidence of truth. Every selected edge's premises
are actual scoped B proof tasks in the common worklet dispatcher.
No iteration of the domain of a universal statement.
"""
from . import base_objects as O,scoped_proof as C,proof_rules as Q
from .program_kernel import Invalid


class Space:
    def __init__(self,a,m,c,cap):
        self.a,self.m,self.c,self.cap=a,m,c,cap
        self.facts=[];self.seen=set();self.edges={};self.index={};self.cursor=0
        self.members={};self.universals={};self.dropped=0
        for i,g in enumerate(C.parts(a,c)[0]):
            self.add(g,'context-assumption',(a.atom(i),),())

    def add(self,g,rule,payload,needs):
        a=self.a;m=self.m
        m.pay('context_candidate')
        if len(self.edges)>=self.cap:
            self.dropped+=1;return
        e=a.call('context/edge',g,a.symbol(rule),a.seq(*payload),a.seq(*needs))
        if e in self.edges:return
        self.edges[e]=None;self.index.setdefault(g,[]).append(e)
        if g not in self.seen:self.seen.add(g);self.facts.append(g)

    def derive(self,rule,source,args):
        g,needs=C.derived(self.a,self.m,rule,source,args)
        self.add(g,rule,(source,)+args,needs)

    def register(self,f,derive):
        # V175 exact structural domain join; no domain values are evaluated.
        a=self.a
        if f.op=='term/forall':
            _,domain,_=O.need(f,'term/forall',3)
            if derive:
                for member in self.members.get(domain,()):
                    self.m.pay('context_join')
                    self.derive('context-instantiate',f,(member.args[0],))
            self.universals.setdefault(domain,[]).append(f)
        elif f.op=='term/member':
            value,domain=O.need(f,'term/member',2)
            if derive:
                for u in self.universals.get(domain,()):
                    self.m.pay('context_join')
                    self.derive('context-instantiate',u,(value,))
            self.members.setdefault(domain,[]).append(f)

    def advance(self):
        if self.cursor>=len(self.facts):return False
        a=self.a;m=self.m;m.pay('context_fact_expand')
        f=self.facts[self.cursor];self.cursor+=1
        if f.op=='term/and':
            for i in (0,1):self.derive('context-conjunct',f,(a.atom(i),))
        elif f.op=='term/named':self.derive('context-unname',f,())
        else:self.register(f,True)
        return True

    def transport_to(self,g):
        """Goal-relative V121 rewrite proposals from explicit same-scope facts.

        Only target alternatives already represented among candidate facts.
        Both exact facts must still be proved by ordinary B subtasks.
        """
        if g.op not in ('term/eq','term/ne','term/lt','term/le'):return
        a=self.a;m=self.m
        for eq in self.facts:
            m.pay('transport_fact_scan')
            if eq.op!='term/eq':continue
            for path,part in Q.sites(g):
                m.pay('transport_site_scan')
                if not path:continue
                for direction in (0,1):
                    if eq.args[direction] is not part:continue
                    try:alt=C.transport(a,m,g,eq,path,direction)
                    except Invalid:continue
                    if alt is g or alt not in self.seen or eq is g:continue
                    self.add(g,C.TRANSPORT_RULE,(eq,a.datum(path),a.atom(direction)),(eq,alt))

    def snapshot(self):
        a=self.a
        return a.call('context/space',self.c,a.seq(*self.facts),a.seq(*self.edges),
                      a.atom(self.cursor),a.atom(self.dropped))

    @classmethod
    def restore(cls,a,m,cap,s):
        c,facts,edges,cursor,dropped=O.need(s,'context/space',5)
        if (facts.kind!='tuple' or edges.kind!='tuple' or len(edges.args)>cap or
            len(set(facts.args))!=len(facts.args) or len(set(edges.args))!=len(edges.args) or
            type(cursor.atom) is not int or not 0<=cursor.atom<=len(facts.args) or
            type(dropped.atom) is not int or dropped.atom<0):
            raise Invalid('context space snapshot')
        o=cls.__new__(cls);o.a,o.m,o.c,o.cap=a,m,c,cap
        C.parts(a,c)
        o.facts=list(facts.args);o.seen=set(facts.args);o.edges={};o.index={}
        o.cursor=cursor.atom;o.dropped=dropped.atom;o.members={};o.universals={}
        for e in edges.args:
            g,r,pl,needs=O.need(e,'context/edge',4)
            if g not in o.seen or r.kind!='symbol' or r.atom not in (*C.CONTEXT_RULES,C.TRANSPORT_RULE) or pl.kind!='tuple' or needs.kind!='tuple':
                raise Invalid('context edge shape')
            o.edges[e]=None;o.index.setdefault(g,[]).append(e)
        if set(o.index)!=o.seen:raise Invalid('context facts lack candidate edges')
        for f in o.facts[:o.cursor]:o.register(f,False)
        return o
