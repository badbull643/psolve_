"""V208 trace/dataflow induction on the worker's own checked local proofs.

The archived Infer and rehearse core receive only two concrete checked proof
episodes. They never read a teacher, a provided task algorithm or old library.
An inferred rule must replay both source traces exactly; a new invocation
must satisfy every requested premise and pass the original local proof checker.
"""
from . import base_objects as O, proof_rules as Q, learned_dispatch as V, induce_core as I, portfolio as PF
from .program_kernel import Invalid

class Programs:
    def __init__(self,a,m,cap):
        self.a,self.m,self.cap=a,m,cap
        self.dispatch=V.Dispatch(a,m)
        self.entries=[];self.examples={};self.keys=set()
        self.hits={};self.failures={};self.validated={};self.portfolios={};self.validation_id=0
    def control(self,p):
        a=self.a
        g,rule,payload,children=O.need(p,'proof/step',4)
        if rule.atom=='exists-intro':raise Invalid('witness choice is not a local capability')
        path=payload.args[0] if rule.atom=='elementary-replace' else a.seq()
        return g,rule,path,children
    def cut(self,p,index=None):
        """V197 root/one-child connected prefix: explicit remaining premises."""
        a=self.a;m=self.m;steps=[];controls=[]
        def visit(q,include=None):
            g,r,path,children=self.control(q)
            if len(children.args)>8:raise Invalid('capability boundary cap')
            controls.extend((r,path));_,_,payload,_=O.need(q,'proof/step',4)
            out=Q.local_prepare(a,m,g,r,path);pp,needs=out.args
            if pp is not payload or tuple(O.need(x,'proof/step',4)[0] for x in children.args)!=needs.args:raise Invalid('unverified local episode')
            steps.append(a.call('trace/host',a.symbol('proof-local-prepare'),a.seq(g,r,path),out))
            if include is None:
                if needs.args:steps.append(a.call('trace/request-all',needs,a.seq(*(a.atom(True) for _ in needs.args)),children))
            else:
                for i,(child,proof) in enumerate(zip(needs.args,children.args)):
                    if i==include:visit(proof)
                    else:steps.append(a.call('trace/request',child,a.atom(True),proof))
        visit(p,index)
        return a.call('trace/episode',p.args[0],a.seq(*steps),p),tuple(controls)
    def observe(self,p):
        a=self.a;m=self.m;out=[]
        if len(self.entries)>=self.cap:return out
        try:g,r,path,cs=self.control(p)
        except Invalid:return out
        for i in (None,*range(min(len(cs.args),2))):
            if len(self.entries)>=self.cap:break
            parts=[a.symbol(g.op),r,path,a.atom(len(cs.args))]
            if i is not None:
                try:cg,cr,cp,cc=self.control(cs.args[i])
                except Invalid:continue
                parts.extend((a.atom(i),a.symbol(cg.op),cr,cp,a.atom(len(cc.args))))
            key=a.seq(*parts)
            if key in self.keys:continue
            if key not in self.examples:
                if len(self.examples)<self.cap*4:self.examples[key]=p
                continue
            old=self.examples[key]
            if old is p:continue
            try:
                e0,controls=self.cut(old,i)
                e1,controls1=self.cut(p,i)
                if controls!=controls1:continue
                examples=(e0.args,e1.args)
                inferred=I.Infer(a,examples,controls).rule()
                for e in examples:I.rehearse(a,inferred,e)
                name=inferred.args[0]
                if name in self.dispatch.names:
                    self.keys.add(key);continue
                self.dispatch.admit(inferred)
            except (Invalid,I.CannotInduce,V.Mismatch,V.Unbound,AssertionError):
                continue
            entry=a.call('definition/program-origin',inferred,e0,e1,key)
            self.entries.append(entry);self.keys.add(key)
            self.hits[name]=0;self.failures[name]=0;self.validated[name]=set()
            out.append(entry)
        return out
    def refresh(self,r):
        a=self.a
        h=r.args[1].args[0].atom
        # V197 exact finite subsets over *structural definitions*, not a mathematical domain.
        rows=list(self.dispatch.index.get(h,()))
        rows.sort(key=lambda q:(-self.hits[q.args[0]],self.failures[q.args[0]],q.args[0].atom))
        rows=rows[:6]
        candidates=[dict(scheme=a.pack(q)) for q in rows]
        hits=[self.validated[q.args[0]] for q in rows]
        chosen,report=PF.select_portfolio(candidates,hits)
        self.m.pay('portfolio_subset',report['trials'])
        self.portfolios[h]=tuple(rows[j].args[0] for j in report['selected'])
        return dict(head=h,selected=[n.atom for n in self.portfolios[h]],trials=report['trials'],covered=report['covered'])
    def candidates(self,g):
        # Exact prior successes and failures are validation telemetry, not math
        # routing. Candidate order remains deterministic and all are eligible.
        rows=self.dispatch.candidates(g)
        preferred=self.portfolios.get(g.op,())
        return tuple(sorted(rows,key=lambda r:(0 if r.args[0] in preferred else 1,self.failures[r.args[0]]-self.hits[r.args[0]],-self.hits[r.args[0]],r.args[0].atom)))
    def record(self,r,success):
        n=r.args[0]
        (self.hits if success else self.failures)[n]+=1
        if success:
            self.validation_id+=1;self.validated[n].add(self.validation_id)
            return self.refresh(r)
        return None
    def snapshot(self):
        a=self.a
        return a.call('library/program-state',a.seq(*self.entries),a.seq(*(a.seq(k,p) for k,p in self.examples.items())),
                      a.seq(*(a.seq(n,a.atom(self.hits[n]),a.atom(self.failures[n]),a.datum(tuple(sorted(self.validated[n])))) for n in self.hits)),a.seq(*sorted(self.keys,key=lambda x:repr(a.pack(x)))),a.atom(self.validation_id),a.seq(*(a.seq(a.symbol(h),a.seq(*names)) for h,names in self.portfolios.items())))
    @classmethod
    def restore(cls,a,m,cap,wire):
        obj=cls(a,m,cap);entries,examples,stats,keys,vid,portfolios=O.need(wire,'library/program-state',6)
        if len(entries.args)>cap:raise Invalid('program library cap')
        for entry in entries.args:
            r,e0,e1,k=O.need(entry,'definition/program-origin',4)
            obj.dispatch.admit(r);obj.entries.append(entry)
        obj.examples={e.args[0]:e.args[1] for e in examples.args}
        obj.keys=set(keys.args)
        for q in stats.args:
            n,h,f,v=q.args
            if n not in obj.dispatch.names:raise Invalid('foreign program statistic')
            obj.hits[n]=h.atom;obj.failures[n]=f.atom;obj.validated[n]=set(a.value(v))
        if set(obj.hits)!=obj.dispatch.names:raise Invalid('program statistics')
        obj.validation_id=vid.atom;obj.portfolios={q.args[0].atom:tuple(q.args[1].args) for q in portfolios.args}
        return obj
