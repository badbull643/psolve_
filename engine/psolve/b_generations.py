"""CP82. Persist B theories and learn which parts of a formula to abstract.

The numeric interpreter and concrete proof checker are inherited. A fitted
model is a conjecture. Its evidence is a set of pointwise certificates.
"""
from collections import Counter
from . import b_laboratory as L
from .b_laboratory import O, U, C, Q, Invalid

LEAVES=('lab/read','lab/constant')


def paths(p,path=()):
    yield path,p
    if p.op not in LEAVES:
        for i,x in enumerate(p.args):
            yield from paths(x,path+(i,))


def difference(m,p,q,path=()):
    """Collect maximal nonmatching sites in two demonstration trees."""
    m.pay('g_align')
    if p is q:
        return []
    if p.op!=q.op or p.op in LEAVES:
        return [(path,q)]
    return [pair for i,(x,y) in enumerate(zip(p.args,q.args))
            for pair in difference(m,x,y,path+(i,))]


def select(a,m,rule,p):
    """An abstractor maps arbitrary syntax to addresses for a shared hole."""
    m.pay('g_select')
    if rule.op=='induce/root':
        return [()]
    if rule.op=='induce/child':
        base,index=rule.args
        i=index.atom
        return [path+(i,) for path in select(a,m,base,p)
                if Q.at(p,path).op not in LEAVES]
    if rule.op=='induce/union':
        return sorted(set().union(*(select(a,m,x,p) for x in rule.args)))
    if rule.op=='induce/reads':
        return [pos for pos,x in paths(p) if x is rule.args[0]]
    raise Invalid('unknown selector')


def fill(a,m,p,positions,value,path=()):
    m.pay('g_fill')
    if path in positions:
        return value
    if p.op in LEAVES:
        return p
    return a.call(p.op,*(fill(a,m,x,positions,value,path+(i,))
                         for i,x in enumerate(p.args)))


def ground(a,m,expr,inputs):
    m.pay('g_ground')
    if expr.op=='lab/read':
        return Q.const(a,inputs[expr.args[0].atom])
    if expr.op=='lab/constant':
        return Q.const(a,expr.args[0].atom)
    if expr.op not in L.OPS:
        raise Invalid('non-scalar expression')
    return a.call('term/'+expr.op,*(ground(a,m,x,inputs) for x in expr.args))


def certify(a,m,p,row):
    goal=a.call('term/eq',ground(a,m,p,row[:-1]),Q.const(a,row[-1]))
    t=C.task(a,goal)
    proof=U.ground_proof(a,m,t)
    C.replay(a,m,t,proof)
    return a.pack(proof)


class Lineage:
    def __init__(self,a,m,mode):
        self.a,self.m,self.mode=a,m,mode
        self.root=a.call('induce/root')
        self.models=[]
        self.rules=[self.root]
        self.credit=Counter()
        self.cost=Counter()
        self.history=[]
        self.generation=0

    def snapshot(self):
        a=self.a
        return a.pack(a.call('generation/state',a.atom(self.mode),a.atom(self.generation),
             a.seq(*self.models),a.seq(*(a.seq(r,a.atom(self.credit[r]),a.atom(self.cost[r]))
             for r in self.rules)),a.seq(*self.history)))

    @classmethod
    def restore(cls,a,m,wire):
        mode,n,models,rules,history=O.need(a.unpack(wire),'generation/state',5)
        self=cls(a,m,mode.atom)
        self.generation=n.atom
        self.models=list(models.args)
        self.rules=[]
        for entry in rules.args:
            r,w,c=entry.args
            self.rules.append(r)
            self.credit[r]=w.atom
            self.cost[r]=c.atom
        self.history=list(history.args)
        return self

    def infer(self,p):
        """Induce a hole-placement operator by reconstructing a later theory.
        Extend only selectors already available at the start of this lesson.
        A single example cannot silently create a missing chain of parents.
        """
        a,m=self.a,self.m
        source=self.rules[:] if self.mode!='once' else [self.root]
        pending={}
        for old in self.models:
            dif=difference(m,old,p)
            if not dif or len({v for _,v in dif})!=1:
                continue
            wanted=[k for k,v in dif]
            if () in wanted:
                continue
            parts=[]
            for k in wanted:
                parent=next((r for r in source if select(a,m,r,old)==[k[:-1]]),None)
                if parent is None:
                    break
                parts.append(a.call('induce/child',parent,a.atom(k[-1])))
            else:
                r=parts[0] if len(parts)==1 else a.call('induce/union',*parts)
                if r in self.rules or r in pending:
                    continue
                sites=select(a,m,r,old)
                if sites==wanted and fill(a,m,old,sites,dif[0][1]) is p:
                    pending[r]=a.call('generation/lesson',a.atom(self.generation),
                                      old,p,r,dif[0][1])
        return pending

    def learn(self,p,job):
        if self.mode=='frozen':
            return
        if job is not None:
            self.credit[job]+=1
        if p in self.models:
            return
        pending=self.infer(p) if self.mode in ('once','full','fifo') else {}
        self.models.append(p)
        self.rules.extend(pending)
        self.history.extend(pending.values())

    def bids(self):
        m=self.m
        m.pay('g_rank',1+len(self.rules)*len(self.rules).bit_length())
        if self.mode=='fifo':
            return self.rules
        return sorted(self.rules,key=lambda r:(1+self.credit[r])/(100+self.cost[r]),reverse=True)

    def atoms(self,n):
        a=self.a
        return [a.call('lab/read',a.atom(i)) for i in range(n)]+[
            a.call('lab/constant',a.atom(i)) for i in (1,2)]

    def hypotheses(self,rows):
        a,m=self.a,self.m
        atoms=self.atoms(len(rows[0]))
        for p in reversed(self.models):
            yield p,None,None,None
        if self.mode not in ('frozen','passive'):
            # CP81-style read groups remain available as a control.
            groups=[a.call('induce/reads',x) for x in atoms if x.op=='lab/read']
            templates=[]
            for rule in self.bids()+groups:
                if rule is self.root:
                    continue
                for p in reversed(self.models):
                    m.pay('g_sites')
                    sites=select(a,m,rule,p)
                    if sites:
                        templates.append((rule,p,sites))
            # Single edits race ordinary closure. Charge every failed proposal.
            # Substitution of named definitions permits composition.
            for value in atoms+list(reversed(self.models)):

                for rule,p,sites in templates:
                    before=m.paid
                    try:
                        yield fill(a,m,p,sites,value),rule,p,value
                    finally:
                        if rule in self.rules:
                            self.cost[rule]+=m.paid-before
        for p,_ in L.closure(a,m,atoms,rows):
            yield p,None,None,None

    def conjecture(self,observations):
        """Counterexamples split observational aliases and restart closure."""
        a,m=self.a,self.m
        basis=list(observations[:2])
        remaining=list(observations[2:])
        rejected=[]
        seen=set()
        while True:
            for p,rule,parent,value in self.hypotheses([r[:-1] for r in basis]):
                m.pay('g_test')
                if p in seen:
                    continue
                seen.add(p)
                def fits(row):
                    try:
                        return L.run(m,p,row[:-1])==row[-1]
                    except (Invalid,IndexError):
                        return False
                if not all(map(fits,basis)):
                    continue
                counter=next((row for row in remaining if not fits(row)),None)
                if counter is None:
                    return p,rule,parent,value,rejected
                basis.append(counter)
                remaining.remove(counter)
                rejected.append(dict(program=a.pack(p),row=counter))
                break
            else:
                return None
