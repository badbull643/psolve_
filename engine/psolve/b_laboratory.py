"""CP81. Learn executable representations and generators of experiments.

A search program edits the observation sites of another B program. Its
operand is a scalar expression enumerator. A coordinate is a unary program
over the observed value, elementary constants and input literals. No site
has a built-in inverse, slope rule or rational solution method.
"""
from collections import Counter
from . import base_objects as O, scoped_proof as C, proof_rules as Q
from . import universal_discovery as U, b_interventions as IV, elementary as E
from .program_kernel import Invalid

OPS = tuple(k for k,v in E.SIGNATURES.items() if v == ('NN','N'))


def term_value(a,m,node,variable,x):
    m.pay('lab_read')
    if node is variable:
        return x
    if node.op=='term/const':
        return Q.literal(a,node)
    if node.op[5:] not in OPS:
        raise Invalid('not an elementary scalar')
    return U.step(m,node.op[5:],tuple(term_value(a,m,z,variable,x) for z in node.args))


class Problem:
    """Expose a unary function, an observed output and explicit literal ports."""
    def __init__(self,a,m,t):
        self.a,self.m,self.t=a,m,t
        g,c=C.validate_task(a,t)
        if c is not C.empty(a):
            raise Invalid('expected closed task')
        self.x,domain,body=O.need(g,'term/exists',3)
        lhs,rhs=O.need(body,'term/eq',2)
        self.idx=int(any(z is self.x for _,z in Q.sites(rhs)))
        self.expr,y=(lhs,rhs) if self.idx==0 else (rhs,lhs)
        self.y=U.scalar_eval(a,m,y)
        self.literals=[]
        for _,node in Q.sites(self.expr):
            m.pay('lab_site')
            if node.op=='term/const':
                self.literals.append(Q.literal(a,node))
        self.cache={}

    def f(self,x):
        self.m.pay('lab_function')
        if x not in self.cache:
            self.cache[x]=term_value(self.a,self.m,self.expr,self.x,x)
        return self.cache[x]

    def question(self,x):
        a,m=self.a,self.m
        y=self.f(x)
        if y==self.y:
            raise Invalid('original observation')
        g=Q.replace_at(a,self.t.args[0],(2,1-self.idx),Q.const(a,y))
        t=C.task(a,g)
        p=IV.prove(a,m,t,x)
        return t,p,y


def run(m,p,values,cache=None):
    m.pay('lab_instruction')
    if cache is not None and p in cache:
        return cache[p]
    if p.op=='lab/read':
        i,=p.args
        if type(i.atom) is not int or not 0<=i.atom<len(values):
            raise Invalid('bad port')
        v=values[i.atom]
    elif p.op=='lab/constant':
        v=p.args[0].atom
    elif p.op in OPS:
        v=U.step(m,p.op,tuple(run(m,q,values,cache) for q in p.args))
    else:
        raise Invalid('unknown instruction')
    if cache is not None:
        cache[p]=v
    return v


def closure(a,m,atoms,rows):
    """Enumerate scalar programs by expression size with vector aliasing."""
    levels=[[]]
    seen=set()
    size=0
    while True:
        m.pay('lab_level')
        size+=1
        level=[]
        if size==1:
            for p in atoms:
                try:
                    v=tuple(run(m,p,row) for row in rows)
                except Invalid:
                    continue
                if v not in seen:
                    seen.add(v)
                    level.append((p,v))
                    yield p,v
        else:
            for i in range(1,size):
                for l,lv in levels[i]:
                    for r,rv in levels[size-i]:
                        for op in OPS:
                            m.pay('lab_enum')
                            try:
                                v=tuple(U.step(m,op,pair) for pair in zip(lv,rv))
                            except Invalid:
                                continue
                            if v not in seen:
                                seen.add(v)
                                p=a.call(op,l,r)
                                level.append((p,v))
                                yield p,v
        levels.append(level)
        if not level and not any(levels[1:]):
            return


class Lab:
    """One persistent library. All emitted programs are proposals only."""
    def __init__(self,a,m,mode='full'):
        self.a,self.m,self.mode=a,m,mode
        self.programs=[]
        self.generators=[]
        self.outcomes=Counter()
        self.expense=Counter()
        self.events=[]
        self.uses=Counter()
        self.depth={}
        self.read=lambda i:a.call('lab/read',a.atom(i))
        self.zero=a.call('lab/constant',a.atom(0))
        self.one=a.call('lab/constant',a.atom(1))

    def lift(self,p):
        """Abstract sets of read sites into shared holes. Both the template
        and its search instruction are B objects inferred from the trace."""
        a,m=self.a,self.m
        sites=[]
        def collect(q):
            m.pay('lab_collect')
            if q.op=='lab/read':
                if q not in sites:
                    sites.append(q)
            else:
                for child in q.args:
                    collect(child)
        collect(p)
        def mark(q,selected):
            m.pay('lab_lift')
            if q in selected:
                return a.call('lab/hole',q)
            if q.op in ('lab/read','lab/constant'):
                return q
            return a.call(q.op,*(mark(child,selected) for child in q.args))
        # Shared edits and single-role edits are competing generalizations.
        for group in dict.fromkeys([tuple(sites),*((x,) for x in sites)]):
            if group:
                yield a.call('lab/search',mark(p,group),a.seq(*group))

    def instantiate(self,job,coord):
        a,m=self.a,self.m
        template,group=O.need(job,'lab/search',2)
        def go(q,replace=None):
            m.pay('lab_instantiate')
            if q.op=='lab/hole':
                return go(coord,q.args[0])
            if q.op=='lab/read':
                if replace is None:
                    return q
                return replace if q.args[0].atom==0 else q
            if q.op=='lab/constant':
                return q
            return a.call(q.op,*(go(x,replace) for x in q.args))
        return go(template)

    def record(self,p,source,job=None):
        if p in self.programs or self.mode=='cold':
            return
        self.m.pay('lab_record')
        generation=0 if job is None else self.depth[job]+1
        new=[]
        if self.mode not in ('passive','coordinates','raw') and (self.mode!='once' or generation==0):
            for j in self.lift(p):
                if j not in self.depth:
                    new.append(j)
        wire=self.a.pack(p)
        self.programs.append(p)
        self.depth[p]=generation
        for j in new:
            self.generators.append(j)
            self.depth[j]=generation
        self.events.append(dict(kind='acquire',program=wire,generation=generation,source=source))

    def inputs(self,problem,y):
        if self.mode=='raw':
            return (y,None,None,*problem.literals)
        return (y,problem.f(0),problem.f(1),*problem.literals)

    def score(self,j):
        return (1+self.outcomes[j])/(1000+self.expense[j])

    def candidates(self,problem,rows):
        a,m=self.a,self.m
        if self.mode=='raw':
            atoms=[self.read(0),self.one]+[self.read(i) for i in range(3,len(rows[0]))]
        elif self.mode=='coordinates':
            atoms=[self.read(i) for i in range(len(rows[0]))]+[self.one]
        else:
            atoms=[self.read(i) for i in range(3)]+[self.one]
        # Interleave learned searches. The closure produces an open-ended
        # sequence of coordinates over data and observed literal ports.
        if self.generators:
            obs=[(x,*row[1:]) for row in rows for x in row[:3]]
            terms=[self.read(0),self.one,self.zero]
            if self.mode!='no_ports':
                terms.extend(self.read(i) for i in range(3,len(rows[0])))
            jobs=list(self.generators)
            m.pay('lab_order',len(jobs)*len(jobs).bit_length())
            if self.mode!='fixed':
                jobs.sort(key=self.score,reverse=True)
            for coord,_ in closure(a,m,terms,obs):
                if coord is self.read(0):
                    continue
                for j in jobs:
                    before=m.paid
                    try:
                        yield self.instantiate(j,coord),j,coord
                    finally:
                        self.expense[j]+=m.paid-before
        else:
            for p,_ in closure(a,m,atoms,rows):
                yield p,None,None

    def solve(self,t,learn=True):
        """Retain completed root evidence even if further research hits cap."""
        self.pending_delivery=None
        if not learn:
            self.m.pay('lab_freeze',1+len(self.outcomes)+len(self.expense)+len(self.uses))
            saved=self.outcomes.copy(),self.expense.copy(),self.uses.copy()
        try:
            return self._solve(t,learn)
        except U.Exhausted:
            return self.pending_delivery
        finally:
            if not learn:
                self.outcomes,self.expense,self.uses=saved
            self.pending_delivery=None

    def _solve(self,t,learn):
        a,m=self.a,self.m
        problem=Problem(a,m,t)
        try:
            inputs=self.inputs(problem,problem.y)
        except Invalid:
            return None

        def deliver(p,source,job=None,coord=None):
            v=run(m,p,inputs)
            if not E.integer_literal(v) or problem.f(v)!=problem.y:
                raise Invalid('prediction rejected')
            cert=IV.prove(a,m,t,v)
            C.replay(a,m,t,cert)
            return dict(task=a.pack(t),proof=a.pack(cert),program=a.pack(p),source=source,
                        job=a.pack(job) if job else None,coordinate=a.pack(coord) if coord else None)
        for p in self.programs:
            try:
                result=deliver(p,'reuse')
                self.uses[p]+=1
                return result
            except Invalid:
                pass
        # Active questions are deferred until all prior predictions miss.
        rows=[inputs]
        tests=[]
        tried=set()
        def epochs():
            # A counterexample splits an observational equivalence class.
            # Start a fresh closure so a discarded alternative can reappear.
            while True:
                epoch=len(rows)
                for item in self.candidates(problem,list(rows)):
                    yield item
                    if len(rows)!=epoch:
                        break
                else:
                    return
        for p,j,coord in epochs():
            m.pay('lab_candidate')
            if p in tried:
                continue
            tried.add(p)
            try:
                for row,x in tests:
                    if run(m,p,row)!=x:
                        raise Invalid('probe mismatch')
                result=deliver(p,'search' if j else 'primitive',j,coord)
            except Invalid:
                continue
            self.pending_delivery=result
            if learn and self.mode not in ('cold','passive','unguided') and not tests:
                # Choose an intervention where the candidate disagrees with a
                # plausible shortcut. The generated fact needs its own proof.
                best=None
                for x in dict.fromkeys([2,3,*problem.literals]):
                    m.pay('lab_direction')
                    if not E.integer_literal(x) or x in (0,1):
                        continue
                    try:
                        y=problem.f(x)
                        if y==problem.y:
                            continue
                        row=self.inputs(problem,y)
                        try:
                            prediction=run(m,p,row)
                        except Invalid:
                            prediction=None
                        priority=(prediction!=x,sum(v!=x for v in row))
                        if self.mode=='fixed':
                            priority=(0,0)
                        if best is None or priority>best[0]:
                            best=priority,x,row
                    except Invalid:
                        pass
                if best:
                    _,x,row=best
                    try:
                        question,proof,y=problem.question(x)
                        self.events.append(dict(kind='probe',parent=a.pack(t),task=a.pack(question),
                                                proof=a.pack(proof),candidate=a.pack(p)))
                        tests.append((row,x))
                        rows.append(row)
                        if run(m,p,row)!=x:
                            continue
                    except Invalid:
                        if tests:
                            continue
            if j:
                self.outcomes[j]+=1
            if learn:
                self.record(p,result['source'],j)
            return result
        return None
