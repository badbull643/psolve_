"""V178 typed, named syntax growth + V128 observed vector-hole abstraction.

No carrier iteration or mathematical value evaluation. Fair round-robin
over operation/partition branches, then progression by structural cost.
New definitions come only from distinct already checked proof episodes of
membership or numeric comparisons, using explicit literal subtree sites. A named call is transparently expanded into elementary syntax for
the existing checker; the generator itself does not evaluate that syntax.
"""
from collections import deque
from . import elementary as E, proof_rules as Q, base_objects as O, definition_growth as D, scoped_proof as C
from .grammar_budget import comps
from .program_kernel import Invalid
from .residual_unified import Stop

class Growth:
    def __init__(self,a,m,root,max_cost,max_terms):
        self.a,self.m,self.root=a,m,root
        self.max_cost,self.max_terms=max_cost,max_terms
        self.layers=[[] for _ in range(max_cost+1)]
        self.pool=[];self.seen=set();self.k=1;self.jobs=deque();self.derived_jobs=deque();self.turn=0;self.done=False
        self.defs={};self.provenance=[];self.examples={};self.used={};self.origins={}
        self.ops={op:2 for op,(ins,out) in E.SIGNATURES.items() if out=='N' and ins=='NN'}
        self.events=[]
        self.deferred=deque();self.direct_ticks=0;self.repeat={};self.trials=[];self.trials_dropped=0
        self.acquisitions={};self.use_evidence={};self.use_dropped=0
        for v in (0,1):self.admit(Q.const(a,v),0)
        for _,t in Q.sites(root):
            m.pay('syntax_seed_site')
            # V184 all supported literal subtrees, not supplied solution
            # features. Type-check syntax only; no numerical evaluation.
            try:
                if C.numeric_syntax(a,m,t):self.admit(t,0)
            except Invalid:continue
        self.new_layer()
    def admit(self,t,k):
        self.m.pay('syntax_candidate')
        if t in self.seen:return False
        if len(self.pool)>=self.max_terms:raise Stop('syntax term cap')
        self.seen.add(t);self.layers[k].append(t);self.pool.append(t)
        return True
    def add_jobs(self,op):
        if self.k>self.max_cost:return
        for split in comps(self.k-1,self.ops[op]):
            self.m.pay('grammar_partition')
            if all(self.layers[i] for i in split):
                (self.derived_jobs if op in self.defs else self.jobs).append((op,split,0))
    def new_layer(self):
        for op in self.ops:self.add_jobs(op)
    def release_debt(self):
        """V183 retained cursor and bounded recheck, no retired route."""
        a=self.a
        for _ in range(len(self.deferred)):
            op,split,index,due=self.deferred.popleft()
            self.m.pay('grammar_debt_check')
            if self.direct_ticks>=due or not self.jobs:
                self.derived_jobs.append((op,split,index))
                self.repeat[(op,split)]=0
                self.events.append(dict(status='grammar_route_reopened',definition=op,layer=self.k,
                    cursor=index,direct_ticks=self.direct_ticks,paid=self.m.paid))
            else:self.deferred.append((op,split,index,due))

    def record_trial(self,op,split,index,args,t,outcome,before):
        a=self.a;m=self.m;paid=m.paid-before
        m.pay('grammar_trial_record')
        row=a.call('evidence/grammar-trial',a.symbol(op),a.datum((self.k,split,index)),
                   a.seq(*args),t,a.symbol(outcome),a.atom(paid))
        if len(self.trials)<self.max_terms:self.trials.append(row)
        else:self.trials_dropped+=1
        return row

    def next(self):
        a=self.a;m=self.m
        while not self.done:
            m.pay('grammar_cursor')
            if self.k>self.max_cost:self.done=True;return None
            self.release_debt()
            if not self.jobs and not self.derived_jobs:
                if self.deferred:raise Invalid('deferred grammar cursor not reopened')
                self.k+=1;self.repeat.clear()
                if self.k<=self.max_cost:self.new_layer()
                continue
            # Fairness across primitive and acquired grammar groups regardless
            # of the number of new definitions. Neither starves the other.
            use_derived=bool(self.derived_jobs) and (not self.jobs or self.turn==1)
            queue=self.derived_jobs if use_derived else self.jobs
            before=m.paid
            op,split,index=queue.popleft()
            self.turn=0 if use_derived else 1
            if not use_derived:self.direct_ticks+=1
            lists=tuple(self.layers[i] for i in split);n=1
            for xs in lists:n*=len(xs)
            if index>=n:continue
            addresses=[];q=index
            for xs in reversed(lists):
                q,r=divmod(q,len(xs));addresses.append(r)
            args=tuple(xs[i] for xs,i in zip(lists,reversed(addresses)))
            if op in self.defs:
                body=self.defs[op]['body']
                # V178 expansion cap is structural, independent of numeric values.
                if D.expanded_size(body,args,m)>D.MAX_EXPANSION:
                    if index+1<n:queue.append((op,split,index+1))
                    self.repeat[(op,split)]=0
                    self.record_trial(op,split,index,args,a.atom(None),'expansion-cap',before)
                    continue
                t=D.as_b(a,body,args)
            else:t=a.call('term/'+op,*args)
            is_new=self.admit(t,self.k)
            if op in self.defs:
                outcome='new-exact-syntax' if is_new else 'exact-repeat'
                retain=len(self.trials)<self.max_terms
                row=self.record_trial(op,split,index,args,t,outcome,before)
                key=(op,split);self.repeat[key]=0 if is_new else self.repeat.get(key,0)+1
                # Two actual repeat probes, then preserve the next cursor
                # and give direct syntax two tickets before rechecking.
                # No permanent removal, no sample or numeric-value dedup.
                if index+1<n and self.repeat[key]>=2 and self.jobs and retain:
                    self.deferred.append((op,split,index+1,self.direct_ticks+2))
                    self.events.append(dict(status='grammar_route_deferred',definition=op,
                        layer=self.k,cursor=index+1,direct_ticks=self.direct_ticks,
                        trial=a.pack(row),paid=m.paid))
                elif index+1<n:queue.append((op,split,index+1))
            elif index+1<n:queue.append((op,split,index+1))
            if is_new:
                if op in self.defs:
                    self.used[op]+=1
                    origin=a.call('grammar/invocation',a.symbol(op),a.seq(*args),t)
                    self.origins[t]=origin
                    self.events.append(dict(status='grammar_definition_invoked',definition=op,invocation=a.pack(origin),paid=m.paid))
                return t
        return None
    def get(self,i):
        while len(self.pool)<=i:
            t=self.next()
            if t is None:return None
        return self.pool[i]
    def example(self,p,path,t):
        return self.a.call('grammar/example',p,self.a.datum(path),t)

    def example_parts(self,e):
        a=self.a
        p,path,t=O.need(e,'grammar/example',3)
        g=O.need(p,'proof/step',4)[0]
        if Q.at(g,a.value(path)) is not t:raise Invalid('foreign grammar example site')
        return p,t

    def validate_origin_shape(self,body,arity,first,second):
        p,t=self.example_parts(first);q,u=self.example_parts(second)
        if p is q or t is u:raise Invalid('duplicate source episode')
        vectors={}
        def walk(b,l,r):
            if b[0]=='arg':
                index=b[1]
                if l.op!='term/const' or r.op!='term/const' or not 0<=index<arity:raise Invalid('foreign source hole')
                if E.sort(Q.literal(self.a,l))!='N' or E.sort(Q.literal(self.a,r))!='N':raise Invalid('foreign source sort')
                pair=(l,r)
                if index in vectors:
                    if vectors[index]!=pair:raise Invalid('inconsistent source hole')
                else:
                    if index!=len(vectors) or pair in vectors.values():raise Invalid('noncanonical source hole')
                    vectors[index]=pair
                return
            if b[0]!='op' or l.op!='term/'+b[1] or r.op!=l.op or len(l.args)!=len(b)-2 or len(r.args)!=len(l.args):
                raise Invalid('foreign source body')
            for child,x,y in zip(b[2:],l.args,r.args):walk(child,x,y)
        walk(body,t,u)
        if len(vectors)!=arity:raise Invalid('missing source holes')

    def observe(self,p):
        """V184 literal subtrees of checked statements; V178 two episodes.

        Each named numeric syntax body abstracts all terminal literals.
        This is syntax acquisition, never generalised mathematical truth.
        """
        a=self.a;m=self.m;before=m.paid
        goal,rule,payload,children=O.need(p,'proof/step',4)
        if goal.op not in ('term/member','term/eq','term/ne','term/lt','term/le') or len(self.defs)>=24:return None
        for path,t in Q.sites(goal):
            m.pay('grammar_source_site')
            if not path or t.op=='term/const':continue
            try:
                if not C.numeric_syntax(a,m,t):continue
                shape=D.syntactic_shape(t,m)
                size=0
                for _,_part in Q.sites(t):
                    m.pay('grammar_source_size');size+=1
                if size<5:continue
                key=a.datum(shape);current=self.example(p,path,t)
                old=self.examples.get(key)
                if old is None:
                    if len(self.examples)<96:self.examples[key]=current
                    continue
                prior_proof,prior=self.example_parts(old)
                if prior is t or prior_proof is p:continue
                body,vectors=D.generalize((prior,t),m)
                if D.cost(body)<2 or not vectors or D.count_nodes(body)>D.MAX_BODY:continue
                types=('N',)*len(vectors);out=D.infer(body,types,{})
                if out!='N':raise Invalid('definition sort')
                name=D.name_of(types,out,body)
                if name in self.defs:continue
                flat=D.expanded(body,{})
                for i,source in enumerate((prior,t)):
                    args=tuple(v[i] for v in vectors)
                    if D.as_b(a,flat,args) is not source:raise Invalid('source expansion mismatch')
                Q.replay(a,m,prior_proof.args[0],prior_proof)
                Q.replay(a,m,goal,p)
                origin=a.call('definition/grammar-origin-v212',a.symbol(name),a.datum(body),a.atom(len(types)),old,current)
                self.defs[name]=dict(inputs=types,output=out,body=flat)
                self.provenance.append(origin);self.ops[name]=len(types);self.used[name]=0
                self.add_jobs(name)
                acquired=m.paid-before;m.pay('grammar_acquisition_record')
                self.acquisitions[name]=a.call('evidence/grammar-acquisition',origin,a.atom(acquired))
                return origin
            except Invalid:continue
        return None

    def record_use(self,j,tasks,policy,revision):
        """Record real named witness proof work, distinct from generation.

        Paid own-prefix work does not include all shared child work. Exact
        checked premise reach and bounded outcome are evidence, not a
        counterfactual value or a proof of generalisation.
        """
        if j.kind!='edge':return None
        edge,stage=O.need(j.state,'worklet/edge',2)
        rule,payload,needs=O.need(edge,'agenda/edge',3)
        if rule.atom!='exists-intro' or payload.args[0] not in self.origins:return None
        a=self.a;m=self.m;inv=self.origins[payload.args[0]]
        first=j.key not in self.use_evidence
        if first and len(self.use_evidence)>=self.max_terms:
            m.pay('grammar_use_drop');self.use_dropped+=1;return None
        prefix=tuple(n for n in needs.args[:stage.atom] if n in tasks.memo)
        if len(prefix)!=stage.atom:raise Invalid('named witness reached prefix absent')
        m.pay('grammar_use_record')
        row=a.call('evidence/grammar-use',inv,j.task,j.key,j.state,a.atom(j.spent),
                   a.symbol(j.status),a.seq(*prefix),policy,a.atom(revision))
        self.use_evidence[j.key]=row
        return row if first or j.status=='finished' else None

    def inherit(self,other):
        """Carry only acquired syntax definitions from the same live session.
        New task literal seeds, candidate layers and search state stay fresh."""
        if other.a is not self.a or self.defs or self.provenance:raise Invalid('foreign grammar transfer')
        self.provenance=list(other.provenance);self.examples=dict(other.examples)
        self.acquisitions=dict(other.acquisitions)
        self.defs={k:dict(v) for k,v in other.defs.items()}
        for name,item in self.defs.items():
            self.ops[name]=len(item['inputs']);self.used[name]=0
            self.add_jobs(name)
    def snapshot(self):
        a=self.a
        return a.call('grammar/state',a.seq(*(a.seq(*q) for q in self.layers)),
                      a.datum((self.k,tuple(self.jobs),tuple(self.derived_jobs),self.turn,self.done)),
                      a.seq(*self.provenance),a.seq(*(a.seq(k,p) for k,p in self.examples.items())),
                      a.datum(self.used),a.seq(*self.origins.values()),
                      a.datum((tuple(self.deferred),self.direct_ticks,tuple(self.repeat.items()),self.trials_dropped)),a.seq(*self.trials),
                      a.seq(*self.acquisitions.values()),a.seq(*self.use_evidence.values()),a.atom(self.use_dropped))
    @classmethod
    def restore(cls,a,m,root,max_cost,max_terms,s):
        layers,cursor,prov,examples,used,origins,debt,trials,acquisitions,uses,use_dropped=O.need(s,'grammar/state',11)
        obj=cls.__new__(cls);obj.a,obj.m,obj.root=a,m,root
        obj.max_cost,obj.max_terms=max_cost,max_terms
        obj.layers=[list(x.args) for x in layers.args]
        if len(obj.layers)!=max_cost+1:raise Invalid('foreign grammar depth')
        obj.pool=[t for q in obj.layers for t in q];obj.seen=set(obj.pool)
        if len(obj.seen)!=len(obj.pool) or len(obj.pool)>max_terms:raise Invalid('foreign grammar pool')
        obj.k,jobs,derived,obj.turn,obj.done=a.value(cursor);obj.jobs=deque(jobs);obj.derived_jobs=deque(derived)
        obj.provenance=list(prov.args);obj.examples={q.args[0]:q.args[1] for q in examples.args}
        obj.used=a.value(used);obj.origins={q.args[2]:q for q in origins.args};obj.events=[]
        deferred,obj.direct_ticks,repeats,obj.trials_dropped=a.value(debt)
        obj.deferred=deque(deferred);obj.repeat=dict(repeats);obj.trials=list(trials.args)
        if type(obj.direct_ticks) is not int or obj.direct_ticks<0 or type(obj.trials_dropped) is not int or obj.trials_dropped<0 or len(obj.trials)>max_terms:raise Invalid('grammar evidence state')
        obj.ops={op:2 for op,(ins,out) in E.SIGNATURES.items() if out=='N' and ins=='NN'};obj.defs={}
        for q in obj.provenance:
            name,b,n,p0,p1=O.need(q,'definition/grammar-origin-v212',5)
            name=name.atom;body=a.value(b);types=('N',)*n.atom
            obj.validate_origin_shape(body,n.atom,p0,p1)
            if D.infer(body,types,{})!='N' or D.name_of(types,'N',body)!=name or name in obj.defs:raise Invalid('foreign grammar definition')
            obj.defs[name]=dict(inputs=types,output='N',body=D.expanded(body,{}));obj.ops[name]=len(types)
        if set(obj.used)!=set(obj.defs) or any(op not in obj.ops or len(split)!=obj.ops[op] for op,split,i in (*obj.jobs,*obj.derived_jobs)):raise Invalid('foreign grammar branch')
        for op,split,index,due in obj.deferred:
            if op not in obj.defs or len(split)!=obj.ops[op] or type(index) is not int or index<0 or type(due) is not int or due<0:raise Invalid('foreign grammar debt')
        for row in obj.trials:
            op,where,args,t,outcome,paid=O.need(row,'evidence/grammar-trial',6)
            if op.atom not in obj.defs or args.kind!='tuple' or outcome.atom not in ('new-exact-syntax','exact-repeat','expansion-cap') or type(paid.atom) is not int or paid.atom<0:raise Invalid('foreign grammar observation')
        obj.acquisitions={}
        for row in acquisitions.args:
            origin,paid=O.need(row,'evidence/grammar-acquisition',2)
            name=O.need(origin,'definition/grammar-origin-v212',5)[0].atom
            if name in obj.acquisitions or origin not in obj.provenance or type(paid.atom) is not int or paid.atom<0:raise Invalid('foreign acquisition work')
            obj.acquisitions[name]=row
        if set(obj.acquisitions)!=set(obj.defs):raise Invalid('missing acquisition history')
        obj.use_evidence={};obj.use_dropped=use_dropped.atom
        if type(obj.use_dropped) is not int or obj.use_dropped<0 or len(uses.args)>max_terms:raise Invalid('grammar use history')
        for row in uses.args:
            inv,task,job,state,paid,status,prefix,policy,rev=O.need(row,'evidence/grammar-use',9)
            name,args,t=O.need(inv,'grammar/invocation',3)
            edge,k=O.need(state,'worklet/edge',2);rule,payload,needs=O.need(edge,'agenda/edge',3)
            O.need(task,'task/prove',2);O.need(job,'worklet/id',1)
            if obj.origins.get(t) is not inv or job in obj.use_evidence or rule.atom!='exists-intro' or payload.args!=(t,) or type(k.atom) is not int or not 0<=k.atom<=len(needs.args) or prefix.args!=needs.args[:k.atom] or any(type(z.atom) is not int or z.atom<0 for z in (paid,rev)):
                raise Invalid('foreign grammar use evidence')
            obj.use_evidence[job]=row
        return obj
    def stats(self):return tuple(len(q) for q in self.layers)
