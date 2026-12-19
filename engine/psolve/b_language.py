"""CP83. Learn reversible coordinates, higher-order folds and search procedures."""
from collections import Counter
from itertools import product
from .b_generations import O,U,C,L,Q,Invalid,ground,certify
from .b_relations import identity,symbols


def substitute(a,p,x,y):
    if p.op=='lab/read':
        return (x,y)[p.args[0].atom]
    if p.op=='lab/constant':
        return p
    return a.call(p.op,*(substitute(a,z,x,y) for z in p.args))


def invent(a,m):
    """Synthesize both directions. Keep the first encoder per decoder family
    and orientation modulo commutation of addition and multiplication."""
    x,y=[a.call('lab/read',a.atom(i)) for i in range(2)]
    space=[a.call(op,*args) for op in L.OPS for args in [(x,y),(y,x)]
           if args==(x,y) or op in ('sub','div')]
    for e in space:
        for d in space:
            left=substitute(a,d,x,e)
            right=substitute(a,e,x,d)
            g=identity(m,left,y)
            if g is None:
                continue
            h=identity(m,right,y)
            if h is not None:
                yield a.call('lang/pair',e,d,a.datum((g,h)))
                break


def chain(r):
    if r.op=='lang/one':
        return O.need(r,'lang/one',1)
    p,q=O.need(r,'lang/then',2)
    return chain(p)+chain(q)


def transform(m,rule,data):
    seeds=[]
    for pair in chain(rule):
        seeds.append(data[0])
        data=tuple(L.run(m,pair.args[0],z) for z in zip(data,data[1:]))
    return seeds,data


def apply(a,rule,seeds,body):
    """Instantiate an abstractor with an arbitrary program and initial values."""
    for pair,s in reversed(list(zip(chain(rule),seeds,strict=True))):
        body=a.call('lang/fold',pair,a.atom(s),body)
    return body


def execute(a,m,p,n,proofs=None,replay=False):
    """Reconstruct every edge from the model. Never trust a recorded step value."""
    if n<1:
        raise Invalid('empty prediction')
    def edge(expr,args):
        v=L.run(m,expr,args)
        if replay:
            goal=a.call('term/eq',ground(a,m,expr,args),Q.const(a,v))
            C.replay(a,m,C.task(a,goal),a.unpack(next(proofs)))
        elif proofs is not None:
            proofs.append(certify(a,m,expr,(*args,v)))
        return v
    if p.op!='lang/fold':
        return [edge(p,(i,)) for i in range(n)]
    pair,seed,body=O.need(p,'lang/fold',3)
    out=[seed.atom]
    if n>1:
        for code in execute(a,m,body,n-1,proofs,replay):
            out.append(edge(pair.args[1],(out[-1],code)))
    return out


def terminal(a,m,data,width):
    # Constants are proposed from the first observation only.
    atoms=[a.call('lab/read',a.atom(0))]
    atoms.extend(a.call('lab/constant',a.atom(k)) for k in dict.fromkeys((1,2,data[0])))
    rows=[(i,) for i in range(len(data))]
    for i,(p,v) in enumerate(L.closure(a,m,atoms,rows)):
        if v==data:
            return p
        if i+1>=width:
            return None


def features(data):
    """Candidate objective functions. Lower values indicate simpler residuals."""
    return (len(set(data)),sum(x.denominator!=1 for x in data),
            sum(abs(x.numerator).bit_length()+x.denominator.bit_length() for x in data),
            sum(x!=y for x,y in zip(data,data[1:])),len(data))


class Academy:
    def __init__(self,a,m):
        self.a,self.m=a,m
        self.rules=[a.call('lang/one',p) for p in invent(a,m)]
        self.trials=[]
        self.models=[]
        self.laws=[]
        self.agenda=[]
        self.inquiries=[]
        self.generation=0

    def save(self):
        a=self.a
        return a.pack(a.call('lang/state',a.atom(self.generation),
                             *(a.seq(*z) for z in (self.rules,self.trials,self.models,self.laws,self.agenda,self.inquiries))))

    @classmethod
    def load(cls,a,m,wire):
        g,*parts=O.need(a.unpack(wire),'lang/state',7)
        s=cls.__new__(cls)
        s.a,s.m,s.generation=a,m,g.atom
        s.rules,s.trials,s.models,s.laws,s.agenda,s.inquiries=[list(z.args) for z in parts]
        return s

    def objective(self):
        # Learn a signed ranking criterion by agreement with within-task
        # outcomes. No votes from ties or unattempted experiments.
        votes=Counter()
        credit=Counter()
        for trial in self.trials:
            win,rows=trial.args
            for r,f in (b.args for b in rows.args):
                self.m.pay('compare_history')
                if r is win:
                    credit[r]+=1
                    for other,z in (b.args for b in rows.args):
                        if other is r:
                            continue
                        for i,(x,y) in enumerate(zip(f.args,z.args)):
                            self.m.pay('compare_goal')
                            votes[i]+=(x.atom<y.atom)-(x.atom>y.atom)
        index=max(votes,key=lambda i:abs(votes[i]),default=0)
        sign=(votes[index]>0)-(votes[index]<0)
        return self.a.call('lang/minimize',self.a.atom(index),self.a.atom(sign)),credit

    def propose(self,once=False,meta=True):
        """Induce new procedures by composing demonstrated procedures.
        Successful composites are themselves legal operands next wave."""
        a=self.a
        base=[r for r in self.rules if r.op=='lang/one']
        rules=list(base if once else self.rules)
        if not once:
            wins=list(dict.fromkeys(t.args[0] for t in self.trials if t.args[0].op))
            known={chain(r) for r in rules}
            for p in wins:
                for q in wins:
                    self.m.pay('compose')
                    key=chain(p)+chain(q)
                    if len(key)<=4 and key not in known:
                        known.add(key)
                        rules.append(a.call('lang/then',p,q))
            if meta:
                # Equal subtrees in distinct demonstrations become a shared
                # procedure variable. Reinstantiate the learned schema.
                for schema in self.schemas():
                    for arg in dict.fromkeys(base+wins):
                        candidate=self.instantiate(schema,arg)
                        key=chain(candidate)
                        if len(key)<=4 and key not in known:
                            known.add(key)
                            rules.append(candidate)
        return rules

    def schemas(self):
        a=self.a
        examples=list(dict.fromkeys(t.args[0] for t in self.trials
                                    if t.args[0].op=='lang/then'))
        def generalize(x,y):
            self.m.pay('generalize')
            if x is y:
                return x
            if x.op==y.op=='lang/then':
                return a.call('lang/then',*(generalize(u,v) for u,v in zip(x.args,y.args)))
            return a.call('lang/variable')
        found=[]
        for j,x in enumerate(examples):
            for y in examples[:j]:
                schema=generalize(x,y)
                if schema in found:
                    continue
                if all(any(self.instantiate(schema,arg) is goal for arg in self.rules)
                       for goal in (x,y)):
                    found.append(schema)
        return found

    def instantiate(self,schema,arg):
        if schema.op=='lang/variable':
            return arg
        if schema.op=='lang/one':
            return schema
        return self.a.call('lang/then',*(self.instantiate(z,arg) for z in schema.args))

    def systematic(self,data,width):
        base=[r for r in self.rules if r.op=='lang/one']
        for depth in range(1,min(4,len(data)-4)+1):
            for path in product(base,repeat=depth):
                r=path[0]
                for child in path[1:]:
                    r=self.a.call('lang/then',r,child)
                try:
                    seeds,values=transform(self.m,r,data)
                    body=terminal(self.a,self.m,values,width)
                    if body is not None:
                        p=apply(self.a,r,seeds,body)
                        if tuple(execute(self.a,self.m,p,len(data)))==data:
                            return p
                except Invalid:
                    continue


    def solve(self,data,mode='full',learn=False,width=10):
        a,m=self.a,self.m
        if len(data)<5:
            raise Invalid('too few observations')
        data=tuple(data)
        if mode in ('beam','guided','narrow'):
            guided=mode=='guided'
            if guided:
                goal,credit=self.objective()
                index,sign=[x.atom for x in goal.args]
                prefixes=Counter()
                for r,count in credit.items():
                    for j in range(1,len(chain(r))+1):
                        prefixes[chain(r)[:j]]+=count
            def rank(item):
                path,_,z=item
                if guided:
                    return sign*features(z)[index],-prefixes[chain(path)]
                return features(z)[2]
            # The guided variant learns the ranking and prefix preference.
            p=terminal(a,m,data,width)
            if p:
                return p
            frontier=[(None,[],data)]
            for depth in range(1,min(len(data)-4,4)+1):
                pool=[]
                for parent,prior,v in frontier:
                    for r in self.rules:
                        if r.op!='lang/one':
                            continue
                        try:
                            seeds,z=transform(m,r,v)
                        except Invalid:
                            continue
                        path=a.call('lang/then',parent,r) if parent else r
                        m.pay('feature',5*len(z))
                        pool.append((path,prior+seeds,z))
                frontier=sorted(pool,key=rank)[:4 if mode=='beam' else 2]
                for path,seeds,z in frontier:
                    body=terminal(a,m,z,width)
                    if body:
                        p=apply(a,path,seeds,body)
                        try:
                            if tuple(execute(a,m,p,len(data)))==data:
                                return p
                        except Invalid:
                            pass
            return None
        if mode in ('scalar','exhaustive'):
            p=terminal(a,m,data,width)
            if p or mode=='scalar':
                return p
            return self.systematic(data,width)
        rules=self.propose(mode=='once',mode!='no_schema')
        if learn:
            self.rules=rules
        goal,credit=self.objective() if mode in ('full','no_schema','once','directed') else (a.datum((0,0)),Counter())
        i,sign=(z.atom for z in goal.args)
        options=[]
        for order,r in enumerate(rules):
            if len(chain(r))>len(data)-4:
                continue
            try:
                seeds,values=transform(m,r,data)
            except Invalid:
                continue
            m.pay('feature',5*len(values))
            f=features(values)
            options.append(((sign*f[i],len(chain(r)),-credit[r],order),r,seeds,values,f))
        tried=[]
        winner=a.atom(None)
        model=terminal(a,m,data,width)
        best=999
        if model is None:
            for _,r,seeds,values,f in sorted(options):
                tried.append(a.seq(r,a.datum(f)))
                body=terminal(a,m,values,width)
                if body is None:
                    continue
                candidate=apply(a,r,seeds,body)
                try:
                    if tuple(execute(a,m,candidate,len(data)))!=data:
                        continue
                except Invalid:
                    continue
                size=1 if body.op in ('lab/read','lab/constant') else 3
                if size<best:
                    model,winner,best=candidate,r,size
                if learn and best>1:
                    continue
                break
        if learn:
            self.trials.append(a.call('lang/trial',winner,a.seq(*tried)))
            if model is not None:
                self.models.append(model)
            elif mode=='directed':
                self.agenda.append(a.datum(data))
        return model

    def investigate(self):
        """Choose an unsolved observation and a new coordinate jointly.
        Promote an answer only after reconstructing the parent problem."""
        a,m=self.a,self.m
        goal,credit=self.objective()
        i,sign=(v.atom for v in goal.args)
        proposals=[]
        for task in self.agenda:
            data=a.value(task)
            for r in self.rules:
                if r.op!='lang/one':
                    continue
                try:
                    seeds,z=transform(m,r,data)
                except Invalid:
                    continue
                if any(old.args[:2]==(task,r) for old in self.inquiries):
                    continue
                m.pay('feature',5*len(z))
                proposals.append(((sign*features(z)[i],-credit[r]),task,r,seeds,z))
        if not proposals:
            return
        _,task,r,seeds,z=min(proposals,key=lambda q:q[0])
        body=self.solve(z,'full',learn=True)
        result=a.atom(None)
        if body:
            p=apply(a,r,seeds,body)
            try:
                ok=tuple(execute(a,m,p,len(z)+1))==a.value(task)
            except Invalid:
                ok=False
            if ok:
                result=p
                self.models.append(p)
                self.agenda.remove(task)
                child=self.trials[-1].args[0]
                if child.op and len(chain(child))<4:
                    combined=a.call('lang/then',r,child)
                    if all(chain(x)!=chain(combined) for x in self.rules):
                        self.rules.append(combined)
                    self.trials.append(a.call('lang/trial',combined,a.seq()))
        self.inquiries.append(a.call('lang/inquiry',task,r,goal,a.datum(z),result))

    def theorize(self):
        """Mine laws on the updates actually used. Test interchange of two
        actions and composition into one action with a derived parameter."""
        a,m=self.a,self.m
        actions={}
        for model in self.models:
            while model.op=='lang/fold':
                pair,seed,model=model.args
                if model.op=='lab/constant' and type(model.args[0].atom) is int:
                    x=a.call('lab/read',a.atom(0))
                    action=substitute(a,pair.args[1],x,model)
                    actions[action]=None
        self.laws=[]
        for p in actions:
            for q in actions:
                left=substitute(a,p,q,q)
                for right in dict.fromkeys([substitute(a,q,p,p),*actions]):
                    if left is right:
                        continue
                    try:
                        guards=identity(m,left,right)
                    except Invalid:
                        continue
                    if guards is not None:
                        self.laws.append(a.call('lang/law',left,right,a.datum(guards)))
