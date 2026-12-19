"""CP37: demand-local typed B construction, without mathematical semantics.

A focus identifies open information, not an equation-solving direction.
All compatible constructor heads and operand orders compete. A collective
source boundary is a syntactic relevance hypothesis, not mathematical
necessity. No candidate is a fact until its consumer checks it.
"""
from itertools import combinations, permutations
from . import base_objects as O, scoped_proof as C, elementary as E
from .program_kernel import Invalid

MAX_VISITS=128
MAX_DEPTH=16
MAX_SEEDS=4
MAX_LEAVES=3
MAX_RECIPES=224
MAX_OFFERS=224
MAX_DEMANDS=8

def at(source,path):
    for i in path:
        if type(i) is not int or not 0<=i<len(source.children):raise Invalid('goal construction path')
        source=source.children[i]
    return source

def boundary(a,m,source,base,focus,accept,source_cap=MAX_SEEDS,occurrences=False):
    """Generic B-child boundary around a shared open object.

    Visit outer sibling groups before descending into the open subgraph.
    No carrier traversal, equality orientation or inverse mapping.
    The adapter supplies only a structural type predicate.
    """
    count=0;cache={};rows=[];seen=set()
    def contains(x,d):
        nonlocal count
        if x in cache:return cache[x]
        m.pay('goal_boundary_visit');count+=1
        if count>MAX_VISITS or d>MAX_DEPTH:raise Invalid('goal boundary cap')
        result=x is focus or any(contains(y,d+1) for y in x.children)
        cache[x]=result;return result
    def closed(x,path):
        if len(rows)>=source_cap or len(path)>MAX_DEPTH:return
        m.pay('goal_boundary_closed')
        if contains(x,len(path)):return
        ty=accept(x)
        if ty is not None:
            if occurrences or x not in seen:
                seen.add(x);rows.append(a.call('goal/source',a.datum(path),ty))
            return
        for i,y in enumerate(x.children):closed(y,(*path,i))
    def opened(x,path):
        if x is focus or len(rows)>=source_cap:return
        if len(path)>MAX_DEPTH:raise Invalid('goal open depth')
        open_children=[]
        for i,y in enumerate(x.children):
            p=(*path,i)
            if contains(y,len(p)):open_children.append((y,p))
            else:closed(y,p)
        for y,p in open_children:opened(y,p)
    root=at(source,base)
    if not contains(root,len(base)):return ()
    opened(root,base)
    return tuple(rows)

def proof_demand(a,m,t,source_cap=MAX_SEEDS,occurrences=False):
    """Narrow live adapter; the tree planner below is domain independent."""
    g,c=O.need(t,'task/prove',2)
    if c is not C.empty(a) or g.op!='term/exists':return None
    focus,_,_=g.args
    ty=a.symbol('N')
    def accept(x):
        try:return ty if C.numeric_syntax(a,m,x) else None
        except Invalid:return None
    sources=boundary(a,m,g,(3,),focus,accept,source_cap,occurrences)
    if len(sources)<2:return None
    # This is the existing typed elementary grammar (syntax only).
    # No head is selected on mathematical meaning or desired result.
    grammar=a.seq(*(a.call('goal/production',a.symbol('apply'),a.symbol('term/'+head),a.seq(*(a.symbol(s) for s in ins)),a.symbol(out))
                    for head,(ins,out) in E.SIGNATURES.items() if out==ty.atom and len(ins)<=MAX_LEAVES))
    return a.call('goal/demand',g,a.seq(*sources),grammar,ty)

def parts(a,m,d,source_cap=MAX_SEEDS):
    source,seeds,grammar,out=O.need(d,'goal/demand',4)
    if seeds.kind!='tuple' or not 1<=len(seeds.args)<=source_cap or grammar.kind!='tuple' or not 1<=len(grammar.args)<=16 or out.kind!='symbol':
        raise Invalid('goal demand shape')
    paths=set()
    for row in seeds.args:
        path,ty=O.need(row,'goal/source',2)
        if path.kind!='tuple' or len(path.args)>MAX_DEPTH or ty.kind!='symbol' or path in paths:raise Invalid('goal source path')
        at(source,tuple(i.atom for i in path.args));paths.add(path)
    for r in grammar.args:
        k,h,ins,ty=O.need(r,'goal/production',4)
        if k.kind!='symbol' or k.atom not in ('apply','tuple','list','set','record','pair') or ins.kind!='tuple' or not 2<=len(ins.args)<=MAX_LEAVES or ty.kind!='symbol' or any(x.kind!='symbol' for x in ins.args):
            raise Invalid('goal production shape')
        if (k.atom=='apply' and h.kind!='symbol') or (k.atom!='apply' and h is not a.atom(None)) or (k.atom=='pair' and len(ins.args)!=2):
            raise Invalid('goal production constructor')
    return source,seeds.args,grammar.args,out

def trees(m,tokens,grammar,wanted):
    """Recursively split a collective typed request into proper subrequests.

    A recipe is a pure structural tuple; no user data is evaluated.
    """
    m.pay('goal_typed_subrequest')
    if len(tokens)==1:
        if tokens[0].args[1] is wanted:yield ('leaf',tokens[0].args[0])
        return
    for p in grammar:
        kind,head,ins,out=p.args
        if out is not wanted or len(ins.args)>len(tokens):continue
        for cuts in combinations(range(1,len(tokens)),len(ins.args)-1):
            edges=(0,*cuts,len(tokens))
            def children(i,prefix):
                if i==len(ins.args):
                    yield ('node',p,tuple(prefix));return
                for x in trees(m,tokens[edges[i]:edges[i+1]],grammar,ins.args[i]):
                    yield from children(i+1,(*prefix,x))
            yield from children(0,())

def body(a,m,tree,source):
    m.pay('goal_recipe_node')
    if tree[0]=='leaf':
        path=tree[1];return a.call('choice/project',path),at(source,tuple(i.atom for i in path.args))
    kind,head,_,_=tree[1].args
    children=[body(a,m,x,source) for x in tree[2]]
    codes=tuple(x[0] for x in children);values=tuple(x[1] for x in children)
    if kind.atom=='apply':codes=(a.call('choice/head',head),*codes);values=(head,*values)
    return a.call('choice/make',kind,a.seq(*codes)),a.make(kind.atom,values)

def plans(a,m,d,limit=MAX_RECIPES):
    source,seeds,grammar,out=parts(a,m,d)
    if type(limit) is not int or not 1<=limit<=MAX_RECIPES:raise Invalid('goal recipe cap')
    # Full collective boundary first, then smaller supports. All operand
    # permutations and grammar choices are structural, not inverse rules.
    rows=[];seen=set()
    for n in range(min(len(seeds),MAX_LEAVES),1,-1):
        for group in combinations(seeds,n):
            for order in permutations(group):
                for tree in trees(m,order,grammar,out):
                    try:code,value=body(a,m,tree,source)
                    except Invalid:continue
                    if value in seen:continue
                    seen.add(value);rows.append(a.call('goal/recipe',code,value))
                    if len(rows)>=limit:return a.seq(*rows)
    return a.seq(*rows)

def verify_code(a,m,d,code,revision=False,widen=False,source_cap=MAX_SEEDS):
    """Check arbitrary recipe against its admitted typed grammar and sources."""
    source,seeds,grammar,out=parts(a,m,d,source_cap);used=set();count=0;leaves=0
    limit=source_cap if source_cap>MAX_SEEDS else 4 if revision or widen else MAX_LEAVES
    def go(e,depth,wanted):
        nonlocal count,leaves
        count+=1;m.pay('goal_recipe_verify')
        if count>(32 if source_cap>MAX_SEEDS else 20 if revision or widen else 16):raise Invalid('goal recipe node bound')
        if depth>limit:raise Invalid('goal recipe depth')
        if e.op=='choice/project':
            path,=O.need(e,e.op,1)
            if (not revision and path in used) or a.call('goal/source',path,wanted) not in seeds:raise Invalid('goal recipe unbound projection')
            used.add(path);leaves+=1;return at(source,tuple(i.atom for i in path.args))
        k,children=O.need(e,'choice/make',2)
        if children.kind!='tuple':raise Invalid('goal recipe children')
        if k.atom=='apply':
            if not children.args:raise Invalid('goal recipe omitted head')
            h,=O.need(children.args[0],'choice/head',1);xs=children.args[1:]
        else:h=a.atom(None);xs=children.args
        matches=[p for p in grammar if p.args[:2]==(k,h) and p.args[3] is wanted and len(p.args[2].args)==len(xs)]
        for p in matches:
            prior=set(used);prior_leaves=leaves
            try:
                vals=tuple(go(x,depth+1,ty) for x,ty in zip(xs,p.args[2].args))
                return a.make(k.atom,(h,*vals) if k.atom=='apply' else vals)
            except Invalid:used.clear();used.update(prior);leaves=prior_leaves
        raise Invalid('goal recipe production mismatch')
    result=go(code,0,out)
    if not 2<=len(used) or not 2<=leaves<=limit:raise Invalid('goal recipe collective support')
    return result

def verify_proof_demand(a,m,t,d):
    if proof_demand(a,m,t) is not d:raise Invalid('foreign goal construction demand')

def is_revision(d):return d.op in ('goal/revision-demand','goal/body-demand')

def space_rows(a,m,t,d,limit=None):
    if d.op=='goal/widen-demand':
        from . import cold_composition as CC
        return CC.candidates(a,m,t,d,limit)
    if d.op=='goal/body-demand':
        from . import body_feedback as BF
        return BF.candidates(a,m,t,d,BF.MAX_RECIPES if limit is None else limit)
    if d.op=='goal/revision-demand':
        from . import goal_revision as GR
        return GR.candidates(a,m,t,d,GR.MAX_RECIPES if limit is None else limit)
    verify_proof_demand(a,m,t,d)
    return plans(a,m,d,MAX_RECIPES if limit is None else limit)

def recipe_value(a,m,t,d,code):
    if d.op=='goal/widen-demand':
        return verify_code(a,m,d.args[0],code,widen=True)
    if d.op=='goal/body-demand':
        from . import body_feedback as BF
        base,_,_=BF.parts(a,m,t,d)
        return verify_code(a,m,base,code,revision=True)
    if d.op=='goal/revision-demand':
        from . import goal_revision as GR
        base,_,_=GR.parts(a,m,t,d)
        return verify_code(a,m,base,code,revision=True)
    return verify_code(a,m,d,code)

def wrap(a,code):return a.call('choice/make',a.symbol('tuple'),a.seq(code))

def use_parts(a,m,row):
    offer,record=O.need(row,'goal/use',2)
    t,d,recipe,key,edge,i=O.need(offer,'goal/offer',6)
    bound,_,proof=O.need(record,'task/result',3)
    rule,payload,needs=O.need(edge,'agenda/edge',3)
    code,value=O.need(recipe,'goal/recipe',2)
    if type(i.atom) is not int or not 0<=i.atom<MAX_RECIPES:raise Invalid('goal origin cursor')
    prefix=space_rows(a,m,t,d,i.atom+1)
    if len(prefix.args)!=i.atom+1 or prefix.args[-1] is not recipe:raise Invalid('goal origin not generated at cursor')
    if bound is not t or rule is not a.symbol('exists-intro') or payload is not a.seq(value) or recipe_value(a,m,t,d,code) is not value or proof.args[1:3]!=edge.args[:2] or needs.args!=C.checked_premises(a,m,t,rule.atom,payload.args):
        raise Invalid('foreign successful goal construction')
    if record.args[1] is not C.result_value(a,t):raise Invalid('goal result binding')
    C.replay(a,m,t,proof)
    return t,code,proof

class Book:
    """Independent candidate worklets and exact consuming proof receipts."""
    def __init__(self,a,m,enabled=False):
        self.a,self.m,self.enabled=a,m,enabled
        self.demands={};self.revisions={};self.widened={};self.offers={};self.used={};self.retired={};self.blocked={}
    def create(self,t):
        if not self.enabled or len(self.demands)>=MAX_DEMANDS or t in self.demands:return None
        a,m=self.a,self.m
        try:
            d=proof_demand(a,m,t)
            if d is None:return None
            rows=plans(a,m,d)
        except Invalid:return None
        if not rows.args:return None
        request=a.call('goal/space',t,d,rows);self.demands[t]=request
        return request
    def revise(self,t,batch,record,memo,frontier=None):
        from . import goal_revision as GR
        if not self.enabled or t in self.revisions or len(self.revisions)>=MAX_DEMANDS:return None
        a,m=self.a,self.m
        d=GR.request(a,m,t,batch,record,memo)
        if d is None:return None
        rows=None
        if frontier is not None:
            from . import body_feedback as BF
            bd=BF.request(a,m,t,d,frontier)
            if bd is not None:
                br=space_rows(a,m,t,bd)
                if br.args:d,rows=bd,br
        if rows is None:rows=space_rows(a,m,t,d)
        if not rows.args:return None
        space=a.call('goal/space',t,d,rows);self.revisions[t]=space
        return space
    def book_for(self,d):
        return self.widened if d.op=='goal/widen-demand' else self.revisions if is_revision(d) else self.demands
    def admit_widened(self,space):
        t,d,rows=O.need(space,'goal/space',3)
        if d.op!='goal/widen-demand' or t not in self.demands or t in self.widened or d.args[0] is not self.demands[t].args[1] or space_rows(self.a,self.m,t,d) is not rows:
            raise Invalid('foreign cold composition space')
        self.widened[t]=space
    def valid_space(self,t,space):
        return self.book_for(space.args[1]).get(t) is space
    def offer(self,j,space,recipe):
        a,m=self.a,self.m
        t,d,rows=O.need(space,'goal/space',3)
        edge,k=O.need(j.state,'worklet/edge',2)
        r,p,ns=O.need(edge,'agenda/edge',3);code,value=O.need(recipe,'goal/recipe',2)
        if not self.valid_space(t,space) or recipe not in rows.args or j.lane!=('goal-revision' if is_revision(d) else 'goal') or j.task is not t or k.atom!=0 or r is not a.symbol('exists-intro') or p is not a.seq(value) or j.key in self.offers or len(self.offers)>=MAX_OFFERS or recipe_value(a,m,t,d,code) is not value or ns.args!=C.checked_premises(a,m,t,r.atom,p.args):
            raise Invalid('unbound goal construction offer')
        i=rows.args.index(recipe);m.pay('goal_recipe_origin_search',i+1)
        row=a.call('goal/offer',t,d,recipe,j.key,edge,a.atom(i));self.offers[j.key]=row;return row
    def consume(self,j,record,memo):
        if j.key not in self.offers:return None
        a,m=self.a,self.m
        row=a.call('goal/use',self.offers[j.key],record)
        t,_,p=use_parts(a,m,row)
        if j.lane!=('goal-revision' if is_revision(row.args[0].args[1]) else 'goal') or memo.get(t) is not record or j.state.args!=(row.args[0].args[4],a.atom(len(row.args[0].args[4].args[2].args))):
            raise Invalid('goal construction was not consuming route')
        self.used[j.key]=row;return row
    def fail(self,j,k,failures):
        if j.key not in self.offers:return None
        a=self.a;o=self.offers[j.key];need=o.args[4].args[2].args[k]
        if need not in failures:return None
        row=a.call('goal/blocked',o,a.atom(k),failures[need]);self.blocked[j.key]=row;return row
    def retire(self,j):
        if j.key in self.offers and j.key not in self.used:self.retired[j.key]=self.offers[j.key]
    def has_state(self):return bool(self.demands or self.revisions)
    def snapshot(self):
        a=self.a
        return a.call('library/goal-choice-state',a.seq(*self.demands.values()),a.seq(*self.offers.values()),a.seq(*self.used.values()),a.seq(*self.retired.values()),a.seq(*self.blocked.values()),*((a.seq(*self.revisions.values()),) if self.revisions else ()),*((a.call('library/goal-widened',a.seq(*self.widened.values())),) if self.widened else ()))
    @classmethod
    def restore(cls,a,m,enabled,s,memo,agenda,revision=False,body=False,widen=False):
        b=cls(a,m,enabled)
        if s is None:return b
        if not enabled:raise Invalid('disabled goal construction checkpoint')
        fields=O.need(s,'library/goal-choice-state')
        wide=None
        if len(fields)>5 and fields[-1].op=='library/goal-widened':
            if not widen:raise Invalid('disabled cold composition checkpoint')
            wide,=O.need(fields[-1],'library/goal-widened',1);fields=fields[:-1]
        if len(fields) not in ((5,6) if revision else (5,)):raise Invalid('goal checkpoint arity')
        demands,offers,uses,retired,blocked=fields[:5]
        if len(fields)==6:
            from . import goal_revision as GR
            rev=fields[5]
            if rev.kind!='tuple' or len(rev.args)>MAX_DEMANDS:raise Invalid('revision checkpoint cap')
            for space in rev.args:
                t,d,rows=O.need(space,'goal/space',3)
                if d.op=='goal/body-demand':
                    if not body:raise Invalid('disabled body feedback checkpoint')
                    from . import body_feedback as BF
                    BF.live(a,m,t,d,memo)
                else:GR.live(a,m,t,d,memo)
                if t in b.revisions or space_rows(a,m,t,d) is not rows:raise Invalid('foreign goal revision space')
                b.revisions[t]=space
        if any(x.kind!='tuple' for x in (demands,offers,uses,retired,blocked)) or len(demands.args)>MAX_DEMANDS or len(offers.args)>MAX_OFFERS:raise Invalid('goal checkpoint cap')
        for space in demands.args:
            t,d,rows=O.need(space,'goal/space',3)
            verify_proof_demand(a,m,t,d)
            if t in b.demands or plans(a,m,d) is not rows:raise Invalid('foreign goal space')
            b.demands[t]=space
        if wide is not None:
            if wide.kind!='tuple' or not 1<=len(wide.args)<=MAX_DEMANDS:raise Invalid('cold composition checkpoint cap')
            for space in wide.args:b.admit_widened(space)
        for o in offers.args:
            t,d,recipe,key,edge,i=O.need(o,'goal/offer',6)
            n,=O.need(key,'worklet/id',1);r,p,ns=O.need(edge,'agenda/edge',3);code,value=O.need(recipe,'goal/recipe',2)
            space=b.book_for(d).get(t)
            if space is None or space.args[1] is not d or type(i.atom) is not int or not 0<=i.atom<len(space.args[2].args) or space.args[2].args[i.atom] is not recipe or key in b.offers or type(n.atom) is not int or not 0<=n.atom<agenda.next_id or r is not a.symbol('exists-intro') or p is not a.seq(value) or recipe_value(a,m,t,d,code) is not value or ns.args!=C.checked_premises(a,m,t,r.atom,p.args):
                raise Invalid('foreign goal offer')
            b.offers[key]=o
        for u in uses.args:
            o,r=O.need(u,'goal/use',2);key=o.args[3]
            t,_,_=use_parts(a,m,u)
            if b.offers.get(key) is not o or key in b.used or memo.get(t) is not r:raise Invalid('foreign goal use')
            b.used[key]=u
        for o in retired.args:
            key=o.args[3]
            if b.offers.get(key) is not o or key in b.retired or key in b.used:raise Invalid('foreign goal retirement')
            b.retired[key]=o
        for row in blocked.args:
            o,k,reason=O.need(row,'goal/blocked',3);key=o.args[3]
            if b.retired.get(key) is not o or key in b.blocked or type(k.atom) is not int or not 0<=k.atom<len(o.args[4].args[2].args) or reason.kind!='atom' or type(reason.atom) is not str:raise Invalid('foreign goal blocked record')
            b.blocked[key]=row
        for key,o in b.offers.items():
            j=agenda.jobs.get(key)
            if j is None:
                if key not in b.used and key not in b.retired:raise Invalid('missing goal offer outcome')
            elif key in b.used or key in b.retired or j.task is not o.args[0] or j.kind!='edge' or j.lane!=('goal-revision' if is_revision(o.args[1]) else 'goal') or j.state.args[0] is not o.args[4]:raise Invalid('foreign goal worklet')
        return b
