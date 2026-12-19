"""CP46: typed local relation constraints from two actual checked body traces.

Only a single-hole, binary numeric dataflow ending in an equality is adapted.
For each observed local step, all typed productions and both input positions
compete on the recorded literal interfaces. One explicitly metered local
inference tests each hypothesis; no inverse table, recursive evaluation,
domain traversal or assertion of a general identity. The original consumer
must independently prove the complete existential claim.
"""
from . import base_objects as O, proof_rules as Q, goal_construction as GD
from . import goal_revision as GR
from .program_kernel import Invalid

MAX_TRACE=24
MAX_RECIPES=8


def body(obs):
    return obs.args[0].args[1].args[2].args[1].args[0]


def edge_parts(a,m,g,e):
    before,rule,payload,needs=O.need(e,'evidence/inference',4)
    if before is not g or rule is not a.symbol('elementary-replace') or len(needs.args)!=1 or Q.checked_premises(a,m,g,rule.atom,payload.args)!=needs.args:
        raise Invalid('body trace edge')
    return a.value(payload.args[0]),Q.at(g,a.value(payload.args[0])),payload.args[1],needs.args[0]


def trace(a,m,g,index):
    # Existing admitted frontier, never create a missing edge here.
    chain=[]
    while g is not Q.const(a,False) and len(chain)<MAX_TRACE:
        e=index.get(g)
        if e is None:return None
        _,_,_,g=edge_parts(a,m,g,e);chain.append(e)
    return a.seq(*chain) if g is Q.const(a,False) and chain else None


def checked_trace(a,m,g,s):
    if s.kind!='tuple' or not 1<=len(s.args)<=MAX_TRACE:raise Invalid('body trace cap')
    rows={}
    for e in s.args:
        path,redex,result,g=edge_parts(a,m,g,e)
        if path in rows:raise Invalid('repeated reduction site')
        rows[path]=(redex,result)
    if g is not Q.const(a,False):raise Invalid('body trace lacks checked false endpoint')
    return rows


def parts(a,m,t,d):
    prior,traces=O.need(d,'goal/body-demand',2)
    base,values,_=GR.parts(a,m,t,prior)
    if traces.kind!='tuple' or len(traces.args)!=2:raise Invalid('body trace pair')
    rows=tuple(checked_trace(a,m,body(obs),s) for obs,s in zip(prior.args[1].args,traces.args))
    return base,values,rows


def live(a,m,t,d,memo,frontier=None):
    prior,traces=O.need(d,'goal/body-demand',2)
    GR.live(a,m,t,prior,memo)
    parts(a,m,t,d)
    if frontier is not None:
        for s in traces.args:
            for e in s.args:
                if e not in frontier.edges:raise Invalid('body trace was not observed')


def request(a,m,t,prior,frontier):
    index={};rule=a.symbol('elementary-replace')
    for e in frontier.edges:
        m.pay('body_frontier_scan')
        if e.op=='evidence/inference' and e.args[1] is rule:
            index.setdefault(e.args[0],e)
    traces=[]
    for obs in prior.args[1].args:
        s=trace(a,m,body(obs),index)
        if s is None:return None
        traces.append(s)
    return a.call('goal/body-demand',prior,a.seq(*traces))


def coordinates(a,m,base):
    """Outer relation's wanted interface and the actual unique hole path.

    The equality adapter works identically on both sides. The constructor
    grammar, not the observed operation name, proposes every local program.
    """
    source,seeds,grammar,out=GD.parts(a,m,base)
    focus,_,g=source.args
    if g.op!='term/eq' or len(g.args)!=2:raise Invalid('body relation adapter')
    def contains(x,depth=0):
        m.pay('body_dependency_visit')
        if depth>GD.MAX_DEPTH:raise Invalid('body dependency depth')
        if x is focus:return 1
        if x.kind!='apply' or x.op=='term/const':return 0
        return sum(contains(y,depth+1) for y in x.args)
    counts=tuple(contains(x) for x in g.args)
    if counts not in ((1,0),(0,1)):raise Invalid('body single hole')
    i=counts.index(1)
    def project(path):
        raw=a.datum((3,*(j+1 for j in path)))
        if a.call('goal/source',raw,out) not in seeds:raise Invalid('body source not admitted')
        return a.call('choice/project',raw)
    target=project((1-i,));path=(i,);node=g.args[i];layers=[]
    while node is not focus:
        counts=tuple(contains(x) for x in node.args)
        if len(counts)!=2 or counts not in ((1,0),(0,1)) or len(layers)>=3:
            raise Invalid('body dependency shape')
        if not any(p.args[1] is node.children[0] and p.args[2].args==(out,out) and p.args[3] is out for p in grammar):
            raise Invalid('body dependency grammar')
        j=counts.index(1);layers.append((path,j,project((*path,1-j)),node.children[0]))
        path=(*path,j);node=node.args[j]
    if not layers:raise Invalid('body empty dependency')
    return target,layers,grammar,out


def candidates(a,m,t,d,limit=MAX_RECIPES):
    if not 1<=limit<=MAX_RECIPES:raise Invalid('body recipe cap')
    base,values,rows=parts(a,m,t,d)
    try:target,layers,grammar,out=coordinates(a,m,base)
    except Invalid:return a.seq()
    codes=[target]
    for path,i,other,observed in layers:
        samples=[]
        for r in rows:
            if path not in r:return a.seq()
            redex,result=r[path]
            if redex.children[0] is not observed or len(redex.args)!=2:return a.seq()
            samples.append((result,redex.args[1-i],redex.args[i]))
        # No relation learned from duplicate dependent interfaces.
        if samples[0][2] is samples[1][2]:return a.seq()
        next_codes=[]
        for k,h,ins,ty in (p.args for p in grammar):
            if k.atom!='apply' or ins.args!=(out,out) or ty is not out:continue
            for flip in (False,True):
                m.pay('body_local_hypothesis')
                # Compare a single local inference on explicit observed literals.
                # No whole-term evaluator and no proposed witness value here.
                for r,s,w in samples:
                    term=a.make(k.atom,(h,s,r) if flip else (h,r,s))
                    try:
                        checked=Q.local_prepare(a,m,term,a.symbol('elementary-replace'),a.datum(()))
                        if checked.args[1].args!=(w,):break
                    except Invalid:break
                else:
                    for c in codes:
                        children=(other,c) if flip else (c,other)
                        new=a.call('choice/make',k,a.seq(a.call('choice/head',h),*children))
                        if new not in next_codes:next_codes.append(new)
        codes=next_codes[:MAX_RECIPES]
        if not codes:return a.seq()
    recipes=[];seen=set(values)
    for code in codes:
        try:value=GD.verify_code(a,m,base,code,revision=True)
        except Invalid:continue
        if value in seen:continue
        seen.add(value);recipes.append(a.call('goal/recipe',code,value))
        if len(recipes)>=limit:break
    return a.seq(*recipes)
