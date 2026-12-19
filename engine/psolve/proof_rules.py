"""Explicit local proof steps, using the recovered B objects and lexical substitution.

No rule computes a finite domain, traverses a mathematical carrier, or evaluates
a mathematical expression recursively. A candidate proposes one explicit site,
one elementary operation and its result. The verifier checks exactly that step.
"""
from . import base_objects as O, base_engine as B, reasoning as R, terms as T, patterns as P
from . import elementary as E
from .program_kernel import Invalid

# Declarative elementary logical inference heads. Not derived library entries.
HEADS = {
    'truth':['term/const',True],
    'and-intro':['term/and','$left','$right'],
    'or-left':['term/or','$left','$right'],
    'or-right':['term/or','$left','$right'],
    'exists-intro':['term/exists','$binder','$domain','$body'],
    'integer-member':['term/member','$w',['term/dom_integers','$lo','$hi']],
    'elementary-replace':'$goal',
}
def const(a,v):return a.call('term/const',a.datum(v))
def literal(a,t):return a.value(O.need(t,'term/const',1)[0])
def head_matches(a,rule,goal):
    if rule not in HEADS:raise Invalid('unapproved proof rule')
    if hasattr(a,'heads'):
        if rule not in a.heads:a.heads[rule]=P.expr(a,HEADS[rule])
        pattern=a.heads[rule]
    else:pattern=P.expr(a,HEADS[rule])
    try:P.match(a,pattern,goal,a.call('logic/empty'))
    except P.Mismatch:raise Invalid('proof rule head mismatch')

# V121 equivalence.py: at/replace_at/sites structural path logic, adapted to
# B objects and stripped of polynomial interpretation. Only closed scalar
# subexpressions can be replaced; there is no variable capture.
def at(t,path):
    u=t
    for i in path:
        if type(i) is not int or not 0<=i<len(u.args):
            raise Invalid('invalid proof site')
        u=u.args[i]
    return u

def replace_at(a,t,path,replacement):
    at(t,path)
    if not path:return replacement
    i=path[0];args=list(t.args)
    if t.kind!='apply' or not t.op.startswith('term/'):
        raise Invalid('not term context')
    args[i]=replace_at(a,args[i],path[1:],replacement)
    return a.call(t.op,*args)

def sites(t,path=()):
    # Only syntax nodes, never elements of a mathematical domain.
    if t.kind!='apply' or not t.op.startswith('term/'):return
    yield path,t
    if t.op=='term/const':return
    for i,u in enumerate(t.args):
        if u.kind=='apply':yield from sites(u,path+(i,))

def checked_premises(a,m,goal,rule,payload):
    """Construct the explicit premises of one approved logical inference.

    The caller must separately prove every returned premise. No premises are
    accepted on trust; no reference answers, domain loops or solver calls.
    """
    m.pay('local_rule_check')
    head_matches(a,rule,goal)
    if rule=='truth':
        if payload!=():raise Invalid('truth payload')
        return ()
    if rule in ('and-intro','or-left','or-right'):
        if payload!=():raise Invalid('logic payload')
        return goal.args if rule=='and-intro' else (goal.args[0 if rule=='or-left' else 1],)
    if rule=='exists-intro':
        if len(payload)!=1:raise Invalid('existential witness payload')
        w=payload[0];binder,domain,body=goal.args
        wt=a.to_term(w)
        if not isinstance(wt,T.Node) or T.free_vars(wt):
            raise Invalid('nonclosed existential witness')
        # Capture-safe substitution recovered V116, not a solver.
        subst=a.term(T.substitute(a.to_term(body),binder.args[0].atom,wt))
        return (a.call('term/member',w,domain),subst)
    if rule=='integer-member':
        if payload!=():raise Invalid('integer membership payload')
        w,d=goal.args
        if not E.integer_literal(literal(a,w)):raise Invalid('not an explicit integer')
        lo,hi=d.args
        # The integer-domain constructor's defining membership condition.
        # Each comparison is a separate open proof obligation, not silently evaluated.
        out=[]
        if lo is not const(a,None):out.append(a.call('term/le',lo,w))
        if hi is not const(a,None):out.append(a.call('term/le',w,hi))
        return tuple(out)
    if rule=='elementary-replace':
        if len(payload)!=2:raise Invalid('elementary replacement payload')
        path=a.value(payload[0]);result=payload[1]
        if type(path) is not tuple:raise Invalid('site path type')
        selected=at(goal,path)
        if selected.kind!='apply' or not selected.op.startswith('term/'):
            raise Invalid('not elementary subexpression')
        values=tuple(literal(a,x) for x in selected.args)
        expected=const(a,E.step(selected.op[5:],values,m))
        if result is not expected:raise Invalid('elementary step result mismatch')
        return (replace_at(a,goal,path,result),)
    raise Invalid('denied rule')

def propose(a,m,goal,syntax_pool):
    """Generic proof-step alternatives, not a mathematical domain evaluator."""
    for rule in HEADS:
        head=HEADS[rule]
        if isinstance(head,list) and head[0]!=goal.op:continue
        try:head_matches(a,rule,goal)
        except Invalid:continue
        if rule=='exists-intro':
            for w in syntax_pool:
                yield rule,(w,)
        elif rule=='elementary-replace':
            for path,part in sites(goal):
                m.pay('syntax_site')
                if part.op[5:] not in E.SIGNATURES:continue
                if not all(p.op=='term/const' for p in part.args):continue
                try:
                    value=E.step(part.op[5:],tuple(literal(a,x) for x in part.args),m)
                except Invalid:
                    # Invalid attempted atom retained as an explicit rejected proposal.
                    yield rule,(a.datum(path),const(a,None));continue
                yield rule,(a.datum(path),const(a,value))
        else:yield rule,()

def proof(a,goal,rule,payload,children):
    return a.call('proof/step',goal,a.symbol(rule),a.seq(*payload),a.seq(*children))

def replay(a,m,goal,p):
    """Check the complete explicit proof tree without executing proof search."""
    m.pay('proof_replay_step')
    g,name,payload,children=O.need(p,'proof/step',4)
    if g is not goal or name.kind!='symbol' or payload.kind!='tuple' or children.kind!='tuple':
        raise Invalid('foreign proof or proof payload')
    premises=checked_premises(a,m,goal,name.atom,payload.args)
    if len(premises)!=len(children.args):raise Invalid('missing or extra premise')
    for needed,child in zip(premises,children.args):
        replay(a,m,needed,child)
    return True

def local_prepare(a,m,goal,rule,path):
    """One observed explicit inference site; never select/solve a premise.
    This is the only host available to a discovered B capability. The rule
    and path are prior trace control objects, never mathematical values.
    """
    if rule.kind!='symbol' or rule.atom not in HEADS or rule.atom=='exists-intro':
        raise Invalid('denied local inference')
    selected_path=a.value(path)
    if type(selected_path) is not tuple or any(type(i) is not int or i<0 for i in selected_path):
        raise Invalid('invalid local site path')
    if rule.atom=='elementary-replace':
        selected=at(goal,selected_path)
        if selected.kind!='apply' or not selected.op.startswith('term/'):
            raise Invalid('not elementary syntax')
        result=const(a,E.step(selected.op[5:],tuple(literal(a,x) for x in selected.args),m))
        payload=(path,result)
    else:
        if selected_path:raise Invalid('nonempty structural path')
        payload=()
    return a.seq(a.seq(*payload),a.seq(*checked_premises(a,m,goal,rule.atom,payload)))
