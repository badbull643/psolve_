"""V116/117/V175 explicit conditional proof rules on immutable B tasks.

The checked V116 truth-preserving rule applications are reused, not the
historical bound checkers or native evaluators. A scoped certificate binds
the whole sequent. A checked return is logical cut composition of two
separately certified sequents, not a supplied mathematical transformation.
"""
from . import base_objects as O,base_engine as B,contextual as F,reasoning as R,terms as T,proof_rules as Q,elementary as E
from .program_kernel import Invalid

CONTEXT_RULES=('context-assumption','context-conjunct','context-unname','context-instantiate')
RETURN_RULE='checked-return'
TRANSPORT_RULE='context-transport'


def empty(a):return a.call('logic/empty')


def context(a,premises=(),declarations=()):
    if not premises and not declarations:return empty(a)
    c=a.call('logic/context',a.seq(*premises),a.datum(tuple(declarations)))
    parts(a,c)
    return c


def parts(a,c):
    if c is empty(a):return (),()
    premises,decl=O.need(c,'logic/context',2)
    if premises.kind!='tuple':raise Invalid('context premise vector')
    declarations=a.value(decl)
    if type(declarations) is not tuple or (not premises.args and not declarations):
        raise Invalid('noncanonical context')
    try:F.FactContext(tuple(a.to_term(p) for p in premises.args),declarations).validate()
    except (ValueError,TypeError,IndexError,AttributeError,KeyError) as e:raise Invalid('invalid fact context: '+str(e)) from e
    return premises.args,declarations


def extend(a,c,lemma):
    premises,decl=parts(a,c)
    if lemma in premises:raise Invalid('return premise already available')
    return context(a,premises+(lemma,),decl)


def task(a,g,c=None):
    return B.req(a,'prove',g,empty(a) if c is None else c)


def claim_task(a,t):
    if t.op=='task/prove':
        O.need(t,'task/prove',2);return t
    goal,lift=O.need(t,'task/return',2)
    g,c=O.need(goal,'task/prove',2);h,d=O.need(lift,'task/prove',2)
    if c is not d or g is h:raise Invalid('return lift must share original scope and differ from goal')
    return goal


def return_task(a,goal,lift):
    t=B.req(a,'return',goal,lift);claim_task(a,t);return t


def goal_context(a,t):
    return O.need(claim_task(a,t),'task/prove',2)


def result_value(a,t):
    g,c=goal_context(a,t)
    # Value=True means an unconditional Boolean claim, never a scoped
    # consequence. A return descriptor has its own checked-result type.
    if t.op=='task/return':return a.call('result/checked-return',claim_task(a,t))
    return a.atom(True) if c is empty(a) else a.call('result/conditional-proof',g,c)


def validate_task(a,t):
    g,c=goal_context(a,t);premises,decl=parts(a,c)
    if not premises and not decl:return g,c
    try:F.FactContext(tuple(a.to_term(p) for p in premises)+(a.to_term(g),),decl).validate()
    except (ValueError,TypeError,IndexError,AttributeError,KeyError) as e:raise Invalid('invalid scoped statement: '+str(e)) from e
    return g,c


def derived(a,m,rule,source,args):
    """Archived truth-preserving elimination, with all explicit premises."""
    codes={'context-conjunct':'conjunct','context-unname':'unname','context-instantiate':'instantiate_one'}
    if rule not in codes:raise Invalid('unknown context rule')
    m.pay('context_rule_application')
    try:
        s=a.to_term(source);xs=tuple(a.to_term(x) for x in args)
        d=R.apply(codes[rule],s,*xs)
        return a.term(d.conclusion),tuple(a.term(x) for x in d.premises)
    except (ValueError,TypeError,IndexError,KeyError,AttributeError) as e:
        raise Invalid('invalid context inference: '+str(e)) from e


def return_request(a,t,first):
    """Construct the second request from the *checked, bound* lift result."""
    original,lift=O.need(t,'task/return',2)
    g,c=O.need(original,'task/prove',2);h,d=O.need(lift,'task/prove',2)
    bound,v,p=O.need(first,'task/result',3)
    if bound is not lift or v is not result_value(a,lift) or c is not d:
        raise Invalid('foreign checked lift result')
    return task(a,g,extend(a,c,h))



def numeric_syntax(a,m,t):
    """V121 numeric site restriction; inspect types only, never evaluate."""
    m.pay('transport_type_site')
    if t.op=='term/const':
        return E.sort(Q.literal(a,t))=='N'
    signature=E.SIGNATURES.get(t.op[5:] if t.kind=='apply' else '')
    return signature==('NN','N') and len(t.args)==2 and all(numeric_syntax(a,m,x) for x in t.args)


def transport(a,m,g,eq,path,direction):
    """V121 explicit equality rewrite, stripped of polynomial proof synthesis.

    Work backwards from the requested comparison at one explicit numeric
    site. The same scoped equality and alternate comparison are premises.
    No binders, symbolic sort inference or evaluator.
    """
    if g.op not in ('term/eq','term/ne','term/lt','term/le') or len(g.args)!=2:
        raise Invalid('transport requires numeric comparison')
    l,r=O.need(eq,'term/eq',2)
    if type(path) is not tuple or not path or type(direction) is not int or direction not in (0,1):
        raise Invalid('transport path or orientation')
    if not all(numeric_syntax(a,m,x) for x in (*g.args,l,r)):
        raise Invalid('transport numeric syntax')
    src,dst=(l,r) if direction==0 else (r,l)
    if src is dst or Q.at(g,path) is not src:raise Invalid('transport site mismatch')
    return Q.replace_at(a,g,path,dst)

def checked_premises(a,m,t,rule,payload):
    """Exact premise TASKS (not bare propositions) for one proof rule."""
    g,c=goal_context(a,t)
    if t.op!='task/prove':raise Invalid('proof rule requires original claim task')
    if rule in Q.HEADS:return tuple(task(a,n,c) for n in Q.checked_premises(a,m,g,rule,payload))
    m.pay('scoped_rule_check')
    if rule=='context-assumption':
        premises,_=parts(a,c)
        if len(payload)!=1 or payload[0].kind!='atom' or type(payload[0].atom) is not int:raise Invalid('assumption index')
        i=payload[0].atom
        if not 0<=i<len(premises) or premises[i] is not g:raise Invalid('foreign context assumption')
        return ()
    if rule in CONTEXT_RULES[1:]:
        if c is empty(a) or not payload:raise Invalid('context inference outside scope')
        conclusion,needs=derived(a,m,rule,payload[0],payload[1:])
        if conclusion is not g:raise Invalid('context inference conclusion')
        return tuple(task(a,n,c) for n in needs)
    if rule==TRANSPORT_RULE:
        if c is empty(a) or len(payload)!=3:raise Invalid('transport outside scoped contract')
        eq,path,direction=payload
        alternative=transport(a,m,g,eq,a.value(path),a.value(direction))
        return task(a,eq,c),task(a,alternative,c)
    if rule==RETURN_RULE:
        if len(payload)!=1 or payload[0] is g:raise Invalid('foreign return lemma')
        h=payload[0]
        # Both premises must be established, even if the second is itself
        # just a projection from the newly available assumption.
        return task(a,h,c),task(a,g,extend(a,c,h))
    raise Invalid('unapproved scoped rule')


def proof(a,t,rule,payload,children):
    g,c=O.need(t,'task/prove',2)
    if c is empty(a) and rule in Q.HEADS and all(p.op=='proof/step' for p in children):
        return Q.proof(a,g,rule,payload,children)
    return a.call('proof/scoped-step',t,a.symbol(rule),a.seq(*payload),a.seq(*children))


def proof_parts(a,t,p):
    g,c=O.need(t,'task/prove',2)
    if p.op=='proof/step':
        goal,r,pl,ch=O.need(p,'proof/step',4)
        if c is not empty(a) or goal is not g:raise Invalid('unscoped or foreign certificate')
    else:
        bound,r,pl,ch=O.need(p,'proof/scoped-step',4)
        if bound is not t:raise Invalid('foreign proof sequent')
    if r.kind!='symbol' or pl.kind!='tuple' or ch.kind!='tuple':raise Invalid('proof payload')
    return r,pl,ch


def replay(a,m,t,p):
    """Proof replay stays context-bound; no candidate search is performed."""
    requested=t;t=claim_task(a,t)
    m.pay('scoped_proof_replay')
    r,pl,ch=proof_parts(a,t,p)
    if requested.op=='task/return' and (r.atom!=RETURN_RULE or pl.args!=(goal_context(a,requested.args[1])[0],)):
        raise Invalid('return replay does not match the requested lift')
    needs=checked_premises(a,m,t,r.atom,pl.args)
    if len(needs)!=len(ch.args):raise Invalid('missing scoped premise')
    for n,child in zip(needs,ch.args):replay(a,m,n,child)
    return True


def replay_bundle(a,m,requests):
    """V125 exact joint proof DAG replay, restricted to one checked bundle.

    Same local admission as replay; each unique requested sequent and
    exact certificate is checked before its result may be shared. The
    independent final worker continues to use ordinary recursive replay.
    No semantic equivalence, cross-bundle result cache or new inference.
    """
    done=set();visiting=set()
    def visit(requested,p):
        m.pay('scoped_bundle_lookup')
        key=(requested,p)
        if key in done:
            m.pay('scoped_bundle_hit');return
        if key in visiting:raise Invalid('cyclic proof bundle')
        visiting.add(key);t=claim_task(a,requested)
        m.pay('scoped_bundle_node')
        r,pl,ch=proof_parts(a,t,p)
        if requested.op=='task/return' and (r.atom!=RETURN_RULE or pl.args!=(goal_context(a,requested.args[1])[0],)):
            raise Invalid('return replay does not match the requested lift')
        needs=checked_premises(a,m,t,r.atom,pl.args)
        if len(needs)!=len(ch.args):raise Invalid('missing scoped premise')
        for n,child in zip(needs,ch.args):visit(n,child)
        visiting.remove(key);done.add(key)
    for t,p in requests:
        m.pay('scoped_bundle_root');visit(t,p)
    return len(done)
