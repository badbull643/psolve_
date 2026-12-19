"""V178 typed expression definitions, transparent expansion and naming.

Only the declared existing elementary numeric signatures; no V178 vector
evaluator, row contracts, finite semantics, or pretrained definitions.
"""
import hashlib,json
from fractions import Fraction
from .program_kernel import Invalid
from . import elementary as E, base_objects as O, proof_rules as Q
TYPE=('N',)
PRIMITIVES={n:(tuple(ins),out) for n,(ins,out) in E.SIGNATURES.items() if ins=='NN' and out=='N'}
MAX_EXPANSION=4096
MAX_BODY=256
def typed(v,t):return t=='N' and type(v) in (int,Fraction)
def canon(x):return json.dumps(x,sort_keys=True,separators=(',',':'))

def digest(x):return hashlib.sha256(canon(x).encode()).hexdigest()

def decode_data(x):
    if type(x) is list:return tuple(decode_data(v) for v in x)
    return x

def count_nodes(e):
    if e[0] in ('arg','const'):return 1
    return 1+sum(count_nodes(x) for x in e[2:])

def cost(e):
    if e[0] in ('arg','const'):return 0
    return 1+sum(cost(x) for x in e[2:])

def infer(e,types,defs):
    if type(e) is not tuple or len(e)<2:raise Invalid('malformed expression')
    kind,v,*args=e
    if kind=='arg':
        if args or type(v) is not int or not 0<=v<len(types):raise Invalid('unlinked argument')
        return types[v]
    if kind=='const':
        if len(args)!=1 or v not in TYPE or not typed(args[0],v):raise Invalid('bad typed literal')
        return v
    if kind=='op':
        if v not in PRIMITIVES:raise Invalid('unknown operation')
        ins,out=PRIMITIVES[v]
    elif kind=='call':
        if v not in defs:raise Invalid('unknown or forward definition')
        a=defs[v];ins,out=tuple(a['inputs']),a['output']
    else:raise Invalid('unknown expression tag')
    if tuple(infer(a,types,defs) for a in args)!=ins:raise Invalid('operand type mismatch')
    return out

def expanded(e,defs):
    if e[0] in ('arg','const'):return e
    args=tuple(expanded(x,defs) for x in e[2:])
    if e[0]=='op':return ('op',e[1],*args)
    def plug(u):
        if u[0]=='arg':return args[u[1]]
        if u[0]=='const':return u
        return (u[0],u[1],*(plug(a) for a in u[2:]))
    z=expanded(plug(decode_data(defs[e[1]]['body'])),defs)
    if count_nodes(z)>MAX_EXPANSION:raise Invalid('expanded definition cap')
    return z

def body_identity(inputs,output,e):return dict(inputs=list(inputs),output=output,body=e)

def name_of(inputs,output,e):return 'object_'+digest(body_identity(inputs,output,e))[:24]

def as_b(a,e,arguments):
    if e[0]=='arg':return arguments[e[1]]
    if e[0]=='const':return Q.const(a,e[2])
    if e[0]!='op' or e[1] not in PRIMITIVES:raise Invalid('unexpanded definition')
    return a.call('term/'+e[1],*(as_b(a,x,arguments) for x in e[2:]))

def syntactic_shape(t,m):
    m.pay('definition_shape')
    if t.op=='term/const':return ('arg',)
    if t.op is None or t.op[5:] not in PRIMITIVES:raise Invalid('not numeric syntax')
    return (t.op,*tuple(syntactic_shape(x,m) for x in t.args))

def generalize(xs,m):
    """V128 vector-keyed holes on whole literal-term input vectors.
    Every terminal becomes a formal argument, including common constants.
    This creates a syntax definition, never a numerical theorem or oracle.
    """
    tables={}
    def go(v):
        m.pay('definition_generalize')
        t=v[0]
        if all(x.op=='term/const' for x in v):
            if v not in tables:
                if len(tables)>=4:raise Invalid('definition arity')
                tables[v]=len(tables)
            return ('arg',tables[v])
        if t.op is None or t.op[5:] not in PRIMITIVES or any(x.op!=t.op or len(x.args)!=len(t.args) for x in v):raise Invalid('foreign shape')
        return ('op',t.op[5:],*(go(tuple(x.args[i] for x in v)) for i in range(len(t.args))))
    body=go(tuple(xs))
    return body,tuple(tables)

def expanded_size(body,args,m):
    # A capped count of syntax nodes substituted by the definition.
    # No elementary operation is executed.
    memo={}
    def size(t):
        m.pay('definition_size')
        if t in memo:return memo[t]
        n=1
        if t.op!='term/const':
            for x in t.args:
                n+=size(x)
                if n>MAX_EXPANSION:break
        memo[t]=n
        return n
    def go(e):
        m.pay('definition_size')
        if e[0]=='arg':return size(args[e[1]])
        if e[0]=='const':return 1
        n=1
        for x in e[2:]:
            n+=go(x)
            if n>MAX_EXPANSION:break
        return n
    return go(body)
