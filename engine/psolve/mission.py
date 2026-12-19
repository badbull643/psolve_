"""V185 single data-only interface: existing term syntax and construction goals.
Python-looking expressions are parsed, never executed. Only declared term
constructors, literal data and closed lexical variables are accepted."""
import ast,json,hashlib
from . import terms as T,reasoning as R
SCHEMA='psolver-v185'
class Invalid(ValueError):pass
ARITIES={'add':2,'sub':2,'mul':2,'div':2,'floordiv':2,'mod':2,'pow':2,
'eq':2,'ne':2,'lt':2,'le':2,'and':2,'or':2,'not':1,'neg':1,'abs':1,
'index':2,'tuple':None,'member':2,'singleton':1,'card':1,'if':3,
'dom_integers':2,'dom_reals':2,'dom_cells':2,'dom_subsets':2,
'dom_sequences':2,'dom_tuples':None,'dom_permutations':1,
'dom_functions':2,'dom_colourings':2,'setof':3,'image':3,'count':3,
'total':4,'maximum':4,'minimum':4,'exists':3,'forall':3}
CALLS={'integers':(T.integers,0,2),'reals':(T.reals,0,2),'cells':(T.cells,1,2),
'points':(T.points,1,2),'subsets':(T.subsets,1,2),'sequences':(T.sequences,2,2),
'tuples':(T.tuples,1,None),'permutations':(T.permutations,1,1),
'functions':(T.functions,2,2),'colourings':(T.colourings,2,2),
'count':(T.count,2,3),'total':(T.total,3,4),'maximum':(T.maximum,3,4),
'minimum':(T.minimum,3,4),'exists':(T.exists,2,3),'forall':(T.forall,2,3),
'setof':(T.setof,3,3),'image':(T.image,3,3),'member':(T.member,2,2),
'card':(T.card,1,1),'if_':(T.if_,3,3),'abs':(lambda x:T.Node('abs',x),1,1)}
BIN={ast.Add:'add',ast.Sub:'sub',ast.Mult:'mul',ast.Div:'div',ast.FloorDiv:'floordiv',
ast.Mod:'mod',ast.Pow:'pow',ast.BitAnd:'and',ast.BitOr:'or'}
CMP={ast.Eq:'eq',ast.NotEq:'ne',ast.Lt:'lt',ast.LtE:'le',ast.Gt:'lt',ast.GtE:'le'}
def literal(v):
    if type(v) in (int,bool,str) or v is None:return v
    if type(v) in (list,tuple):return tuple(literal(x) for x in v)
    if type(v) is frozenset:return frozenset(literal(x) for x in v)
    raise Invalid('not allowed literal')
def expr(s,params,free=()):
    def go(n,scope):
        if isinstance(n,ast.Constant):return T.wrap(literal(n.value))
        if isinstance(n,ast.Name):
            if n.id in scope:return T.var(n.id)
            if n.id in params:return T.param(n.id)
            raise Invalid('unbound name '+n.id)
        if isinstance(n,ast.BinOp) and type(n.op) in BIN:return T.Node(BIN[type(n.op)],go(n.left,scope),go(n.right,scope))
        if isinstance(n,ast.BoolOp):
            op='and' if isinstance(n.op,ast.And) else 'or';xs=[go(x,scope) for x in n.values];u=xs[0]
            for v in xs[1:]:u=T.Node(op,u,v)
            return u
        if isinstance(n,ast.UnaryOp) and isinstance(n.op,(ast.USub,ast.Not,ast.Invert)):
            return T.Node('neg' if isinstance(n.op,ast.USub) else 'not',go(n.operand,scope))
        if isinstance(n,ast.Compare) and all(type(o) in CMP for o in n.ops):
            xs=[go(x,scope) for x in (n.left,*n.comparators)];parts=[]
            for i,o in enumerate(n.ops):
                a,b=xs[i:i+2]
                if isinstance(o,(ast.Gt,ast.GtE)):a,b=b,a
                parts.append(T.Node(CMP[type(o)],a,b))
            u=parts[0]
            for v in parts[1:]:u=T.Node('and',u,v)
            return u
        if isinstance(n,ast.Subscript):return T.Node('index',go(n.value,scope),go(n.slice,scope))
        if isinstance(n,ast.Tuple):return T.Node('tuple',*(go(x,scope) for x in n.elts))
        if isinstance(n,ast.IfExp):return T.if_(go(n.test,scope),go(n.body,scope),go(n.orelse,scope))
        if isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id in CALLS and not n.keywords:
            name=n.func.id;fn,lo,hi=CALLS[name];a=n.args
            if len(a)<lo or hi is not None and len(a)>hi:raise Invalid('arity '+name)
            if name in T.BINDERS:
                if not isinstance(a[0],ast.Name):raise Invalid('binder must be a name')
                key=a[0].id
                if key in params:raise Invalid('binder shadows parameter')
                return fn(T.var(key),go(a[1],scope),*(go(x,scope|{key}) for x in a[2:]))
            return fn(*(go(x,scope) for x in a))
        raise Invalid('nonliteral expression syntax '+type(n).__name__)
    if not isinstance(s,str):raise Invalid('expression is not text')
    return go(ast.parse(s,mode='eval').body,set(free))
def validate(t,params,scope=frozenset()):
    if not isinstance(t,T.Node):raise Invalid('expected term')
    o=t.op;a=t.args
    if o in ('param','var'):
        if len(a)!=1 or not isinstance(a[0],str) or not a[0].isidentifier() or a[0] not in (params if o=='param' else scope):raise Invalid('unbound/invalid name')
        return
    if o=='const':
        if len(a)!=1:raise Invalid('literal arity')
        literal(a[0]);return
    if o not in ARITIES or ARITIES[o] is not None and len(a)!=ARITIES[o]:raise Invalid('foreign operation/arity: '+o)
    if o in T.BINDERS:
        b,d,*rest=a
        if not isinstance(b,T.Node) or b.op!='var' or len(b.args)!=1 or type(b.args[0]) is not str or not b.args[0].isidentifier() or b.args[0] in params:raise Invalid('invalid binder')
        validate(d,params,scope)
        for x in rest:validate(x,params,scope|{b.args[0]})
    else:
        for x in a:validate(x,params,scope)
def decode_term(data,params,free=()):
    def portable(v):
        if not isinstance(v,(list,tuple)) or not v:raise Invalid('bad term codec')
        k=v[0]
        if k=='term' and len(v)==3 and isinstance(v[1],str) and isinstance(v[2],(tuple,list)):
            for x in v[2]:portable(x)
        elif k in ('tuple','frozenset') and len(v)==2 and isinstance(v[1],(tuple,list)):
            for x in v[1]:portable(x)
        elif k=='none' and len(v)==1:pass
        elif k in ('str','int','bool') and len(v)==2 and type(v[1]).__name__==k:pass
        else:raise Invalid('foreign term codec')
    if isinstance(data,str):t=expr(data,params,free)
    else:portable(data);t=R.decode(data)
    validate(t,params,frozenset(free));return t
def normalize(d):
    if d.get('schema')!=SCHEMA:raise Invalid('wrong schema')
    if d.get('kind')=='outside':
        if set(d)!={'schema','kind','reason'} or not isinstance(d['reason'],str):raise Invalid('outside schema')
        return d
    if d.get('kind')=='evaluate':
        if set(d)!={'schema','kind','parameters','term'} or not isinstance(d['parameters'],dict):raise Invalid('evaluate schema')
        p={k:literal(v) for k,v in d['parameters'].items()}
        if not all(k.isidentifier() for k in p):raise Invalid('parameter name')
        t=decode_term(d['term'],p)
        return dict(schema=SCHEMA,kind='evaluate',parameters=p,term=R.encode(t))
    if d.get('kind')=='construct':
        mode='design' if 'condition' in d else 'cut'
        keys=('condition',) if mode=='design' else ('antecedent','alternative','conclusion')
        expected={'schema','kind','inputs','parameters',*keys}
        if mode=='design':expected.add('output')
        if set(d)!=expected or not isinstance(d['parameters'],dict) or not isinstance(d['inputs'],list):raise Invalid('construct schema')
        p={k:literal(v) for k,v in d['parameters'].items()};names=tuple('x'+str(i) for i in range(len(d['inputs'])))
        # Literal parameters expanded into the inherited finite cut contract.
        terms={}
        for k in keys:
            t=decode_term(d[k],p,names+('result',) if mode=='design' else names)
            def sub(u):
                if u.op=='param':return T.wrap(p[u.args[0]])
                if u.op in ('const','var'):return u
                return T.Node(u.op,*(sub(v) for v in u.args))
            terms[k]=R.encode(sub(t))
        return dict(schema=SCHEMA,kind='construct',parameters={},inputs=d['inputs'],**({'output':d['output']} if mode=='design' else {}),**terms)
    raise Invalid('unknown question kind')
def digest(d):return hashlib.sha256(json.dumps(d,sort_keys=True,separators=(',',':')).encode()).hexdigest()
def cut(d):return dict(kind='auto_cut',inputs=d['inputs'],**{k:d[k] for k in ('antecedent','alternative','conclusion')})
def contract(d):return dict(kind='design',inputs=d['inputs'],output=d['output'],condition=d['condition']) if 'condition' in d else cut(d)
