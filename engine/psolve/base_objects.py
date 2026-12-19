"""V192: one immutable, interned object B, using V152's exact child-reference arena.
No object is a mathematical fact merely because it is representable.
Primitive names are objects too; all applications have B operands.
"""
from dataclasses import dataclass
from fractions import Fraction
import json
from . import compositional_objects as O, reasoning as R, terms as T
from .program_kernel import Invalid
from .finite_map import FrozenMap

@dataclass(frozen=True,eq=False,slots=True)
class B:
    ref: object
    kind: str
    atom: object
    children: tuple
    @property
    def op(self):
        return self.children[0].atom if self.kind=='apply' else None
    @property
    def args(self):return self.children[1:] if self.kind=='apply' else self.children

class Arena:
    def __init__(self,m=None):
        self.m=m;self.store=O.Objects(cap=2**31-1,alias_cap=0,wire_cap=0);self.rows={}
    def pay(self,k,n=1):
        if self.m is not None:self.m.pay(k,n)
    def make(self,kind,children=(),atom=None):
        self.pay('B_node',1+len(children))
        if kind not in ('atom','symbol','apply','tuple','list','set','record','pair'):raise Invalid('unknown B constructor')
        if type(children) is not tuple or any(not isinstance(c,B) or self.rows.get(c.ref.slot) is not c for c in children):raise Invalid('foreign B operand')
        if kind in ('atom','symbol'):
            if children or type(atom) not in (type(None),str,int,bool,Fraction) or (kind=='symbol' and (type(atom) is not str or not atom)):raise Invalid('invalid B atom')
        elif atom is not None:raise Invalid('unexpected B atom')
        if kind=='apply' and (not children or children[0].kind!='symbol'):raise Invalid('operation is not a symbol B')
        if kind=='pair' and len(children)!=2:raise Invalid('pair arity')
        if kind=='set':
            children=tuple(sorted(set(children),key=lambda c:json.dumps(self.pack(c),separators=(',',':'))))
        if kind=='record':
            if any(c.kind!='pair' or c.children[0].kind!='atom' or type(c.children[0].atom) is not str for c in children):raise Invalid('record field')
            children=tuple(sorted(children,key=lambda c:c.children[0].atom))
            if len(set(c.children[0].atom for c in children))!=len(children):raise Invalid('duplicate record field')
        ref=self.store.compose(tuple,(self.store.intern(kind),self.store.intern(atom),*(c.ref for c in children)))
        b=self.rows.get(ref.slot)
        if b is None:
            b=B(ref,kind,atom,children);self.rows[ref.slot]=b
        return b
    def atom(self,x):return self.make('atom',atom=x)
    def symbol(self,x):return self.make('symbol',atom=x)
    def call(self,op,*args):return self.make('apply',(self.symbol(op),*args))
    def seq(self,*args):return self.make('tuple',args)
    def datum(self,x):
        t=type(x)
        if t is FrozenMap:
            return self.call('data/finite-map',self.seq(*(self.seq(self.datum(k),self.datum(v)) for k,v in x.items())))
        if t in (str,int,bool,Fraction,type(None)):return self.atom(x)
        if t in (list,tuple,frozenset,set):
            return self.make({list:'list',tuple:'tuple',frozenset:'set',set:'set'}[t],tuple(self.datum(v) for v in x))
        if t is dict:
            return self.make('record',tuple(self.make('pair',(self.atom(k),self.datum(v))) for k,v in x.items()))
        raise Invalid('not portable B data')
    def value(self,b):
        self.pay('B_read')
        if b.kind=='atom':return b.atom
        if b.kind in ('tuple','list','set'):
            return {'tuple':tuple,'list':list,'set':frozenset}[b.kind](self.value(x) for x in b.children)
        if b.kind=='record':return {self.value(x.children[0]):self.value(x.children[1]) for x in b.children}
        if b.op=='data/finite-map':
            rows,=need(b,'data/finite-map',1)
            if rows.kind!='tuple' or any(r.kind!='tuple' or len(r.args)!=2 for r in rows.args):raise Invalid('finite-map row')
            pairs=[(self.value(r.args[0]),self.value(r.args[1])) for r in rows.args]
            if len(dict(pairs))!=len(pairs):raise Invalid('duplicate finite-map key')
            return FrozenMap(pairs)
        raise Invalid('not B literal data')
    def term(self,t):
        if not isinstance(t,T.Node):return self.datum(t)
        return self.call('term/'+t.op,*(self.term(x) for x in t.args))
    def to_term(self,b):
        self.pay('B_term_read')
        if b.kind=='apply' and b.op.startswith('term/'):
            return T.Node(b.op[5:],*(self.to_term(x) for x in b.args))
        return self.value(b)
    def pack(self,b):
        """Portable topological DAG root. No local IDs or untrusted callables."""
        order=[];ids={}
        def visit(x):
            if x in ids:return ids[x]
            self.pay('B_export');cs=[visit(y) for y in x.children]
            i=len(order);ids[x]=i;order.append([x.kind,R.encode(x.atom),cs]);return i
        root=visit(b);return {'nodes':order,'root':root}
    def unpack(self,d):
        if type(d) is not dict or set(d)!= {'nodes','root'} or type(d['nodes']) is not list:raise Invalid('B wire')
        done=[]
        for i,row in enumerate(d['nodes']):
            if type(row) is not list or len(row)!=3 or type(row[2]) is not list or any(type(j) is not int or not 0<=j<i for j in row[2]):raise Invalid('B wire is not a DAG')
            a=R.decode(row[1])
            if R.encode(a)!=row[1]:raise Invalid('noncanonical B atom')
            done.append(self.make(row[0],tuple(done[j] for j in row[2]),a))
        if type(d['root']) is not int or d['root']!=len(done)-1 or not done:raise Invalid('B root')
        b=done[-1]
        if self.pack(b)!=d:raise Invalid('noncanonical or unreachable B nodes')
        return b

def need(b,op,n=None):
    if b.kind!='apply' or b.op!=op or n is not None and len(b.args)!=n:raise Invalid('expected '+op)
    return b.args

def show(b):
    if b.kind=='atom':return str(b.atom)
    if b.kind=='symbol':return b.atom
    if b.kind=='apply':return b.op+'('+', '.join(show(x) for x in b.args)+')'
    return b.kind+'('+', '.join(show(x) for x in b.children)+')'
