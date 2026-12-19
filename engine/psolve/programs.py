"""V129 virtual register composition, exact CSE and pruning.

Archived structural functions recovered verbatim on a restricted proof-program
container. The only executable instruction is an explicit local proof rule;
all register links are checked. No numeric schemas, polynomial algebra, domain
iteration or old checker imported.
"""
from dataclasses import dataclass
from . import base_objects as O,proof_rules as Q
from .program_kernel import Invalid
MAX_INPUTS=128
MAX_STEPS=4096
def index(i,n):return type(i) is int and 0<=i<n
@dataclass(frozen=True)
class Procedure:
    arity:int
    code:tuple
    results:tuple
    def __post_init__(self):
        if type(self.arity)is not int or not 0<=self.arity<=MAX_INPUTS or len(self.code)>MAX_STEPS:raise Invalid('procedure size')
        for k,(op,refs,guards,arg) in enumerate(self.code):
            if op!='proof-local' or guards or any(not index(i,self.arity+k) for i in refs):raise Invalid('unlinked proof instruction')
            O.need(arg,'program/local',3)
        if not self.results or any(not index(i,self.arity+len(self.code)) for i in self.results):raise Invalid('procedure result')
def compose(arity,calls,results):
    """Inline calls connected by virtual result registers. Each call contributes
    its ordered outputs, not its private internal registers."""
    if type(arity) is not int or not 0<=arity<=MAX_INPUTS:raise ValueError('composition arity')
    virtual=list(range(arity));code=[]
    for p,inputs in calls:
        if len(inputs)!=p.arity or any(not index(i,len(virtual)) for i in inputs):raise ValueError('invalid composition wire')
        m=[virtual[i] for i in inputs]
        for op,rs,gs,arg in p.code:
            code.append((op,tuple(m[i] for i in rs),tuple(m[i] for i in gs),arg));m.append(arity+len(code)-1)
        virtual.extend(m[i] for i in p.results)
        if len(code)>MAX_STEPS:raise ValueError('composition step limit')
    if any(not index(i,len(virtual)) for i in results):raise ValueError('bad composition result')
    return Procedure(arity,tuple(code),tuple(virtual[i] for i in results))

def cse(p):
    """Exact common instruction elimination, same actual parents/guards/schema."""
    mapping=list(range(p.arity));code=[];seen={}
    for op,rs,gs,arg in p.code:
        inst=op,tuple(mapping[i] for i in rs),tuple(mapping[i] for i in gs),arg
        if inst not in seen:
            seen[inst]=p.arity+len(code);code.append(inst)
        mapping.append(seen[inst])
    return Procedure(p.arity,tuple(code),tuple(mapping[i] for i in p.results))
def prune(p):
    """Remove dead instructions; preserves results on original legal bindings.
    Can broaden applicability by eliminating irrelevant failed checks."""
    todo=list(p.results);used=set()
    while todo:
        i=todo.pop()
        if i<p.arity or i in used:continue
        used.add(i);_,rs,gs,_=p.code[i-p.arity];todo.extend(rs+gs)
    mapping={i:i for i in range(p.arity)};code=[]
    for i in sorted(used):
        op,rs,gs,arg=p.code[i-p.arity]
        code.append((op,tuple(mapping[j] for j in rs),tuple(mapping[j] for j in gs),arg));mapping[i]=p.arity+len(code)-1
    return Procedure(p.arity,tuple(code),tuple(mapping[i] for i in p.results))


def from_proof(a,m,p):
    goal,rule,payload,children=O.need(p,'proof/step',4)
    m.pay('program_extract')
    subs=tuple(from_proof(a,m,x) for x in children.args)
    n=len(subs)
    local=Procedure(n,(('proof-local',tuple(range(n)),(),a.call('program/local',goal,rule,payload)),),(n,))
    m.pay('program_compose',1+sum(len(q.code) for q in subs))
    return compose(0,tuple((q,()) for q in subs)+((local,tuple(range(n))),),(n,))
def checked(a,m,p):
    prog=from_proof(a,m,p);m.pay('program_optimize',2*len(prog.code)+1)
    prog=prune(cse(prog));register=[]
    for op,refs,guards,arg in prog.code:
        m.pay('program_instruction')
        g,r,pl=O.need(arg,'program/local',3)
        needs=Q.checked_premises(a,m,g,r.atom,pl.args)
        ps=tuple(register[i] for i in refs)
        if len(needs)!=len(ps) or any(O.need(q,'proof/step',4)[0] is not n for n,q in zip(needs,ps)):raise Invalid('program premise mismatch')
        register.append(Q.proof(a,g,r.atom,pl.args,ps))
    if len(prog.results)!=1 or register[prog.results[0]] is not p:raise Invalid('program reconstruction mismatch')
    return len(prog.code)
