"""CP82. Search for equalities among definitions. No kernel rule added."""
from collections import Counter
from .b_inquiry import Inquiry
from .b_generations import O,L,U,Invalid,paths,LEAVES


def product(m,f,g):
    out=Counter()
    for (x,y),u in f.items():
        for (i,j),v in g.items():
            m.pay('ring_product')
            out[x+i,y+j]+=u*v
    return {k:v for k,v in out.items() if v}


def fraction(m,node,obligations):
    """Sparse integer polynomials in two variables. Every division contributes
    a nonzero condition, including those canceled during multiplication."""
    one={(0,0):1}
    m.pay('ring_node')
    if node.op=='lab/constant':
        v=node.args[0].atom
        if type(v) is not int:
            raise Invalid('expected integer')
        return ({(0,0):v} if v else {}),one
    if node.op=='lab/read':
        i=node.args[0].atom
        if type(i) is not int or i not in (0,1):
            raise Invalid('expected coordinate')
        return {(1-i,i):1},one
    if node.op not in L.OPS or len(node.args)!=2:
        raise Invalid('unsupported expression')
    (a,b),(c,d)=[fraction(m,x,obligations) for x in node.args]
    if node.op=='div':
        if not c:
            raise Invalid('identically zero denominator')
        obligations.append(c)
        return product(m,a,d),product(m,b,c)
    if node.op=='mul':
        return product(m,a,c),product(m,b,d)
    if node.op not in ('add','sub'):
        raise Invalid('unsupported operation')
    num=Counter(product(m,a,d))
    for k,v in product(m,b,c).items():
        num[k]+=v if node.op=='add' else -v
    return {k:v for k,v in num.items() if v},product(m,b,d)


def identity(m,p,q):
    guards=[]
    a,b=fraction(m,p,guards)
    c,d=fraction(m,q,guards)
    if product(m,a,d)!=product(m,b,c):
        return None
    return sorted(set(tuple(sorted((i,j,v) for (i,j),v in g.items()))
                      for g in guards if set(g)!={(0,0)}))


def symbols(m,p):
    if p.op in LEAVES:
        return ('x','y')[p.args[0].atom] if p.op=='lab/read' else str(p.args[0].atom)
    op={'add':'+','sub':'-','mul':'*','div':'/'}[p.op]
    return '('+op.join(symbols(m,x) for x in p.args)+')'


class Relations(Inquiry):
    def discover(self):
        """No target. Conjecture a relation on two points and check it
        independently as a conditional identity over the rational numbers."""
        a,m=self.a,self.m
        rows=[(3,5),(7,4)]
        named={}
        claims=[]
        for p in self.models:
            try:
                named[tuple(L.run(m,p,row) for row in rows)]=p
            except Invalid:
                pass
        for left in list(named):
            for right in list(named):
                for op in L.OPS:
                    m.pay('theory_propose')
                    try:
                        output=tuple(U.step(m,op,pair) for pair in zip(left,right))
                    except Invalid:
                        continue
                    if output not in named or output in (left,right):
                        continue
                    p=a.call(op,named[left],named[right])
                    q=named[output]
                    if p is q:
                        continue
                    guards=identity(m,p,q)
                    if guards is not None:
                        claims.append(a.call('theory/identity',p,q,a.datum(tuple(guards))))
        return claims

    def combine(self,rows):
        # Derive a prediction by matching combinations of acquired features
        # to the observations. Infer the map back by testing arithmetic heads.
        if self.models:
            a,m=self.a,self.m
            target=tuple(self.observations[tuple(row)] for row in rows)
            features={}
            cache=[{} for _ in rows]
            def vector(p):
                return tuple(L.run(m,p,row,c) for row,c in zip(rows,cache))
            for p in [*self.models,*self.atoms(len(rows[0]))]:
                for _,q in paths(p):
                    try:
                        v=vector(q)
                    except (Invalid,IndexError):
                        continue
                    if v==target:
                        yield q,None,None,None
                    features.setdefault(v,q)
            base=list(features.items())
            # Build candidate definitions lazily. No trial receives unseen data.
            for xs,p in base:
                for ys,q in base:
                    for op in L.OPS:
                        try:
                            v=tuple(U.step(m,op,pair) for pair in zip(xs,ys))
                        except Invalid:
                            continue
                        if v in features:
                            continue
                        node=a.call(op,p,q)
                        if v==target:
                            yield node,None,None,None
                        features[v]=node
            for xs,p in base:
                for op in L.OPS:
                    try:
                        diff=tuple(U.step(m,op,pair) for pair in zip(target,xs))
                    except Invalid:
                        continue
                    if diff in features:
                        q=features[diff]
                        for u,v in ((p,q),(q,p)):
                            for head in L.OPS:
                                yield a.call(head,u,v),None,None,None
    def hypotheses(self,rows):
        ordinary=super().hypotheses(rows)
        for result in ordinary:
            yield result
            if not self.expanded and self.m.paid>=self.trigger:
                self.expanded=True
                for candidate in self.combine(rows):
                    yield candidate

    def conjecture(self,observations):
        self.observations={tuple(row[:-1]):row[-1] for row in observations}
        self.trigger=self.m.paid+(self.m.cap-self.m.paid)//3
        self.expanded=False
        return super().conjecture(observations)
