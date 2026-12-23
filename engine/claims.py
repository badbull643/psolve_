"""Search for a finite cover of a nested or unbounded integer claim.

The input is forall(a, D, forall(b, E, P)) or the same chain of exists. Try small
points first, since one of them can decide the claim. Otherwise try to settle the
whole box. A cell that resists names the polynomial responsible, and that
polynomial proposes the next split. Remainders ask for residue classes, equations
for a modulus without solutions, inequalities for a cut or an ordering.

Several moves usually apply. A policy chooses one (claim_policy.py). If that runs
out of its share, compare the moves by one step of lookahead instead.

The result is a list of splits for the boundary, which proves the claim again
from the original statement with separate code (boundary/box.py).
"""
from fractions import Fraction
from itertools import product
from math import comb, gcd

from inquiry.spaces import require, UNSUPPORTED
from psolve.universal_discovery import Exhausted, Meter

KIND = 'box_cover/v1'
LIMIT = 20000
AXES = 4
# Supplied pieces switched off for an ablation run (see supplied.py). Empty in normal use.
OFF = set()
# How often each supplied piece succeeded during a search. Never charged to a meter.
FIRED = {}
# A replacement the engine built for a switched-off piece, by name (see claim_settle.py). Empty in normal use.
SUBSTITUTE = {}
# Arguments the boundary has and the engine has no copy of. Only a substitute can aim at them.
MISSING = ('amgm',)


def fired(name):
    FIRED[name] = FIRED.get(name, 0)+1


class Question(Exception):
    """Why a cell is unsettled. need lists polynomials whose sign would settle it."""
    def __init__(self, kind, p, d=0):
        self.kind, self.p, self.d = kind, p, d


def parse(task):
    levels, op = [], task.op
    require(op in ('term/forall','term/exists'), 'need a quantified claim')
    while task.op == op:
        var, dom, body = task.args
        require(dom.op == 'term/dom_integers', 'need integer ranges')
        levels.append((var, *dom.args))
        task = body
    names = [v.args[0].atom for v,_,_ in levels]
    require(len(levels) <= AXES and len(set(names)) == len(names), 'unsupported quantifiers')
    return op == 'term/forall', levels, task


def none(t):
    return t.op == 'term/const' and t.args[0].atom is None


def unbounded(task):
    return any(none(x) for level in parse(task)[1] for x in level[1:])


def applicable(task):
    """Single finite ranges already have a specialist."""
    if task.op not in ('term/forall','term/exists'):
        return False
    try:
        _, levels, _ = parse(task)
    except UNSUPPORTED:
        return False
    return len(levels) > 1 or any(none(x) for x in levels[0][1:])


def point(t, env, m):
    """Evaluate a term at one assignment."""
    m.pay('claim_point')
    op, args = t.op[5:], t.args
    if op == 'const':
        v = args[0].atom
        require(type(v) in (int,bool), 'unsupported constant')
        return v
    if op == 'var':
        require(t in env, 'free variable')
        return env[t]
    if op in ('and','or'):
        return next((v for v in (point(x,env,m) for x in args) if v is (op=='or')), op=='and')
    if op == 'if':
        return point(args[1 if point(args[0],env,m) else 2],env,m)
    xs = [point(x,env,m) for x in args]
    if op == 'not':
        return not xs[0]
    if op in ('neg','abs'):
        return -xs[0] if op=='neg' else abs(xs[0])
    a,b = xs
    if op in ('mod','floordiv'):
        require(b > 0, 'need positive divisor')
        return a%b if op=='mod' else a//b
    if op == 'pow':
        require(0 <= b <= 24 and a.bit_length() < 2000, 'power outside search')
        return a**b
    table = dict(add=lambda:a+b, sub=lambda:a-b, mul=lambda:a*b, lt=lambda:a<b, le=lambda:a<=b,
                 eq=lambda:a==b, ne=lambda:a!=b)
    require(op in table, 'unsupported scalar '+op)
    return table[op]()


def squares(p, n):
    """Exact test that a quadratic is nonnegative on all reals."""
    size = n+1
    a = [[Fraction(0)]*size for _ in range(size)]
    for e,c in p.items():
        where = [i for i,k in enumerate(e,1) for _ in range(k)]
        if len(where) > 2:
            return False
        i,j = ([0]*(2-len(where)))+where
        a[i][j] += Fraction(c,2)
        a[j][i] += Fraction(c,2)
    for i in range(size):
        if a[i][i] < 0 or not a[i][i] and any(a[i][i:]):
            return False
        for j in range(i+1,size) if a[i][i] else ():
            r = a[i][j]/a[i][i]
            a[j] = [x-r*y for x,y in zip(a[j],a[i])]
    return True


def axis(i, n):
    return tuple(int(j==i) for j in range(n))


class Cell:
    """Coordinates u >= 0 with sizes (None for no end). where[i] gives original
    coordinate i as a linear form in u. An inexact cell may contain extra points."""
    def __init__(self, sizes, m, where=(), exact=True):
        self.sizes, self.m, self.where, self.exact = sizes, m, where, exact
        self.n = len(sizes)
        self.one = (0,)*self.n
        self.env, self.given = {}, []

    def constant(self, v):
        return {self.one:v} if v else {}

    def join(self, p, q, k=1):
        self.m.pay('claim_algebra',1+len(q))
        out = dict(p)
        for e,c in q.items():
            out[e] = out.get(e,0)+k*c
        require(len(out) <= 400, 'too many terms')
        return {e:c for e,c in out.items() if c}

    def times(self, p, q):
        self.m.pay('claim_algebra',1+len(p)*len(q))
        out = {}
        for e,a in p.items():
            for f,b in q.items():
                g = tuple(x+y for x,y in zip(e,f))
                require(sum(g) <= 24, 'degree limit')
                out[g] = out.get(g,0)+a*b
        require(all(c.bit_length() <= 2048 for c in out.values()), 'coefficient limit')
        return {e:c for e,c in out.items() if c}

    def plain(self, p):
        low = 0
        for e,c in p.items():
            if c < 0:
                for k,n in zip(e,self.sizes):
                    if k and n is None:
                        return False
                    if k:
                        c *= (n-1)**k
            low += c if c < 0 or e == self.one else 0
        return low >= 0

    def positive(self, p, given=True):
        for h in [{},*(self.given if given else ())]:
            q = self.join(p,h,-1)
            self.m.pay('claim_sign',1+len(q)+self.n**3)
            for name,test in (('termwise',lambda:self.plain(q)),('squares',lambda:squares(q,self.n)),
                              ('even squares',lambda:squares(
                                  {e:c for e,c in q.items() if c<0 or not any(k%2 for k in e)},self.n))):
                if name not in OFF and test():
                    fired(name)
                    return True
                if name in OFF and name in SUBSTITUTE and SUBSTITUTE[name](q,self.sizes,self.m):
                    fired('substitute '+name)
                    return True
            for name in MISSING:
                if name in SUBSTITUTE and SUBSTITUTE[name](q,self.sizes,self.m):
                    fired('substitute '+name)
                    return True
        if given and 'exchange' not in OFF and any(self.exchanged(p,j) for j in range(len(self.given))):
            fired('exchange')
            return True
        return False

    def exchanged(self, p, j):
        """Use h = s - r as a coordinate in place of s."""
        h = self.given[j]
        for i in range(self.n):
            e = tuple(int(k==i) for k in range(self.n))
            if h.get(e) == 1 and not any(f[i] for f in h if f != e):
                break
        else:
            return False
        # s = h + r. The coordinate now holding h starts at zero without an end.
        s = {**{f:-c for f,c in h.items()},e:1}

        def rewrite(q):
            out = {}
            for f,c in q.items():
                part = {f[:i]+(0,)+f[i+1:]:c}
                for _ in range(f[i]):
                    part = self.times(part,s)
                out = self.join(out,part)
            return out
        cell = Cell(self.sizes[:i]+[None]+self.sizes[i+1:],self.m)
        cell.given = [rewrite(q) for k,q in enumerate(self.given) if k != j]
        return cell.positive(rewrite(p))

    def negate(self, p):
        return {e:-c for e,c in p.items()}

    def less(self, a, b, strict):
        d = self.join(a,b,-1)
        one = self.constant(1)
        if self.positive(self.join(self.negate(d),one,-1) if strict else self.negate(d)):
            return True
        if self.positive(d if strict else self.join(d,one,-1)):
            return False
        raise Question('sign',d)

    def equal(self, a, b):
        d = self.join(a,b,-1)
        if not d:
            return True
        c = d.get(self.one,0)
        g = gcd(*(v for e,v in d.items() if e != self.one))
        one = self.constant(1)
        if g and c%g and 'gcd' not in OFF:
            fired('gcd')
            return False
        if 'gcd' in OFF and 'gcd' in SUBSTITUTE and SUBSTITUTE['gcd'](d,self.sizes,self.m):
            fired('substitute gcd')
            return False
        if not g or self.positive(self.join(d,one,-1)) or self.positive(self.join(self.negate(d),one,-1)):
            return False
        raise Question('equation',d)

    def divide(self, p, d):
        one = self.constant(1)
        if not self.positive(self.join(d,one,-1)):
            require(set(d) != {self.one} and d, 'need positive divisor')
            raise Question('sign',d)
        k = d.get(self.one,0)
        if set(d) == {self.one} and all(c%k==0 for e,c in p.items() if e != self.one):
            r = p.get(self.one,0)%k
            q = self.join(p,self.constant(r),-1)
            return {e:c//k for e,c in q.items()},self.constant(r)
        q = p.get(self.one,0)//k if k > 0 else 0
        r = self.join(p,d,-q)
        rest = self.join(self.join(d,r,-1),one,-1)
        if self.positive(r) and self.positive(rest):
            return self.constant(q),r
        if set(d) == {self.one}:
            raise Question('mod',p,k)
        raise Question('sign',rest if self.positive(r) else r)

    def defined(self, t):
        self.m.pay('claim_node')
        if t.op in ('term/const','term/var'):
            return
        for x in t.args:
            self.defined(x)
        if t.op in ('term/mod','term/floordiv'):
            d = self.read(t.args[1])
            if not self.positive(self.join(d,self.constant(1),-1)):
                require(set(d) != {self.one} and d, 'need positive divisor')
                raise Question('sign',d)

    def read(self, t):
        self.m.pay('claim_node')
        op, args = t.op[5:], t.args
        if op == 'const':
            v = args[0].atom
            require(type(v) in (int,bool), 'unsupported constant')
            return v if type(v) is bool else self.constant(v)
        if op == 'var':
            require(t in self.env, 'free variable')
            return self.env[t]
        if op in ('and','or'):
            stop, asked = op=='or', []
            for x in args:
                try:
                    if self.read(x) is stop:
                        return stop
                except Question as q:
                    # A later part may settle the whole, but only if this
                    # one has a value at every point of the cell.
                    self.defined(x)
                    asked.append(q)
            if asked:
                # Residues close in finitely many steps, so ask those first.
                raise next((q for q in asked if q.kind=='mod'),asked[0])
            return not stop
        if op == 'if':
            return self.read(args[1 if self.read(args[0]) else 2])
        if op == 'not':
            return not self.read(args[0])
        a = self.read(args[0])
        require(type(a) is dict, 'expected a number')
        if op == 'neg':
            return self.negate(a)
        if op == 'abs':
            if self.positive(a):
                return a
            if self.positive(self.negate(a)):
                return self.negate(a)
            raise Question('sign',a)
        b = self.read(args[1])
        require(type(b) is dict, 'expected a number')
        if op in ('add','sub'):
            return self.join(a,b,1 if op=='add' else -1)
        if op == 'mul':
            return self.times(a,b)
        if op in ('lt','le'):
            return self.less(a,b,op=='lt')
        if op in ('eq','ne'):
            return self.equal(a,b) is (op=='eq')
        if op in ('mod','floordiv'):
            return self.divide(a,b)[op=='mod']
        require(op == 'pow' and set(b) <= {self.one} and 0 <= b.get(self.one,0) <= 24, 'unsupported scalar '+op)
        out = self.constant(1)
        for _ in range(b.get(self.one,0)):
            out = self.times(out,a)
        return out

    def settle(self, neutral, levels, predicate):
        for i,(var,low,high,form) in enumerate(levels):
            t = {e:c for e,c in self.where[i].items() if not any(k and n==1 for k,n in zip(e,self.sizes))}
            if form == 'span':
                a = self.read(low)
                room = self.join(self.join(self.read(high),a,-1),t,-1)
                if self.positive(self.join(self.negate(room),self.constant(1),-1)):
                    return neutral
                if not self.positive(room,False):
                    self.given.append(room)
                self.env[var] = self.join(a,t)
            elif form == 'up':
                self.env[var] = self.join(self.read(low),t)
            elif form == 'down':
                self.env[var] = self.join(self.read(high),t,-1)
            else:
                self.env[var] = t if form=='plus' else self.join(self.constant(-1),t,-1)
        value = self.read(predicate)
        require(type(value) is bool, 'expected a predicate')
        if value is not neutral:
            if self.given:
                raise Question('sign',self.given[0])
            require(self.exact, 'cell may be empty')
        return value


def layouts(levels, m):
    """The same coordinates the boundary derives from the statement."""
    forms, sizes = [], []
    seen = {v for v,_,_ in levels}

    def closed(t):
        return t not in seen and all(closed(x) for x in t.args if hasattr(x,'op') and x.kind=='apply')
    for _,low,high in levels:
        if none(low) or none(high):
            forms.append(('plus','minus') if none(low) and none(high) else ('down',) if none(low) else ('up',))
            sizes.append(None)
        elif closed(low) and closed(high):
            a,b = point(low,{},m),point(high,{},m)
            require(type(a) is int and type(b) is int, 'integer ends needed')
            if b < a:
                return None
            forms.append(('up',))
            sizes.append(b-a+1)
        else:
            forms.append(('span',))
            sizes.append(None)
    n = len(sizes)
    where = [{axis(i,n):1} for i in range(n)]
    return [([(*x,f) for x,f in zip(levels,choice)],sizes,where,True) for choice in product(*forms)]


def locate(plan, coords, m):
    """Turn coordinates into an assignment, or None outside a dependent range."""
    env = {}
    for (var,low,high,form),t in zip(plan,coords):
        if form in ('up','span'):
            x = point(low,env,m)+t
            if form == 'span' and x > point(high,env,m):
                return None
        elif form == 'down':
            x = point(high,env,m)-t
        else:
            x = t if form=='plus' else -1-t
        env[var] = x
    return env


def small(sizes, reach):
    """Coordinates in growing shells. Include the far end of finite axes."""
    values = []
    for n in sizes:
        near = range(reach if n is None else min(reach,n))
        values.append([*near,*([n-1] if n is not None and n > reach else [])])
    return sorted(product(*values),key=lambda c:(max(c),sum(c),c))


def decisive(starts, neutral, predicate, m):
    reach = {1:400,2:40,3:12,4:6}[len(starts[0][1])]
    for index,(plan,sizes,_,_) in enumerate(starts):
        for coords in small(sizes,reach):
            env = locate(plan,coords,m)
            if env is None:
                continue
            value = point(predicate,env,m)
            require(type(value) is bool, 'expected a predicate')
            if value is not neutral:
                tree = [1]*index
                for i,t in enumerate(coords):
                    n = sizes[i]
                    if t:
                        tree += [['cut',i,t],1]
                    if n is None or n-t > 1:
                        tree.append(['cut',i,1])
                return tree+[0],[env[v] for v,*_ in plan]


def children(cell, action):
    """The two or more parts of a split, in the order the boundary visits them."""
    plan,sizes,where,exact = cell
    kind,i,k = action
    n,one = sizes[i],(0,)*len(sizes)
    u = axis(i,len(sizes))

    def move(j, form):
        v, out = axis(j,len(sizes)), []
        for w in where:
            q = {e:c for e,c in w.items() if e != v}
            for e,c in form.items() if v in w else ():
                q[e] = q.get(e,0)+w[v]*c
            out.append({e:c for e,c in q.items() if c})
        return out

    def size(j, v):
        return sizes[:j]+[v]+sizes[j+1:]
    if kind == 'cut':
        return [(plan,size(i,k),where,exact),(plan,size(i,None if n is None else n-k),move(i,{u:1,one:k}),exact)]
    if kind == 'stride':
        return [(plan,size(i,None if n is None else 1+(n-1-j)//k),move(i,{u:k,one:j}),exact) for j in range(k)]
    v = axis(k,len(sizes))
    ends = [x for x in (n,sizes[k]) if x is not None]
    low = min(ends) if ends else None
    return [(plan,size(k,low),move(i,{u:1,v:1}),exact and n is None),
            (plan,size(i,low),move(k,{u:1,v:1,one:1}),exact and sizes[k] is None)]


# ---------------------------------------------------------------- moves

def local(p, d, m):
    """Does p = 0 have no solution modulo d?"""
    used = [i for i in range(len(next(iter(p)))) if any(e[i] for e in p)]
    if d**len(used) > 3000:
        return False
    m.pay('claim_modulus',len(p)*d**len(used))
    return all(sum(c*product_mod(e,used,xs,d) for e,c in p.items())%d for xs in product(range(d),repeat=len(used)))


def product_mod(e, used, xs, d):
    out = 1
    for i,x in zip(used,xs):
        out = out*pow(x,e[i],d)%d
    return out


def residue_split(p, d, sizes):
    """A stride making the coefficients on one axis divisible by d."""
    best = None
    for i,n in enumerate(sizes):
        rows = [(e[i],c) for e,c in p.items() if e[i]]
        if not rows or all(c%d==0 for _,c in rows):
            continue
        k = next(k for k in range(2,d+1) if d%k==0 and all(c*k**e%d==0 for e,c in rows))
        if (n is None or k <= n) and k <= 128 and (best is None or k < best[2]):
            best = ['stride',i,k]
    return best


def shifted(p, i, k):
    """Substitute u_i + k for u_i."""
    out = {}
    for e,c in p.items():
        for j in range(e[i]+1):
            f = e[:i]+(j,)+e[i+1:]
            out[f] = out.get(f,0)+c*comb(e[i],j)*k**(e[i]-j)
    return {e:c for e,c in out.items() if c}


def merged(p, i, j, extra):
    """Substitute u_i + u_j + extra for u_i."""
    out = {}
    for e,c in p.items():
        for a in range(e[i]+1):
            for b in range(e[i]-a+1):
                rest = e[i]-a-b
                if rest and not extra:
                    continue
                f = list(e)
                f[i],f[j] = a,e[j]+b
                f = tuple(f)
                out[f] = out.get(f,0)+c*comb(e[i],a)*comb(e[i]-a,b)
    return {e:c for e,c in out.items() if c}


def live(p, sizes):
    return [i for i in range(len(sizes)) if sizes[i] != 1 and any(e[i] for e in p)]


def reduced(p):
    g = gcd(*p.values())
    return {e:c//g for e,c in p.items()}


def residue(q, cell, m, known):
    return residue_split(q.p,q.d,cell[1]) if q.d else None


def scan(q, cell, m, known):
    p = reduced(q.p)
    for d in known:
        action = residue_split(p,d,cell[1])
        if action:
            return action
    for d in MODULI:
        if local(p,d,m):
            known.append(d)
            return residue_split(p,d,cell[1])


def one_modulus(d):
    def move(q, cell, m, known):
        p = reduced(q.p)
        if d in known or local(p,d,m):
            if d not in known:
                known.append(d)
            return residue_split(p,d,cell[1])
    return move


def shift(q, cell, m, known):
    """The shortest prefix after which the sign no longer varies."""
    sizes, one = cell[1], (0,)*len(cell[1])
    for bits in range(41):
        k = 1 << bits
        for i in live(q.p,sizes):
            n = sizes[i]
            if n is not None and k >= n:
                continue
            p = shifted(q.p,i,k)
            m.pay('claim_cut',1+len(p))
            tail = Cell(sizes[:i]+[None if n is None else n-k]+sizes[i+1:],m)
            if tail.positive(p) or tail.positive(tail.negate(tail.join(p,{one:1}))):
                return ['cut',i,k]


def bisect(q, cell, m, known):
    finite = [(cell[1][i],i) for i in live(q.p,cell[1]) if cell[1][i] is not None]
    if finite:
        n,i = max(finite)
        return ['cut',i,n//2]


def peel(q, cell, m, known):
    """Take a growing prefix from the axis explored least so far."""
    one, best = (0,)*len(cell[1]), None
    for i in live(q.p,cell[1]):
        u = axis(i,len(cell[1]))
        reach = max((w.get(one,0)//w[u] for w in cell[2] if w.get(u,0) > 0),default=0)
        if best is None or reach < best[0]:
            best = reach,i
    if best:
        k,i = 1+best[0] if best[0] else 8,best[1]
        n = cell[1][i]
        return ['cut',i,k if n is None else min(k,n-1)]


def order(q, cell, m, known):
    """Compare two coordinates. Prefer the pair leaving least negative weight."""
    best = None
    axes = live(q.p,cell[1])
    for a,i in enumerate(axes):
        for j in axes[a+1:]:
            parts = merged(q.p,i,j,0),merged(q.p,j,i,1)
            m.pay('claim_order',sum(map(len,parts)))
            weight = sum(min(sum(c<0 for c in p.values()),sum(c>0 for c in p.values())) for p in parts)
            if best is None or weight < best[0]:
                best = weight,['order',i,j]
    return best and best[1]


def stride_by(k):
    def move(q, cell, m, known):
        axes = [i for i in live(q.p,cell[1]) if cell[1][i] is None or cell[1][i] >= k]
        if axes:
            return ['stride',max(axes,key=lambda i:(max(e[i] for e in q.p),-i)),k]
    return move


MODULI = (3,4,5,7,8,9,11,13,16,25,27)
MOVES = dict(residue=residue,scan=scan,shift=shift,bisect=bisect,peel=peel,order=order,
             parity=stride_by(2),third=stride_by(3),**{'mod'+str(d):one_modulus(d) for d in MODULI[:9]})
# Which moves make sense for each obstruction, in the supplied default order.
CHOICES = dict(mod=('residue','shift','bisect','peel','parity','third','order'),
               equation=('scan','shift','bisect','peel','order','parity','third',*('mod'+str(d) for d in MODULI[:9])),
               sign=('shift','bisect','peel','order','parity'))


def difficulty(q):
    """Coefficients standing in the way. Only used to compare moves on one cell."""
    if q.kind == 'mod':
        return sum(c%q.d != 0 for e,c in q.p.items() if any(e))
    if q.kind == 'equation':
        return len(q.p)
    return min(sum(c<0 for c in q.p.values()),sum(c>0 for c in q.p.values()))


def examine(cell, neutral, predicate, m):
    plan,sizes,where,exact = cell
    try:
        return Cell(sizes,m,where,exact).settle(neutral,plan,predicate)
    except Question as q:
        return q


def lookahead(q, cell, m, known, neutral, predicate):
    """Try every move for one step. Keep the results so that no cell is paid for twice."""
    best = None
    for name in CHOICES[q.kind]:
        if name in OFF:
            continue
        action = MOVES[name](q,cell,m,known)
        if action is None or action[0]=='stride' and action[2] > 32:
            continue
        parts = children(cell,action)
        results = [examine(c,neutral,predicate,m) for c in parts]
        stuck = [x for x in results if isinstance(x,Question)]
        worst = max((difficulty(x) for x in stuck),default=0)
        score = (worst >= difficulty(q),len(stuck),len(parts))
        if best is None or score < best[0]:
            best = score,name,action,parts,results
        if not stuck:
            break
    return best and best[1:]


def cover(starts, neutral, predicate, m, choose, trace):
    """Split until every cell is settled. trace records (position, question, move, cell)."""
    tree, known = [], []
    todo = [(c,None) for c in reversed(starts)]
    while todo:
        m.pay('claim_cell')
        require(len(tree)+len(todo) < LIMIT, 'cover too large')
        cell,result = todo.pop()
        if result is None:
            result = examine(cell,neutral,predicate,m)
        if not isinstance(result,Question):
            tree.append(0)
            if result is not neutral:
                return result,tree
            continue
        picked = choose(result,cell,m,known)
        require(picked is not None, 'no splitting move')
        name,action,*more = picked
        parts,results = more if more else (children(cell,action),[None]*len(children(cell,action)))
        trace.append((len(tree),result,name,cell))
        tree.append(action)
        todo.extend(reversed(list(zip(parts,results))))
    return neutral,tree


def by_policy(policy):
    """First applicable move in the order the policy gives for this obstruction."""
    def choose(q, cell, m, known):
        for name in policy(q,cell[1],m):
            if name in OFF:
                continue
            action = MOVES[name](q,cell,m,known)
            if action:
                return name,action
    return choose


def default(q, sizes, m):
    return CHOICES[q.kind]


FAILED = (Exhausted,TypeError,*UNSUPPORTED)


def prepare(task, m):
    neutral, levels, predicate = parse(task)
    return neutral,predicate,layouts(levels,m)


def within(cap, m, run):
    """Run on a separate meter and charge the same work to m, whatever happens."""
    sub = Meter(max(0,min(cap,m.cap-m.paid)))
    try:
        return run(sub)
    finally:
        for k,v in sub.count.items():
            m.pay(k,v)


def search(task, m, ev, policy=default, *, trace=None, fallback=None, deep=None, off=()):
    """off names supplied pieces to leave out of this search only, such as a menu the engine pruned."""
    if not off:
        return searching(task, m, ev, policy, trace, fallback, deep)
    saved = set(OFF)
    OFF.update(off)
    try:
        return searching(task, m, ev, policy, trace, fallback, deep)
    finally:
        OFF.clear()
        OFF.update(saved)


def searching(task, m, ev, policy, trace, fallback, deep):
    neutral,predicate,starts = prepare(task,m)
    ev.update(questions={})
    if starts is None:
        return neutral,[]
    ev['variables'] = len(starts[0][1])
    # Reserve most of the allowance for a proof.
    try:
        found = None if 'decisive' in OFF else within((m.cap-m.paid)//4,m,
                                                      lambda sub: decisive(starts,neutral,predicate,sub))
    except Exhausted:
        found = None
    if found:
        fired('stage decisive')
        ev['decided_by'] = found[1]
        return not neutral,found[0]
    trace = [] if trace is None else trace
    # A learned policy gets a bounded share. A supplied fallback order gets the
    # next one, so a bad strategy costs at most a third of the allowance.
    stages = [(policy,'policy')]+([(fallback,'fallback')] if fallback is not None else [])
    if deep is not None and 'deep search' not in OFF:
        # Exhaustive search to a fixed depth. With a library, a template that
        # matches the first obstruction is tried before the greedy stages.
        import claim_deep
        first = deep['library'] and deep['early'] and any(
            deep['library'].matching(q,c[1],m) for c in starts[:1]
            for q in [examine(c,neutral,predicate,m)] if isinstance(q,Question))
        stages.insert(0 if first else len(stages),('deep','deep'))
    for i,(order,name) in enumerate(stages):
        try:
            share = (m.cap-m.paid)//(len(stages)+1-i)
            if name == 'deep':
                learned = []
                out = within(share,m,lambda sub: claim_deep.deep(starts,neutral,predicate,sub,deep['library'],
                                                                 deep['depth'],learned,deep.get('compose',False)))
                import claim_policy
                # Keys are paid for only when this search keeps them, as in the fourth comparison.
                meter = m if deep['keep'] else Meter(10**9)
                ev['templates'] = [dict(keys=list(claim_policy.outline(q,sizes,meter)),template=t)
                                   for q,sizes,t in learned]
                if deep['keep'] and deep['library'] is not None:
                    for x in ev['templates']:
                        deep['library'].store(x['keys'],x['template'])
                ev['invented'] = len(learned)
            else:
                out = within(share,m,lambda sub: cover(starts,neutral,predicate,sub,by_policy(order),trace))
            ev['chosen_by'] = name
            fired('stage '+name)
            break
        except FAILED:
            trace.clear()
    else:
        require('lookahead' not in OFF, 'lookahead switched off')
        ev['chosen_by'] = 'lookahead'
        fired('stage lookahead')
        out = cover(starts,neutral,predicate,m,
                    lambda q,cell,m,known: lookahead(q,cell,m,known,neutral,predicate),trace)
    for _,q,name,_ in trace:
        ev['questions'][q.kind] = ev['questions'].get(q.kind,0)+1
    ev['moves'] = {n:sum(x[2]==n for x in trace) for n in sorted({x[2] for x in trace})}
    return out


def reserve(cap):
    return min(cap//8,50000)


def holding_back(run):
    return lambda ctx,cap: run(ctx,cap-reserve(cap))


def last_look(ctx, cap):
    return attempt(ctx,min(cap,50000))


def route(ctx, cap):
    """Leave most of the job to the established routes."""
    return attempt(ctx,min(cap//4,200000))


def attempt(ctx, cap):
    m = Meter(cap)
    ev = {}
    out = dict(status='no_candidate',evidence=ev)
    campaign = ctx.get('campaign')
    policy, fallback, deep, off = default, None, None, ()
    if campaign is not None:
        # The hub searches deeper and reads the moves it has invented. It stores
        # new ones only in learning modes (see questions_worker.review).
        import claim_deep
        library = claim_deep.Library()
        library.entries = campaign.state.get('claims',{}).get('library',[])
        deep = claim_deep.settings(library,early=bool(library.entries))
    if campaign is not None and campaign.state.get('claims'):
        import claim_policy
        state = campaign.state['claims']
        policy = claim_policy.reader(state)
        evolved = state.get('evolved',{})
        if evolved.get('strategy') or evolved.get('members'):
            fallback = claim_policy.reader(state,strategy=[])
        import claim_menu
        off = claim_menu.reader(state)
    substitutes = settle_substitutes(campaign, off, ctx.get('boundary'))
    amgm = None
    if campaign is not None and 'amgm' not in substitutes:
        import claim_amgm
        amgm = claim_amgm.learner(campaign.state, ctx.get('boundary'))
        if amgm is not None:
            substitutes['amgm'] = amgm
    SUBSTITUTE.update(substitutes)
    try:
        proof = direct_attempt(ctx,m,amgm)
        if proof is not None:
            ev.update(certificate=proof,proof_steps=len(proof['steps']),direct=True)
            out.update(status='candidate',answer=True,kind='computed')
            return dict(out,paid=m.paid)
        value,tree = search(ctx['task'],m,ev,policy,fallback=fallback,deep=deep,off=off)
        ev.update(cells=tree.count(0),certificate=dict(kind=KIND,tree=tree))
        out.update(status='candidate',answer=value,kind='computed')
        stepped(ctx,ev,tree,value)
    except (Exhausted,TypeError,*UNSUPPORTED) as err:
        out['reason'] = 'claim budget' if isinstance(err,Exhausted) else str(err)[:120] or 'declined'
    finally:
        SUBSTITUTE.clear()
    if amgm is not None:
        ev['amgm'] = amgm.evidence()
    asked = {slot:sub.found for slot,sub in substitutes.items()
             if slot != 'amgm' and (hasattr(sub,'ask') or sub.audit is not None)}
    if asked:
        import claim_settle
        ev['settle'] = {slot:[claim_settle.encode(*x) for x in claim_settle.unique(found)][:claim_settle.EVIDENCE]
                        for slot,found in asked.items()}
        ev['questions_asked'] = sum(len(f) for f in asked.values())
        ev['settle_audit'] = {slot:dict(checked=len(sub.found),wrong=sum(not y for _,_,y in sub.found))
                              for slot,sub in substitutes.items() if not hasattr(sub,'ask') and sub.audit is not None}
    return dict(out,paid=m.paid)


def direct_attempt(ctx, m, amgm):
    """Before searching for a cover: a direct step proof in the claim's own variables (stepwrite.direct), when the
    hub has learned AM-GM patterns or ctx asks for steps. Charged by the size of the claim and the patterns."""
    mission = ctx.get('mission')
    if not mission or not (ctx.get('steps') or (amgm is not None and amgm.patterns is not None)):
        return None
    import stepwrite
    m.pay('claim_direct',1+len(mission['term'])+(0 if amgm is None or amgm.patterns is None
                                                 else 8*len(amgm.patterns.patterns)))
    alloc = amgm.direct_allocations if amgm is not None and amgm.patterns is not None else None
    try:
        return stepwrite.direct(mission['term'],mission.get('parameters',{}),alloc)
    except Exception:
        return None


def stepped(ctx, ev, tree, value):
    """Offer a steps/v1 proof instead of the cover when one helps: when a substitute with its own allocations is in a
    switched-off slot (the boundary would otherwise search for its own), or when ctx asks for steps. The cover stays
    as the fallback certificate."""
    alloc = next((s.allocations for s in SUBSTITUTE.values() if hasattr(s,'allocations')),None)
    mission = ctx.get('mission')
    if not (ctx.get('steps') or alloc) or not mission:
        return
    import stepwrite
    stepwrite.ALLOCATOR = alloc
    try:
        proof,why = stepwrite.write(mission['term'],mission.get('parameters',{}),tree,value)
    finally:
        stepwrite.ALLOCATOR = None
    if proof is None:
        ev['steps_not_written'] = why
        return
    ev.update(fallback_certificate=ev['certificate'],certificate=proof,proof_steps=len(proof['steps']))


def settle_substitutes(campaign, off, boundary):
    """In the hub, a switched-off settle piece is replaced by its learned test, or else by questions to the boundary."""
    if campaign is None or not off:
        return {}
    import claim_settle
    d = campaign.state.get('claims',{}).get('settle',claim_settle.initial())
    out = {}
    for slot in claim_settle.SLOTS:
        if slot not in off:
            continue
        atoms = d['tests'].get(slot)
        ask = d['learn'] and boundary is not None and hasattr(boundary,'settles')
        if atoms:
            audit = boundary.settles if ask and not claim_settle.trusted(d,slot) else None
            out[slot] = claim_settle.Learned([tuple(a) for a in atoms],audit=audit)
        elif ask:
            out[slot] = claim_settle.Asking(boundary.settles)
    return out
