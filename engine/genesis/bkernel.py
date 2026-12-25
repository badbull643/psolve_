"""Arithmetic built from B objects and elementary operations only.

What is given (the kernel) is the meaning of B's constructors and of the elementary operations, and nothing about
numbers:

    B objects      the empty tuple (); push(t, x), t with one more child x; pair(a, b), the tuple (a, b);
                   true and false
    combine        join(t, u)      t's children followed by u's
    separate       rest(t)         t without one child (a mark, on naturals); first, second of a pair
    compare        same(a, b)      the same object;  choose(c, a, b);  not, and, or
    repeat         fold(f, a, t)   f applied once per child of t, left to right, starting from a

A natural is a tuple of marks, and a mark is the empty tuple. The prover's Z and S are names for () and
push(t, ()): induction on naturals is induction on "empty, or one more child".

Every arithmetic operation is a B3 program (genesis/b3.py syntax) over these. ARITHMETIC holds them, in fold form so
that each one is total:

    add(a, b)  = join(a, b)
    mul(a, b)  = fold(join(acc, b), (), a)            one copy of b per mark of a
    pow(a, b)  = fold(mul(acc, a), one, b)
    sub(a, b)  = fold(rest(acc), a, b)                 one mark removed per mark of b; never below ()
    le(a, b)   = same(sub(a, b), ())
    lt(a, b)   = le(push(a, ()), b)
    divmod(a, b) = fold(choose(same(push(r, ()), b), pair(push(q, ()), ()), pair(q, push(r, ()))), pair((), ()), a)
                 with q, r the first and second of acc
    quot = first(divmod), mod = second(divmod)

compile_program() turns such a program into first-order definitions by cases, mechanically. Each fold becomes a new
function: F((), ...) = start; F(push(t, x), ...) = body with acc := F(t, ...). choose becomes if-then-else, and
library calls become calls. No equation about numbers is written by hand: the prover's equations are the compiled
programs, plus the kernel's own.
"""
from . import b3
from . import defs as D

Z, T, F = D.Z, D.T, D.F
x, y, a, b, t, u = D.v('x'), D.v('y'), D.v('a'), D.v('b'), D.v('t'), D.v('u')


def S(n):
    return D.S(n)


# ---------------------------------------------------------------- the kernel: B constructors, elementary operations
KERNEL = [
    ('eqn', 'bool', [(('eqn', Z, Z), T), (('eqn', Z, S(y)), F), (('eqn', S(x), Z), F),
                     (('eqn', S(x), S(y)), ('eqn', x, y))]),                         # same, on tuples of marks
    ('ite', 'nat', [(('ite', T, a, b), a), (('ite', F, a, b), b)]),                    # choose, natural branches
    ('itep', 'pair', [(('itep', T, a, b), a), (('itep', F, a, b), b)]),                # choose, pair branches
    ('iteb', 'bool', [(('iteb', T, a, b), a), (('iteb', F, a, b), b)]),                # choose, boolean branches
    ('not', 'bool', [(('not', T), F), (('not', F), T)]),
    ('and', 'bool', [(('and', T, y), y), (('and', F, y), F)]),
    ('or', 'bool', [(('or', T, y), T), (('or', F, y), y)]),
    ('ind', 'nat', [(('ind', T), S(Z)), (('ind', F), Z)]),                             # choose(c, (()), ())
    ('first', 'nat', [(('first', ('pair', a, b)), a)]),
    ('second', 'nat', [(('second', ('pair', a, b)), b)]),
    ('rest', 'nat', [(('rest', Z), Z), (('rest', S(x)), x)]),                          # drop one mark
    ('join', 'nat', [(('join', t, Z), t), (('join', t, S(u)), S(('join', t, u)))]),    # combine
]
SIGNATURES = {
    'eqn': (('nat', 'nat'), 'bool'), 'ite': (('bool', 'nat', 'nat'), 'nat'), 'itep': (('bool', 'pair', 'pair'), 'pair'),
    'iteb': (('bool', 'bool', 'bool'), 'bool'), 'not': (('bool',), 'bool'), 'and': (('bool', 'bool'), 'bool'),
    'or': (('bool', 'bool'), 'bool'), 'ind': (('bool',), 'nat'), 'first': (('pair',), 'nat'),
    'second': (('pair',), 'nat'), 'rest': (('nat',), 'nat'), 'join': (('nat', 'nat'), 'nat'),
}

# ---------------------------------------------------------------- arithmetic as B3 programs
I0, I1, X, ACC = ('in', 0), ('in', 1), ('x',), ('acc',)
EMPTY = ('k', ())


def call(name, *args):
    return ('call', name)+args


def mark(t):
    return ('push', t, EMPTY)


ARITHMETIC = [                                # (name, arity, result kind, program) in dependency order
    ('add', 2, 'nat', ('join', I0, I1)),
    ('mul', 2, 'nat', ('fold', ('join', ACC, I1), EMPTY, I0)),
    ('pow', 2, 'nat', ('fold', call('mul', ACC, I0), mark(EMPTY), I1)),
    ('sub', 2, 'nat', ('fold', ('rest', ACC), I0, I1)),
    ('le', 2, 'bool', ('same', call('sub', I0, I1), EMPTY)),
    ('lt', 2, 'bool', call('le', mark(I0), I1)),
    ('divmod', 2, 'pair', ('fold', ('choose', ('same', mark(('second', ACC)), I1),
                                    ('pair', mark(('first', ACC)), EMPTY),
                                    ('pair', ('first', ACC), mark(('second', ACC)))),
                           ('pair', EMPTY, EMPTY), I0)),
    ('quot', 2, 'nat', ('first', call('divmod', I0, I1))),
    ('mod', 2, 'nat', ('second', call('divmod', I0, I1))),
]


# ---------------------------------------------------------------- running the programs on B objects
def lib():
    return {name: (ar, prog) for name, ar, _, prog in ARITHMETIC}


def b3_run(name, *args):
    """Run an arithmetic program on B objects with the reference interpreter (rest, first, second as kernel)."""
    return run(call(name, *[('in', i) for i in range(len(args))]), tuple(args), None, None)


def run(p, inputs, xv, acc):
    h = p[0]
    if h == 'in':
        return inputs[p[1]]
    if h == 'x':
        return xv
    if h == 'acc':
        return acc
    if h == 'k':
        return p[1]
    if h == 'call':
        ar, body = lib()[p[1]]
        return run(body, tuple(run(q, inputs, xv, acc) for q in p[2:]), None, None)
    if h == 'fold':
        v = run(p[2], inputs, xv, acc)
        for c in run(p[3], inputs, xv, acc):
            v = run(p[1], inputs, c, v)
        return v
    if h == 'choose':
        return run(p[2], inputs, xv, acc) if run(p[1], inputs, xv, acc) else run(p[3], inputs, xv, acc)
    vals = [run(q, inputs, xv, acc) for q in p[1:]]
    if h == 'rest':
        return vals[0][1:]                      # one mark fewer; () stays ()
    if h == 'first':
        return vals[0][0]
    if h == 'second':
        return vals[0][1]
    return b3.apply(h, vals, b3.Meter(10**9))


# ---------------------------------------------------------------- compiling programs to definitions
class Compiler:
    def __init__(self, theory):
        self.th = theory
        self.sigs = dict(SIGNATURES)
        self.kinds = {name: k for name, _, k, _ in ARITHMETIC}
        self.count = 0

    def kind(self, p, ctx):
        h = p[0]
        if h == 'in':
            return 'nat'
        if h == 'acc':
            return ctx['acc']
        if h == 'x':
            return 'nat'                         # a child of a natural is a mark
        if h == 'k':
            return 'nat' if p[1] == () else 'bool'
        if h in ('push', 'join', 'rest', 'first', 'second'):
            return 'nat'
        if h == 'pair':
            return 'pair'
        if h in ('same', 'not', 'and', 'or'):
            return 'bool'
        if h == 'choose':
            return self.kind(p[2], ctx)
        if h == 'call':
            return self.kinds[p[1]]
        if h == 'fold':
            return self.kind(p[2], ctx)
        raise ValueError(f'cannot compile {h}')

    def term(self, p, ins, ctx):
        """A program as a term; ins maps input positions to terms, ctx holds acc and x."""
        h = p[0]
        if h == 'in':
            return ins[p[1]]
        if h == 'acc':
            return ctx['acc_term']
        if h == 'x':
            return ctx['x_term']
        if h == 'k':
            if p[1] == ():
                return Z
            return T if p[1] is True else F
        if h == 'push':
            if p[2] != EMPTY:
                raise ValueError('a natural gets only marks')
            return S(self.term(p[1], ins, ctx))
        if h in ('join', 'rest', 'first', 'second', 'not', 'and', 'or', 'pair'):
            return (h,)+tuple(self.term(q, ins, ctx) for q in p[1:])
        if h == 'same':
            return ('eqn', self.term(p[1], ins, ctx), self.term(p[2], ins, ctx))
        if h == 'choose':
            k = self.kind(p[2], ctx)
            head = {'nat': 'ite', 'pair': 'itep', 'bool': 'iteb'}[k]
            return (head,)+tuple(self.term(q, ins, ctx) for q in p[1:])
        if h == 'call':
            return (p[1],)+tuple(self.term(q, ins, ctx) for q in p[2:])
        if h == 'fold':
            return self.fold(p, ins, ctx)
        raise ValueError(f'cannot compile {h}')

    def fold(self, p, ins, ctx):
        """fold(f, start, over) becomes F(over, free...) with F((), ...) = start, F(push(m, x), ...) = f."""
        f, start, over = p[1], p[2], p[3]
        free = sorted({u for q in (f, start) for u in inputs_of(q)})
        self.count += 1
        name = f'{ctx["name"]}.f{self.count}'
        m = D.v('m_')
        fv = [D.v(f'i{i}') for i in free]
        local = {i: D.v(f'i{i}') for i in free}
        acc_kind = self.kind(start, ctx)
        rec = (name, m)+tuple(fv)
        body = self.term(f, local, dict(ctx, acc=acc_kind, acc_term=rec, x_term=Z))
        first = self.term(start, local, dict(ctx, acc=ctx.get('acc'), acc_term=ctx.get('acc_term'),
                                             x_term=ctx.get('x_term')))
        eqs = [((name, Z)+tuple(fv), first), ((name, S(m))+tuple(fv), body)]
        self.th.define(name, eqs, 'bool' if acc_kind == 'bool' else 'nat' if acc_kind == 'nat' else acc_kind)
        self.sigs[name] = (('nat',)*(1+len(fv)), acc_kind)
        return (name, self.term(over, ins, ctx))+tuple(ins[i] for i in free)

    def program(self, name, arity, kind, prog):
        ins = {i: D.v(v) for i, v in enumerate(['a', 'b', 'c'][:arity])}
        body = self.term(prog, ins, dict(name=name, acc=None, acc_term=None, x_term=None))
        self.th.define(name, [((name,)+tuple(ins[i] for i in range(arity)), body)], kind)
        self.sigs[name] = (('nat',)*arity, kind)


def inputs_of(p, out=None):
    out = set() if out is None else out
    if p[0] == 'in':
        out.add(p[1])
    elif p[0] not in ('acc', 'x', 'k'):
        for q in p[1:]:
            if isinstance(q, tuple):
                inputs_of(q, out)
    return out


def theory():
    """The base theory: the kernel, then every arithmetic program compiled. Returns (theory, signatures)."""
    th = D.Theory(())
    for name, kind, eqs in KERNEL:
        th.define(name, eqs, kind)
    c = Compiler(th)
    for name, arity, kind, prog in ARITHMETIC:
        c.program(name, arity, kind, prog)
    th.sigs = c.sigs
    # what sums and products unfold to: kept, not generalised, when a stuck goal is turned into a lemma
    th.arith = {'Z', 'S', 'add', 'mul', 'join'} | {n for n in th.order if n.startswith('mul.')}
    return th
