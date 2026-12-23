"""A generic elementary language for tests on a polynomial and a cell, used to rebuild supplied pieces (H3).

A program reads one question: a polynomial p (exponent tuple -> integer coefficient) and the cell sizes (an
integer number of positions per axis, or None for an axis with no end). It answers yes or no.

Nothing in the language names a bound, a point or a divisibility argument. It has

  values     c (a term's coefficient), e (a term's exponent on one axis), n (an axis's size; undefined when the axis
             has no end), k (a small integer 2..K), and the constants 0, 1, 2;
  arithmetic add, sub, mul, min, max, pow, mod, div;
  comparison lt, le, eq; and, or, not;
  folds      sum, prod, min, max, all, any over the axes of a term, the terms of the polynomial, or the integers k;
             each fold may carry a filter (fold only the items where a test holds).

Values live in contexts: C (the question), T (one term), A (one axis of one term), K (one integer k for the question)
and KT (one term for one k). A value from a smaller context may be used in a larger one, so c can be used beside e,
and a value about the question can be used beside c. Folds go A->T, T->C, KT->K and K->C.

Undefined values (an axis with no end, division by zero, a value past 2**50) propagate through every operation except
that pow(x, 0) = 1. A program whose answer is undefined says no, which is the safe answer.

A program is a nested tuple: ('c',), ('const', 1), ('add', x, y), ('sum', 'T', body) or ('sum', 'T', body, filter).
The fold's tag names the context folded over.

Two evaluators share these meanings exactly: `run` with Python integers for the engine, and `Pool` with float64
arrays (exact for integers below 2**53) for search over many questions at once.
"""
import numpy as np

K = 32                                     # k ranges over 2..K-1
CAP = 2.0**50

INT_OPS = ('add', 'sub', 'mul', 'min', 'max', 'pow', 'mod', 'div')
CMP_OPS = ('lt', 'le', 'eq')
BOOL_OPS = ('and', 'or')
INT_FOLDS = ('sum', 'prod', 'fmin', 'fmax')
BOOL_FOLDS = ('all', 'any')
COMMUTATIVE = {'add', 'mul', 'min', 'max', 'eq', 'and', 'or'}
# Folds: the context folded over -> the context of the result.
FOLD_OUT = {'A': 'T', 'T': 'C', 'KT': 'K', 'K': 'C'}
LEAVES = {'c': 'T', 'e': 'A', 'n': 'A', 'k': 'K'}
# Which contexts a value may be used in: a context and every larger one.
ABOVE = {'C': {'C', 'T', 'A', 'K', 'KT'}, 'T': {'T', 'A', 'KT'}, 'A': {'A'}, 'K': {'K', 'KT'}, 'KT': {'KT'}}


def join(a, b):
    """The smallest context both a and b may be used in, or None."""
    for x in (a, b):
        y = b if x is a else a
        if x in ABOVE[y]:
            return x
    if {a, b} == {'A', 'K'} or {a, b} == {'A', 'KT'}:
        return None
    return 'KT'


def size(prog):
    if prog[0] == 'const' or len(prog) == 1:
        return 1
    if prog[0] == 'name':
        return 1
    return 1+sum(size(x) for x in prog[1:] if isinstance(x, tuple))


def show(prog):
    op = prog[0]
    if op == 'const':
        return str(prog[1])
    if op == 'name':
        return prog[1]
    if len(prog) == 1:
        return op
    if op in INT_FOLDS+BOOL_FOLDS:
        f = '' if len(prog) == 3 else ' where '+show(prog[3])
        return f"{op}_{prog[1]}({show(prog[2])}{f})"
    return f"{op}({', '.join(show(x) for x in prog[1:])})"


# ---------------------------------------------------------------- exact evaluation (Python integers)

def _int(x):
    return None if x is None or abs(x) > CAP else x


def _apply(op, a, b=None):
    if op == 'not':
        return None if a is None else (not a)
    if op == 'pow' and b == 0:
        return 1
    if a is None or b is None:
        return None
    if op == 'add':
        return _int(a+b)
    if op == 'sub':
        return _int(a-b)
    if op == 'mul':
        return _int(a*b)
    if op == 'min':
        return min(a, b)
    if op == 'max':
        return max(a, b)
    if op == 'pow':
        if b < 0 or b > 64:
            return None
        if abs(a) > 1 and b*(abs(a).bit_length()-1) > 50:
            return None                   # certainly past the cap; skip the huge power
        return _int(a**b)
    if op == 'mod':
        return None if b <= 0 else a % b
    if op == 'div':
        return None if b == 0 else a // b
    if op == 'lt':
        return a < b
    if op == 'le':
        return a <= b
    if op == 'eq':
        return a == b
    if op == 'and':
        return bool(a and b)
    if op == 'or':
        return bool(a or b)
    raise ValueError(op)


def _fold(op, values):
    if any(v is None for v in values):
        return None
    if op == 'sum':
        return _int(sum(values))
    if op == 'prod':
        out = 1
        for v in values:
            out = _int(out*v)
            if out is None:
                return None
        return out
    if op == 'fmin':
        return min(values) if values else None
    if op == 'fmax':
        return max(values) if values else None
    if op == 'all':
        return all(values)
    if op == 'any':
        return any(values)
    raise ValueError(op)


BINDS = {'A': 'a', 'T': 't', 'KT': 't', 'K': 'k'}
FREE = {'c': ('t',), 'e': ('t', 'a'), 'n': ('a',), 'k': ('k',)}


class Limit(Exception):
    pass


def free(x, names, memo):
    """The variables (t, a, k) a program part depends on."""
    if id(x) in memo:
        return memo[id(x)]
    op = x[0]
    if op == 'const':
        out = frozenset()
    elif op == 'name':
        out = free(names[x[1]], names, memo)
    elif op in FREE:
        out = frozenset(FREE[op])
    elif op in INT_FOLDS+BOOL_FOLDS:
        inner = free(x[2], names, memo) | (free(x[3], names, memo) if len(x) == 4 else frozenset())
        out = inner-{BINDS[x[1]]}
    else:
        out = frozenset().union(*(free(y, names, memo) for y in x[1:] if isinstance(y, tuple)))
    memo[id(x)] = out
    return out


def steps(prog, p, sizes, names=None, limit=None, short=False):
    """(answer, steps): the program's answer on one question, and how many parts it evaluated. A part is evaluated
    once for each value of the variables it depends on, so a fold that does not depend on an outer term is computed
    once. Past `limit` steps the evaluation stops and the answer is no.

    With short=True, all/any folds and and/or stop as soon as the answer is known. That can turn an undefined answer
    into a definite one, so it is used only for programs with no part that can be undefined."""
    terms = sorted(p.items())
    env = dict(t=None, a=None, k=None)
    names = names or {}
    deps, cache = {}, {}
    count = [0]

    def ev(x):
        op = x[0]
        if op == 'const':
            return x[1]
        if op == 'name':
            return ev(names[x[1]])
        if op == 'c':
            return terms[env['t']][1]
        if op == 'e':
            return terms[env['t']][0][env['a']]
        if op == 'n':
            return sizes[env['a']]
        if op == 'k':
            return env['k']
        k = (id(x),)+tuple(env[v] for v in sorted(free(x, names, deps)))
        if k in cache:
            return cache[k]
        count[0] += 1
        if limit is not None and count[0] > limit:
            raise Limit
        if op == 'not':
            out = _apply('not', ev(x[1]))
        elif op in INT_FOLDS+BOOL_FOLDS:
            over, body, filt = x[1], x[2], (x[3] if len(x) == 4 else None)
            var, items = {'A': ('a', range(len(sizes))), 'T': ('t', range(len(terms))),
                          'KT': ('t', range(len(terms))), 'K': ('k', range(2, K))}[over]
            saved, vals, out = env[var], [], 'pending'
            for i in items:
                env[var] = i
                if filt is not None:
                    f = ev(filt)
                    if f is None:
                        out = None
                        break
                    if not f:
                        continue
                v = ev(body)
                vals.append(v)
                if short and ((op == 'all' and v is False) or (op == 'any' and v is True)):
                    break
            env[var] = saved
            if out == 'pending':
                out = _fold(op, vals)
        elif short and op in ('and', 'or'):
            a = ev(x[1])
            out = a if (a is False and op == 'and') or (a is True and op == 'or') else _apply(op, a, ev(x[2]))
        else:
            out = _apply(op, ev(x[1]), ev(x[2]))
        cache[k] = out
        return out

    try:
        return ev(prog) is True, count[0]
    except (OverflowError, ZeroDivisionError):
        return False, count[0]
    except Limit:
        return False, count[0]


def run(prog, p, sizes, names=None):
    """The program's answer on one question: True, or False when it says no or is undefined."""
    return steps(prog, p, sizes, names)[0]


# ---------------------------------------------------------------- vectorised evaluation over many questions

class Pool:
    """Many questions laid out so that one array operation evaluates a program part on all of them.

    Each context has one row per item: C a question, T a term, A an axis of a term, K a (question, k) pair and KT a
    (term, k) pair. `up[(x, y)]` maps each row of context y to its row in context x, for using x-values in y."""

    def __init__(self, questions):
        self.questions = questions
        qid, coef, tid, ax, ex, nn = [], [], [], [], [], []
        for q, (p, sizes) in enumerate(questions):
            for e, c in sorted(p.items()):
                t = len(coef)
                qid.append(q)
                coef.append(c)
                for a, n in enumerate(sizes):
                    tid.append(t)
                    ax.append(a)
                    ex.append(e[a])
                    nn.append(np.nan if n is None else n)
        self.Q, self.T = len(questions), len(coef)
        qid, tid = np.array(qid, dtype=np.int64), np.array(tid, dtype=np.int64)
        ks = np.arange(2, K)
        nk = len(ks)
        self.rows = dict(C=self.Q, T=self.T, A=len(tid), K=self.Q*nk, KT=self.T*nk)
        # Maps from a smaller context's rows into a larger one's.
        kq = np.repeat(np.arange(self.Q), nk)                     # K row -> question
        ktt = np.repeat(np.arange(self.T), nk)                    # KT row -> term
        ktk = np.tile(np.arange(nk), self.T)                      # KT row -> k index
        self.up = {('C', 'T'): qid, ('C', 'A'): qid[tid], ('T', 'A'): tid, ('C', 'K'): kq,
                   ('C', 'KT'): qid[ktt], ('T', 'KT'): ktt, ('K', 'KT'): qid[ktt]*nk+ktk}
        # Groups for folds: each row of the inner context belongs to one row of the outer context.
        self.group = {'A': tid, 'T': qid, 'KT': qid[ktt]*nk+ktk, 'K': kq}
        self.leaf = dict(c=np.array(coef, dtype=float), e=np.array(ex, dtype=float), n=np.array(nn, dtype=float),
                         k=np.tile(ks.astype(float), self.Q))
        self.work = 0

    def lift(self, v, frm, to):
        if frm == to:
            return v
        if (frm, to) not in self.up:
            raise ValueError(f'a value of {frm} cannot be used in {to}')
        return v[self.up[(frm, to)]]

    def const(self, v, ctx='C'):
        return np.full(self.rows[ctx], float(v))

    # Every operation adds the length of its result to `work`, the deterministic cost reported by the searches.

    def apply(self, op, a, b=None):
        n = len(a)
        self.work += n
        with np.errstate(all='ignore'):
            if op == 'not':
                return np.where(np.isnan(a), np.nan, 1.0-a)
            if op == 'add':
                r = a+b
            elif op == 'sub':
                r = a-b
            elif op == 'mul':
                r = a*b
            elif op == 'min':
                r = np.fmin(a, b)
                r[np.isnan(a) | np.isnan(b)] = np.nan
            elif op == 'max':
                r = np.fmax(a, b)
                r[np.isnan(a) | np.isnan(b)] = np.nan
            elif op == 'pow':
                ok = (b >= 0) & (b <= 64) & (b == np.floor(b))
                r = np.where(ok, np.power(a, np.where(ok, b, 0)), np.nan)
                r = np.where(b == 0, 1.0, r)
            elif op == 'mod':
                r = np.where(b > 0, np.mod(a, np.where(b > 0, b, 1)), np.nan)
            elif op == 'div':
                r = np.where(b != 0, np.floor_divide(a, np.where(b != 0, b, 1)), np.nan)
            elif op in CMP_OPS+BOOL_OPS:
                if op == 'lt':
                    r = (a < b).astype(float)
                elif op == 'le':
                    r = (a <= b).astype(float)
                elif op == 'eq':
                    r = (a == b).astype(float)
                elif op == 'and':
                    r = ((a > 0) & (b > 0)).astype(float)
                else:
                    r = ((a > 0) | (b > 0)).astype(float)
                r[np.isnan(a) | np.isnan(b)] = np.nan
                return r
            else:
                raise ValueError(op)
        r[np.abs(r) > CAP] = np.nan
        return r

    def fold(self, op, over, body, filt=None):
        """Fold a value of context `over` into its outer context. A filter keeps the rows where it is 1."""
        g, out_n = self.group[over], self.rows[FOLD_OUT[over]]
        self.work += len(body)
        bad = np.isnan(body)
        if filt is not None:
            keepme = filt > 0
            bad = (bad & keepme) | np.isnan(filt)
        else:
            keepme = np.ones(len(body), dtype=bool)
        undefined = np.bincount(g, weights=bad.astype(float), minlength=out_n) > 0
        v = np.where(keepme & ~np.isnan(body), body, 0.0)
        with np.errstate(all='ignore'):
            if op == 'sum':
                r = np.bincount(g, weights=v, minlength=out_n)
            elif op == 'any':
                r = (np.bincount(g, weights=(v > 0).astype(float), minlength=out_n) > 0).astype(float)
            elif op == 'all':
                r = (np.bincount(g, weights=(keepme & ~(v > 0)).astype(float), minlength=out_n) == 0).astype(float)
            elif op == 'prod':
                r = np.ones(out_n)
                np.multiply.at(r, g[keepme], body[keepme])
            else:
                fill = np.inf if op == 'fmin' else -np.inf
                r = np.full(out_n, fill)
                (np.minimum if op == 'fmin' else np.maximum).at(r, g[keepme], body[keepme])
                r[np.isinf(r)] = np.nan            # an empty min or max is undefined
        r[undefined] = np.nan
        r[np.abs(r) > CAP] = np.nan
        return r

    def evaluate(self, prog, names=None):
        """(context, values) of a program part on every row."""
        op = prog[0]
        if op == 'const':
            return 'C', self.const(prog[1])
        if op == 'name':
            return self.evaluate(names[prog[1]], names)
        if op in LEAVES:
            return LEAVES[op], self.leaf[op]
        if op == 'not':
            ctx, v = self.evaluate(prog[1], names)
            return ctx, self.apply('not', v)
        if op in INT_FOLDS+BOOL_FOLDS:
            over = prog[1]
            cb, vb = self.evaluate(prog[2], names)
            vb = self.lift(vb, cb, over)
            vf = None
            if len(prog) == 4:
                cf, vf = self.evaluate(prog[3], names)
                vf = self.lift(vf, cf, over)
            return FOLD_OUT[over], self.fold(op, over, vb, vf)
        ca, va = self.evaluate(prog[1], names)
        cb, vb = self.evaluate(prog[2], names)
        ctx = join(ca, cb)
        return ctx, self.apply(op, self.lift(va, ca, ctx), self.lift(vb, cb, ctx))

    def answers(self, prog, names=None):
        """Yes or no on every question, as booleans."""
        ctx, v = self.evaluate(prog, names)
        if ctx != 'C':
            return np.zeros(self.Q, dtype=bool)
        return v > 0.5


# The two supplied pieces, written in this language. Used only to check the evaluators and to report whether a
# recovered program behaves like the piece it replaces; the searches never see them.
CONSTANT_TERM = ('all', 'A', ('eq', ('e',), ('const', 0)))
CORNER = ('prod', 'A', ('pow', ('sub', ('n',), ('const', 1)), ('e',)))
TERMWISE = ('le', ('const', 0), ('sum', 'T', ('mul', ('c',), CORNER),
                                 ('or', ('lt', ('c',), ('const', 0)), CONSTANT_TERM)))
DIVIDES = ('eq', ('mod', ('c',), ('k',)), ('const', 0))
GCD = ('any', 'K', ('and', ('all', 'KT', ('or', CONSTANT_TERM, DIVIDES)), ('not', ('all', 'KT', DIVIDES))))
