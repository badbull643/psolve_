"""Check a claim over a box of integer variables, including unbounded ones, without trusting the engine.

The problem must be a chain of the same quantifier, such as forall(a, D, forall(b, E, P)). Each variable is written with
a coordinate t >= 0. A certificate says how to split the coordinates and nothing else:

    {"kind": "box_cover/v1", "tree": [["stride", 0, 6], 0, 0, 0, 0, 0, 0]}

The tree is flat and in preorder. 0 asks the boundary to settle a cell. 1 leaves it open. ["cut", axis, k] separates the
first k positions of an axis. ["stride", axis, k] makes k residue classes. ["order", i, j] separates the points with
u_i >= u_j from the rest, by writing u_i = u_j + h and then u_j = u_i + 1 + h with a new coordinate h >= 0. The two cells
together contain every point. If a finite end is lost in that step the cell is larger than the true one, so it can support
the general statement but not supply a counterexample or witness. An axis can be infinite, so finitely many cells
can cover all integers. An open cell never supports a universal statement. It is only allowed on the way to a cell which
decides the claim by itself, a counterexample to forall or a witness for exists.

A comparison is settled over a whole cell by one of these arguments. All use integer coefficients.
  * Every power of t is nonnegative, so terms can be bounded one by one.
  * A quadratic polynomial is a sum of squares over the rationals, checked by exact elimination.
  * The common divisor of the varying coefficients does not divide the constant, so the polynomial is never zero.
  * Weighted AM-GM: for t >= 0 and weights w_i >= 0 summing to one, sum w_i t^(e_i) >= t^m when m = sum w_i e_i. Each
    negative term c t^m is paid for by giving c w_i of the coefficient of t^(e_i) from two or three positive terms;
    what is left must pass the first argument.
Integer values let p > 0 be replaced by p - 1 >= 0. A range like integers(1, a) is held as an infinite coordinate with
the hypothesis a - 1 - t >= 0. It may be subtracted from an inequality. When it reads s - r >= 0 for a coordinate s that
r does not contain, h = s - r may also replace s as a nonnegative coordinate, which only enlarges the cell.
"""
import ast
from fractions import Fraction
from itertools import combinations, product
from math import gcd

from .certificate import MAX_BITS, MAX_NODES, MAX_STRIDE, Rejected, RESERVED, need

KIND = 'box_cover/v1'
MAX_AXES = 4
MAX_DEGREE = 24
MAX_TERMS = 400
MAX_WORK = 5_000_000
MAX_AMGM_TERMS = 12              # positive terms the AM-GM argument will combine
MAX_AMGM_WORK = 4000             # combinations it may try in one call before giving up


class Varies(Rejected):
    """The expression is defined here but this checker cannot give it one truth value."""


def tidy(p):
    p = {e: c for e, c in p.items() if c}
    need(len(p) <= MAX_TERMS, 'too many terms')
    need(all(c.bit_length() <= MAX_BITS for c in p.values()), 'number too large')
    need(all(sum(e) <= MAX_DEGREE for e in p), 'degree too large')
    return p


def add(p, q, k=1):
    out = dict(p)
    for e, c in q.items():
        out[e] = out.get(e, 0) + k*c
    return tidy(out)


def barycentric(m, points):
    """Weights w_i >= 0 with sum 1 and sum w_i points[i] == m, as Fractions, or None. Two or three points."""
    k = len(points)
    rows = [[Fraction(pt[d]) for pt in points]+[Fraction(m[d])] for d in range(len(m))]+[[Fraction(1)]*k+[Fraction(1)]]
    pivots, r = [], 0
    for col in range(k):
        pick = next((i for i in range(r, len(rows)) if rows[i][col]), None)
        if pick is None:
            continue
        rows[r], rows[pick] = rows[pick], rows[r]
        rows[r] = [x/rows[r][col] for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][col]:
                f = rows[i][col]
                rows[i] = [a-f*b for a, b in zip(rows[i], rows[r])]
        pivots.append(col)
        r += 1
    if any(not any(row[:k]) and row[k] for row in rows) or len(pivots) < k:
        return None                     # inconsistent, or the points do not fix the weights
    w = [Fraction(0)]*k
    for i, col in enumerate(pivots):
        w[col] = rows[i][k]
    return w if all(x >= 0 for x in w) else None


def semidefinite(p, axes):
    """Is a polynomial of degree at most two nonnegative for all real t? Gaussian elimination on its Gram matrix."""
    n = axes+1
    g = [[Fraction(0)]*n for _ in range(n)]
    for e, c in p.items():
        places = [i+1 for i, k in enumerate(e) for _ in range(k)]
        if len(places) > 2:
            return False
        i, j = ([0, 0]+places)[-2:]
        g[i][j] += Fraction(c, 2)
        g[j][i] += Fraction(c, 2)
    for i in range(n):
        d = g[i][i]
        if d < 0 or (d == 0 and any(g[i][j] for j in range(i+1, n))):
            return False
        if d:
            for j in range(i+1, n):
                f = g[j][i]/d
                for k in range(i, n):
                    g[j][k] -= f*g[i][k]
    return True


class Box:
    """One cell. sizes[i] is the number of positions on axis i, or None when there is no end."""
    def __init__(self, sizes, budget):
        self.sizes, self.axes, self.budget = sizes, len(sizes), budget
        self.zero = (0,)*self.axes
        self.env = {}
        self.given = []

    def pay(self, n=1):
        self.budget[0] -= n
        need(self.budget[0] >= 0, 'certificate check too costly')

    def const(self, v):
        return tidy({self.zero: v})

    def coordinate(self, place):
        """An original coordinate as a linear form. An axis with a single position is zero."""
        return tidy({e: c for e, c in place.items() if not any(k and n == 1 for k, n in zip(e, self.sizes))})

    def fixed(self, p):
        """The integer value of a constant polynomial, otherwise None."""
        return p.get(self.zero, 0) if set(p) <= {self.zero} else None

    def times(self, p, q):
        self.pay(1+len(p)*len(q))
        out = {}
        for e, a in p.items():
            for f, b in q.items():
                k = tuple(map(int.__add__, e, f))
                out[k] = out.get(k, 0) + a*b
        return tidy(out)

    def exchange(self, h, polynomials):
        """Write each polynomial with h in place of a coordinate s, where h = s - r. Return None if h has another form."""
        for axis in range(self.axes):
            unit = tuple(int(i == axis) for i in range(self.axes))
            if h.get(unit) != 1 or any(e[axis] for e in h if e != unit):
                continue
            s = add({unit: 2}, h, -1)               # s = h + r, with h stored on the same axis
            out = []
            for p in polynomials:
                q = {}
                for e, c in p.items():
                    term = {e[:axis]+(0,)+e[axis+1:]: c}
                    for _ in range(e[axis]):
                        term = self.times(term, s)
                    q = add(q, term)
                out.append(q)
            return axis, out
        return None

    def floor_is_nonnegative(self, p):
        low = p.get(self.zero, 0)
        for e, c in p.items():
            if e == self.zero or c > 0:
                continue
            for k, n in zip(e, self.sizes):
                if k:
                    if n is None:
                        return False
                    c *= (n-1)**k
            low += c
        return low >= 0

    def amgm(self, p, record=None):
        """Pay for each negative term by weighted AM-GM over two or three positive terms, then bound the rest termwise.
        record, if given, receives the allocations made: (m, [(e, w), ...])."""
        positive = {e: Fraction(c) for e, c in p.items() if c > 0 and e != self.zero}
        if not positive or len(positive) > MAX_AMGM_TERMS:
            return False
        rest = {e: Fraction(c) for e, c in p.items() if c < 0 or e == self.zero}
        tries = 0
        for m in sorted((e for e in rest if e != self.zero and rest[e] < 0), key=lambda e: rest[e]):
            need_ = -rest[m]
            names = sorted(positive)
            for size in (2, 3):
                done = False
                for combo in combinations(names, size):
                    # m must lie inside the box spanned by the exponents, a cheap test before solving
                    if any(not min(e[d] for e in combo) <= m[d] <= max(e[d] for e in combo) for d in range(self.axes)):
                        continue
                    tries += 1
                    if tries > MAX_AMGM_WORK:
                        return False
                    self.pay(1+size*self.axes)
                    w = barycentric(m, combo)
                    if w is None or any(positive[e] < need_*x for e, x in zip(combo, w)):
                        continue
                    for e, x in zip(combo, w):
                        positive[e] -= need_*x
                    if record is not None:
                        record.append((m, list(zip(combo, w))))
                    del rest[m]
                    done = True
                    break
                if done:
                    break
        return self.floor_is_nonnegative({**{e: c for e, c in positive.items() if c}, **rest})

    def nonnegative(self, p, given=True):
        for h in [None, *(self.given if given else ())]:
            q = p if h is None else add(p, h, -1)
            self.pay(1+len(q)+self.axes**3)
            if self.floor_is_nonnegative(q) or semidefinite(q, self.axes) or self.amgm(q):
                return True
            # Terms which are nonnegative on the cell can be dropped before looking for squares.
            core = {e: c for e, c in q.items() if c < 0 or all(k % 2 == 0 for k in e)}
            if len(core) < len(q) and semidefinite(core, self.axes):
                return True
        if given:
            for i, h in enumerate(self.given):
                rest = self.given[:i]+self.given[i+1:]
                moved = self.exchange(h, [p, *rest])
                if moved:
                    axis, (q, *rest) = moved
                    wider = Box(self.sizes[:axis]+[None]+self.sizes[axis+1:], self.budget)
                    wider.given = rest
                    if wider.nonnegative(q):
                        return True
        return False

    def sign(self, p, op):
        minus = {e: -c for e, c in p.items()}
        one = self.const(1)
        if op == '<':
            yes, no = (add(minus, one, -1),), (p,)
        elif op == '<=':
            yes, no = (minus,), (add(p, one, -1),)
        else:
            if not p:
                return True
            step = gcd(*(c for e, c in p.items() if e != self.zero)) if set(p) != {self.zero} else 0
            if step == 0 or p.get(self.zero, 0) % step:
                return False
            yes, no = (), (add(p, one, -1), add(minus, one, -1))
        if any(map(self.nonnegative, yes)):
            return True
        if any(map(self.nonnegative, no)):
            return False
        raise Varies('comparison varies inside a cell')

    def divide(self, p, d):
        need(self.nonnegative(add(d, self.const(1), -1)), 'divisor not proved positive')
        k = self.fixed(d)
        if k is not None and all(c % k == 0 for e, c in p.items() if e != self.zero):
            q, r = divmod(p.get(self.zero, 0), k)
            return tidy({**{e: c//k for e, c in p.items()}, self.zero: q}), self.const(r)
        guess = p.get(self.zero, 0)//d[self.zero] if d.get(self.zero, 0) > 0 else 0
        r = add(p, d, -guess)
        if self.nonnegative(r) and self.nonnegative(add(add(d, r, -1), self.const(1), -1)):
            return self.const(guess), r
        raise Varies('quotient varies inside a cell')

    def number(self, node):
        v = self.read(node)
        need(type(v) is dict, 'expected a number')
        return v

    def truth(self, node):
        v = self.read(node)
        need(type(v) is bool, 'expected a predicate')
        return v

    def defined(self, node):
        """Check types and divisors on every path, so an undecided part can still be known to have a value."""
        self.pay()
        if isinstance(node, ast.BoolOp):
            kinds = [self.defined(v) for v in node.values]
            need(set(kinds) == {bool}, 'expected a predicate')
            return bool
        if isinstance(node, ast.UnaryOp):
            want = bool if isinstance(node.op, ast.Not) else int
            need(isinstance(node.op, (ast.Not, ast.USub)) and self.defined(node.operand) is want, 'unsupported operator')
            return want
        if isinstance(node, ast.Compare):
            need(len(node.ops) == 1 and isinstance(node.ops[0], (ast.Lt, ast.LtE, ast.Gt, ast.GtE, ast.Eq, ast.NotEq)),
                 'unsupported comparison')
            need(self.defined(node.left) is self.defined(node.comparators[0]) is int, 'expected a number')
            return bool
        if isinstance(node, ast.BinOp):
            need(self.defined(node.left) is self.defined(node.right) is int, 'expected a number')
            if isinstance(node.op, (ast.FloorDiv, ast.Mod)):
                need(self.nonnegative(add(self.number(node.right), self.const(1), -1)), 'divisor not proved positive')
            elif isinstance(node.op, ast.Pow):
                self.exponent(node.right)
            else:
                need(isinstance(node.op, (ast.Add, ast.Sub, ast.Mult)), 'unsupported operator')
            return int
        if isinstance(node, ast.Call):
            name = self.call(node)
            kinds = [self.defined(a) for a in node.args]
            if name == 'abs' and kinds == [int]:
                return int
            if name == 'if_' and len(kinds) == 3 and kinds[0] is bool and kinds[1] is kinds[2]:
                return kinds[1]
            need(name in ('And', 'Or') and kinds or name == 'Not' and len(kinds) == 1, 'unsupported term')
            need(set(kinds) == {bool}, 'expected a predicate')
            return bool
        return bool if type(self.read(node)) is bool else int

    def call(self, node):
        need(isinstance(node.func, ast.Name) and not node.keywords, 'unsupported term')
        return node.func.id

    def exponent(self, node):
        k = self.fixed(self.number(node))
        need(k is not None and 0 <= k <= MAX_DEGREE, 'unsupported exponent')
        return k

    def connect(self, parts, conjunction):
        """One decisive part settles the whole, provided the parts before it have a value."""
        open_part = None
        for part in parts:
            try:
                v = self.truth(part)
            except Varies as e:
                need(self.defined(part) is bool, 'expected a predicate')
                open_part = e
                continue
            if v != conjunction:
                return not conjunction
        if open_part is not None:
            raise open_part
        return conjunction

    def read(self, node):
        self.pay()
        if isinstance(node, ast.Constant):
            need(type(node.value) in (int, bool), 'unsupported constant')
            return node.value if type(node.value) is bool else self.const(node.value)
        if isinstance(node, ast.Name):
            need(node.id in self.env, 'unknown name')
            return self.env[node.id]
        if isinstance(node, ast.UnaryOp):
            if isinstance(node.op, ast.Not):
                return not self.truth(node.operand)
            need(isinstance(node.op, ast.USub), 'unsupported operator')
            return {e: -c for e, c in self.number(node.operand).items()}
        if isinstance(node, ast.BoolOp):
            return self.connect(node.values, isinstance(node.op, ast.And))
        if isinstance(node, ast.Compare):
            need(len(node.ops) == 1, 'chained comparison')
            a, b, op = self.number(node.left), self.number(node.comparators[0]), type(node.ops[0])
            if op in (ast.Gt, ast.GtE):
                a, b = b, a
            if op in (ast.Lt, ast.Gt):
                return self.sign(add(a, b, -1), '<')
            if op in (ast.LtE, ast.GtE):
                return self.sign(add(a, b, -1), '<=')
            need(op in (ast.Eq, ast.NotEq), 'unsupported comparison')
            return self.sign(add(a, b, -1), '==') == (op is ast.Eq)
        if isinstance(node, ast.BinOp):
            a, op = self.number(node.left), node.op
            if isinstance(op, ast.Pow):
                out = self.const(1)
                for _ in range(self.exponent(node.right)):
                    out = self.times(out, a)
                return out
            b = self.number(node.right)
            if isinstance(op, (ast.Add, ast.Sub)):
                return add(a, b, 1 if isinstance(op, ast.Add) else -1)
            if isinstance(op, ast.Mult):
                return self.times(a, b)
            need(isinstance(op, (ast.FloorDiv, ast.Mod)), 'unsupported operator')
            return self.divide(a, b)[isinstance(op, ast.Mod)]
        need(isinstance(node, ast.Call), 'unsupported term')
        name, args = self.call(node), node.args
        if name == 'abs' and len(args) == 1:
            p = self.number(args[0])
            minus = {e: -c for e, c in p.items()}
            if self.nonnegative(p):
                return p
            if self.nonnegative(minus):
                return minus
            raise Varies('sign varies inside a cell')
        if name == 'if_' and len(args) == 3:
            return self.read(args[1] if self.truth(args[0]) else args[2])
        if name in ('And', 'Or') and args:
            return self.connect(args, name == 'And')
        if name == 'Not' and len(args) == 1:
            return not self.truth(args[0])
        raise Rejected('unsupported term '+name)

    def settle(self, op, levels, predicate, places, params, exact=True):
        """Return True or False for the statement restricted to this cell."""
        self.env = {k: self.const(v) for k, v in params.items()}
        neutral = op == 'forall'
        for axis, (name, low, high, form) in enumerate(levels):
            t = self.coordinate(places[axis])
            if form in ('up', 'span'):
                start = self.number(low)
                x = add(start, t)
            elif form == 'down':
                x = add(self.number(high), t, -1)
            else:                               # both ends open: 'plus' is 0,1,2,... and 'minus' is -1,-2,...
                x = t if form == 'plus' else add(self.const(-1), t, -1)
            if form == 'span':
                room = add(add(self.number(high), start, -1), t, -1)
                if self.nonnegative(add({e: -c for e, c in room.items()}, self.const(1), -1)):
                    return neutral              # the range is empty throughout the cell
                if not self.nonnegative(room, given=False):
                    self.given.append(room)
            self.env[name] = x
        value = self.truth(predicate)
        if value != neutral and (self.given or not exact):
            # A decisive value needs an actual point, not one that depends on a hypothesis.
            raise Varies('cell may be empty')
        return value


def chain(mission):
    root = ast.parse(mission['term'], mode='eval').body
    params = mission['parameters']
    need(all(type(v) is int for v in params.values()), 'integer parameters needed')
    levels, op = [], None
    while isinstance(root, ast.Call) and isinstance(root.func, ast.Name) and root.func.id in ('exists', 'forall') \
            and op in (None, root.func.id):
        op = root.func.id
        need(len(root.args) == 3 and not root.keywords and isinstance(root.args[0], ast.Name), 'malformed quantifier')
        name, domain, root = root.args
        need(isinstance(domain, ast.Call) and isinstance(domain.func, ast.Name) and domain.func.id == 'integers'
             and len(domain.args) == 2 and not domain.keywords, 'integer range needed')
        levels.append((name.id, *domain.args))
    names = [x[0] for x in levels]
    need(op is not None and len(levels) <= MAX_AXES, 'unsupported quantifiers')
    need(len({*names, *params}) == len(names)+len(params) and not RESERVED & {*names, *params}, 'ambiguous name')
    return op, levels, root, params


def layouts(levels, params, budget):
    """Choose coordinates from the statement alone. A two-sided variable gives two starting boxes."""
    forms, sizes = [], []
    outer = Box((), budget)
    outer.env = {k: outer.const(v) for k, v in params.items()}

    def end(node):
        # An end without earlier variables has one value. Others are read again inside each cell.
        if any(isinstance(n, ast.Name) and n.id in {x[0] for x in levels} for n in ast.walk(node)):
            return None
        return outer.fixed(outer.number(node))
    for name, low, high in levels:
        no_low, no_high = (isinstance(x, ast.Constant) and x.value is None for x in (low, high))
        if no_low and no_high:
            forms.append(('plus', 'minus'))
            sizes.append(None)
        elif no_low or no_high:
            forms.append(('down',) if no_low else ('up',))
            sizes.append(None)
        else:
            a, b = end(low), end(high)
            if a is not None and b is not None:
                forms.append(('up',))
                sizes.append(b-a+1)
                if b < a:
                    return None                 # no values at all, so later ranges are never read
            else:
                forms.append(('span',))
                sizes.append(None)
    places = [{unit(i, len(sizes)): 1} for i in range(len(sizes))]
    return [([(*x, f) for x, f in zip(levels, choice)], sizes, places, True) for choice in product(*forms)]


def unit(i, axes):
    return tuple(int(j == i) for j in range(axes))


def replace(places, i, form):
    """Substitute a linear form for coordinate i in every linear form."""
    u = unit(i, len(places))
    out = []
    for p in places:
        rest = {e: c for e, c in p.items() if e != u}
        out.append(add(rest, form, p[u]) if u in p else rest)
    return out


def split(cell, entry):
    plan, sizes, places, exact = cell
    need(type(entry) is list and len(entry) == 3 and all(type(x) is int for x in entry[1:]), 'malformed split')
    kind, i, k = entry
    axes = len(sizes)
    need(0 <= i < axes, 'unknown axis')
    n, u, zero = sizes[i], unit(i, axes), (0,)*axes

    def part(form, size):
        return plan, sizes[:i]+[size]+sizes[i+1:], replace(places, i, form), exact
    if kind == 'cut':
        need(k >= 1 and (n is None or k < n), 'invalid cut')
        return [part({u: 1}, k), part({u: 1, zero: k}, None if n is None else n-k)]
    if kind == 'stride':
        need(2 <= k <= MAX_STRIDE and (n is None or k <= n), 'invalid stride')
        return [part({u: k, zero: j}, None if n is None else (n-j+k-1)//k) for j in range(k)]
    need(kind == 'order' and 0 <= k < axes and k != i, 'invalid order')
    j, v = k, unit(k, axes)
    need(sizes[i] != 1 and sizes[j] != 1, 'invalid order')
    shared = min((s for s in (sizes[i], sizes[j]) if s is not None), default=None)
    first, second = list(sizes), list(sizes)
    first[j] = second[i] = shared               # the smaller of the two is below both ends
    return [(plan, first, replace(places, i, {u: 1, v: 1}), exact and sizes[i] is None),
            (plan, second, replace(places, j, {v: 1, u: 1, zero: 1}), exact and sizes[j] is None)]


def prove(mission, certificate):
    """Return True or False for the stated claim, or raise Rejected."""
    need(type(certificate) is dict and set(certificate) == {'kind', 'tree'} and certificate['kind'] == KIND,
         'unknown certificate')
    tree = certificate['tree']
    need(type(tree) is list and len(tree) <= MAX_NODES, 'certificate size')
    op, levels, predicate, params = chain(mission)
    neutral = op == 'forall'
    budget = [MAX_WORK]
    starts = layouts(levels, params, budget)
    if starts is None:
        need(not tree, 'unused certificate entries')
        return neutral
    todo = starts[::-1]
    position = open_cells = 0
    while todo:
        need(position < len(tree), 'certificate ends early')
        entry = tree[position]
        position += 1
        cell = todo.pop()
        if type(entry) is int and entry in (0, 1):
            if entry == 1:
                open_cells += 1
                continue
            plan, sizes, places, exact = cell
            if Box(sizes, budget).settle(op, plan, predicate, places, params, exact) != neutral:
                return not neutral              # one counterexample or witness is enough
            continue
        parts = split(cell, entry)
        need(len(todo)+len(parts) <= MAX_NODES, 'certificate size')
        todo.extend(reversed(parts))
    need(position == len(tree), 'unused certificate entries')
    need(not open_cells, 'cells left open')
    return neutral


def settles(p, sizes):
    """Answer one question for a learner: is p >= 0 at every point of a cell with these sizes, by the arguments above?

    p maps exponent tuples to integers; sizes[i] is the number of positions on axis i, or None for no end. The answer
    uses no hypotheses and says nothing about any claim. A polynomial outside the checker's limits gets False.
    """
    try:
        need(type(sizes) in (list, tuple) and 1 <= len(sizes) <= MAX_AXES, 'axes')
        need(all(n is None or (type(n) is int and n >= 1) for n in sizes), 'sizes')
        need(type(p) is dict and all(type(e) is tuple and len(e) == len(sizes) and all(type(k) is int and k >= 0
                                                                                      for k in e)
                                     and type(c) is int for e, c in p.items()), 'polynomial')
        return Box(list(sizes), [MAX_WORK]).nonnegative(tidy(p), given=False)
    except Rejected:
        return False


def never_zero(p, sizes):
    """Answer one question for a learner: is p = 0 false at every point of a cell with these sizes, by the
    arguments above? Same input rules as settles; a polynomial outside the checker's limits gets False."""
    try:
        need(type(sizes) in (list, tuple) and 1 <= len(sizes) <= MAX_AXES, 'axes')
        need(all(n is None or (type(n) is int and n >= 1) for n in sizes), 'sizes')
        need(type(p) is dict and all(type(e) is tuple and len(e) == len(sizes) and all(type(k) is int and k >= 0
                                                                                      for k in e)
                                     and type(c) is int for e, c in p.items()), 'polynomial')
        return Box(list(sizes), [MAX_WORK]).sign(tidy(p), '==') is False
    except (Rejected, Varies):
        return False


def explain(p, sizes):
    """settles, with the reason: None, 'termwise', 'squares' or ('amgm', allocations). An allocation is
    [m, [[e, [numerator, denominator]], ...]]: the negative term t^m paid for by the weighted terms t^e."""
    if not settles(p, sizes):
        return None
    b = Box(list(sizes), [MAX_WORK])
    q = tidy(p)
    if b.floor_is_nonnegative(q):
        return 'termwise'
    core = {e: c for e, c in q.items() if c < 0 or all(k % 2 == 0 for k in e)}
    if semidefinite(q, b.axes) or semidefinite(core, b.axes):
        return 'squares'
    record = []
    b.amgm(q, record)
    return ('amgm', [[list(m), [[list(e), [w.numerator, w.denominator]] for e, w in parts]] for m, parts in record])

