"""Check an integer cover without trusting the engine that built it.

A certificate only says how to split the stated interval. It carries no cells, values or answer. This module reads the
problem from its original text, rebuilds every cell from the splits and derives the value itself. Splits are exact by
construction, so the leaves always cover the interval once. A poor certificate can therefore only be rejected. It can
never change the value.

    {"kind": "integer_cover/v1", "tree": [["stride", 7], 0, 0, 0, ["cut", 40], 0, 0, 0, 0]}

The tree is flat and in preorder. 0 closes a cell. ["cut", k] separates the first k positions from the rest.
["stride", k] makes k residue classes. Within a cell i = start + step*t for 0 <= t < length, so terms in i are integer
polynomials in t. Every predicate must have one truth value over the whole cell.

Nothing here imports the engine. The arithmetic is deliberately a second implementation: sums use power sums, and
quotients are proposed at one point and then proved over the cell. Anything outside the language below is rejected.
"""
import ast
from math import comb

KIND = 'integer_cover/v1'
MAX_NODES = 20_000          # entries in the tree
MAX_STRIDE = 1024
MAX_BITS = 4096
MAX_DEGREE = 32
MAX_WORK = 5_000_000        # term nodes and coefficient products
ROOTS = {'count': 3, 'total': 4, 'minimum': 4, 'maximum': 4, 'exists': 3, 'forall': 3}
RESERVED = {'integers', 'abs', 'if_', 'And', 'Or', 'Not', 'named', *ROOTS}


class Rejected(ValueError):
    pass


def need(ok, why):
    if not ok:
        raise Rejected(why)


def clean(p):
    need(all(v.bit_length() <= MAX_BITS for v in p), 'number too large')
    k = len(p)
    while k > 1 and p[k-1] == 0:
        k -= 1
    need(k <= MAX_DEGREE+1, 'degree too large')
    return tuple(p[:k])


def value_at(p, t):
    out = 0
    for c in reversed(p):
        out = out*t + c
    return out


def plus(p, q, sign=1):
    n = max(len(p), len(q))
    return clean([(p[i] if i < len(p) else 0) + sign*(q[i] if i < len(q) else 0) for i in range(n)])


def enclose(p, n):
    """Lower and upper bounds of p on 0..n-1. Each power of t lies between 0 and (n-1)^j."""
    low = high = p[0]
    for j, c in enumerate(p[1:], 1):
        end = c*(n-1)**j
        if end < 0:
            low += end
        else:
            high += end
    return low, high


def summed(p, n):
    """Sum p over 0..n-1 from S_j = sum t^j, using n^(j+1) = sum_i C(j+1,i) S_i."""
    powers = []
    for j in range(len(p)):
        rest = n**(j+1) - sum(comb(j+1, i)*s for i, s in enumerate(powers))
        q, r = divmod(rest, j+1)
        need(r == 0, 'power sum')
        powers.append(q)
    return sum(c*s for c, s in zip(p, powers))


class Cell:
    """Evaluate one term on one cell. Numbers are polynomials in t, predicates are Booleans."""
    def __init__(self, params, name, x, n, budget):
        self.params, self.name, self.x, self.n, self.budget = params, name, x, n, budget

    def pay(self, n=1):
        self.budget[0] -= n
        need(self.budget[0] >= 0, 'certificate check too costly')

    def number(self, node):
        v = self.read(node)
        need(type(v) is tuple, 'expected a number')
        return v

    def truth(self, node):
        v = self.read(node)
        need(type(v) is bool, 'expected a predicate')
        return v

    def times(self, p, q):
        self.pay(len(p)*len(q))
        out = [0]*(len(p)+len(q)-1)
        for i, a in enumerate(p):
            for j, b in enumerate(q):
                out[i+j] += a*b
        return clean(out)

    def sign(self, p, op):
        """Truth of p < 0, p <= 0 or p == 0 when it is the same everywhere in the cell."""
        low, high = enclose(p, self.n)
        if op == '<':
            yes, no = high < 0, low >= 0
        elif op == '<=':
            yes, no = high <= 0, low > 0
        else:
            yes, no = low == high == 0, low > 0 or high < 0
        need(yes or no, 'predicate varies inside a cell')
        return yes

    def divide(self, p, d):
        """Return (quotient, remainder) for floor division by a divisor that is positive over the cell."""
        need(enclose(d, self.n)[0] > 0, 'divisor not proved positive')
        if len(d) == 1 and all(c % d[0] == 0 for c in p[1:]):
            q, r = divmod(p[0], d[0])
            return clean([q]+[c//d[0] for c in p[1:]]), (r,)
        guess = value_at(p, 0)//value_at(d, 0)
        r = plus(p, self.times((guess,), d), -1)
        need(enclose(r, self.n)[0] >= 0 and enclose(plus(d, r, -1), self.n)[0] > 0, 'quotient varies inside a cell')
        return (guess,), r

    def read(self, node):
        self.pay()
        if isinstance(node, ast.Constant):
            need(type(node.value) in (int, bool), 'unsupported constant')
            return node.value if type(node.value) is bool else clean([node.value])
        if isinstance(node, ast.Name):
            if node.id == self.name and self.x is not None:
                return self.x
            need(node.id in self.params, 'unknown name')
            return clean([self.params[node.id]])
        if isinstance(node, ast.UnaryOp):
            if isinstance(node.op, ast.Not):
                return not self.truth(node.operand)
            need(isinstance(node.op, ast.USub), 'unsupported operator')
            return tuple(-c for c in self.number(node.operand))
        if isinstance(node, ast.BoolOp):
            return self.connect(node.values, isinstance(node.op, ast.And))
        if isinstance(node, ast.Compare):
            need(len(node.ops) == 1, 'chained comparison')
            a, b = self.number(node.left), self.number(node.comparators[0])
            op = type(node.ops[0])
            need(op in (ast.Lt, ast.LtE, ast.Gt, ast.GtE, ast.Eq, ast.NotEq), 'unsupported comparison')
            if op in (ast.Gt, ast.GtE):
                a, b = b, a
            out = self.sign(plus(a, b, -1), '<' if op in (ast.Lt, ast.Gt) else
                            '<=' if op in (ast.LtE, ast.GtE) else '==')
            return not out if op is ast.NotEq else out
        if isinstance(node, ast.BinOp):
            a, b = self.number(node.left), self.number(node.right)
            op = type(node.op)
            if op in (ast.Add, ast.Sub):
                return plus(a, b, 1 if op is ast.Add else -1)
            if op is ast.Mult:
                return self.times(a, b)
            if op in (ast.FloorDiv, ast.Mod):
                return self.divide(a, b)[op is ast.Mod]
            need(op is ast.Pow and len(b) == 1 and 0 <= b[0] <= MAX_DEGREE, 'unsupported operator')
            out = (1,)
            for _ in range(b[0]):
                out = self.times(out, a)
            return out
        need(isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and not node.keywords, 'unsupported term')
        name, args = node.func.id, node.args
        if name == 'abs' and len(args) == 1:
            p = self.number(args[0])
            low, high = enclose(p, self.n)
            need(low >= 0 or high <= 0, 'sign varies inside a cell')
            return p if low >= 0 else tuple(-c for c in p)
        if name == 'if_' and len(args) == 3:
            return self.read(args[1] if self.truth(args[0]) else args[2])
        if name in ('And', 'Or') and args:
            return self.connect(args, name == 'And')
        if name == 'Not' and len(args) == 1:
            return not self.truth(args[0])
        raise Rejected('unsupported term '+name)

    def connect(self, parts, conjunction):
        # The stated language evaluates left to right and stops early.
        for part in parts:
            if self.truth(part) != conjunction:
                return not conjunction
        return conjunction


def prove(mission, certificate):
    """Return the value of the stated problem, or raise Rejected. The caller compares any submitted answer."""
    if type(certificate) is dict and certificate.get('kind') == 'box_cover/v1':
        from . import box
        return box.prove(mission, certificate)
    if type(certificate) is dict and certificate.get('kind') == 'steps/v1':
        from . import steps
        return steps.prove(mission, certificate)          # raises steps.Failed, a Rejected with a report
    need(type(certificate) is dict and set(certificate) == {'kind', 'tree'} and certificate['kind'] == KIND,
         'unknown certificate')
    tree = certificate['tree']
    need(type(tree) is list and len(tree) <= MAX_NODES, 'certificate size')
    params = mission['parameters']
    need(all(type(v) is int for v in params.values()), 'integer parameters needed')
    root = ast.parse(mission['term'], mode='eval').body
    need(isinstance(root, ast.Call) and isinstance(root.func, ast.Name) and root.func.id in ROOTS and not root.keywords,
         'unsupported root')
    op, args = root.func.id, list(root.args)
    if len(args) == ROOTS[op]-1 and op not in ('exists', 'forall'):
        args.append(ast.Constant(True))
    need(len(args) == ROOTS[op] and isinstance(args[0], ast.Name), 'malformed fold')
    name, domain, *body, guard = args
    need(not (RESERVED & {name.id, *params}) and name.id not in params, 'ambiguous name')
    need(isinstance(domain, ast.Call) and isinstance(domain.func, ast.Name) and domain.func.id == 'integers'
         and len(domain.args) == 2 and not domain.keywords, 'integer interval needed')
    budget = [MAX_WORK]
    ends = Cell(params, name.id, None, 1, budget)
    low, high = (ends.number(end)[0] for end in domain.args)

    todo = [(low, 1, high-low+1)] if high >= low else []
    position = 0
    total = included = visited = 0
    best = None
    while todo:
        need(position < len(tree), 'certificate ends early')
        entry = tree[position]
        position += 1
        start, step, n = todo.pop()
        if entry != 0 or type(entry) is not int:
            need(type(entry) is list and len(entry) == 2 and type(entry[1]) is int, 'malformed split')
            kind, k = entry
            if kind == 'cut':
                need(1 <= k < n, 'invalid cut')
                parts = [(start, step, k), (start+k*step, step, n-k)]
            else:
                need(kind == 'stride' and 2 <= k <= min(n, MAX_STRIDE), 'invalid stride')
                parts = [(start+j*step, step*k, (n-j+k-1)//k) for j in range(k)]
            need(len(todo)+len(parts) <= MAX_NODES, 'certificate size')
            todo.extend(reversed(parts))
            continue
        cell = Cell(params, name.id, clean([start, step] if n > 1 else [start]), n, budget)
        visited += n
        if not cell.truth(guard):
            continue
        included += n
        if body:
            p = cell.number(body[0])
            if op == 'total':
                total += summed(p, n)
            else:
                need(min(p[1:], default=0) >= 0 or max(p[1:], default=0) <= 0, 'extremum not at an endpoint')
                pick = min if op == 'minimum' else max
                v = pick(p[0], value_at(p, n-1))
                best = v if best is None else pick(best, v)
    need(position == len(tree), 'unused certificate entries')
    need(visited == max(0, high-low+1), 'incomplete cover')
    if op == 'total':
        return total
    if op in ('minimum', 'maximum'):
        need(best is not None, 'empty extremum')
        return best
    if op == 'count':
        return included
    return included == visited if op == 'forall' else included > 0
