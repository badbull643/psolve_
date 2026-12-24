"""Questions as hypergraphs of B objects, and the subquestions the engine poses itself from them.

A mission's term is read as a graph: one node per distinct subterm (identical subterms are one node, as interned B
objects are), one hyperedge per operation joining its operands to its result, and binders (count, forall, ...) as
edges that bind a variable over a domain. `graph` returns it; `to_b` makes it an interned B object, whose sharing is
the graph's.

`subquestions` poses, for each node whose free variables are numbers, the question "what is this node's value, as a
function of its free variables?". Its examples are judged by the problem's own evaluator (the boundary's, through
`label`), at small values of the variables; every call is counted as a question. Identical subquestions up to the
names of their variables are posed once. These are what the engine learns from first: the operations its questions
are made of (`a % k`, `b ** n`, `x * x + a * x + b`), then larger parts, up to the question itself at small sizes.
"""
import ast
import random

BINDERS = {'count', 'total', 'minimum', 'maximum', 'forall', 'exists'}
DOMAINS = {'integers', 'subsets', 'sequences', 'permutations'}


def parse(term):
    return ast.parse(term, mode='eval').body


def free_vars(node, bound=frozenset()):
    """Names a subterm uses that it does not bind, in order of first use."""
    out = []

    def go(n, b):
        if isinstance(n, ast.Name):
            if n.id not in b and n.id not in out:
                out.append(n.id)
            return
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in BINDERS and n.args and \
                isinstance(n.args[0], ast.Name):
            v = n.args[0].id
            if len(n.args) > 1:
                go(n.args[1], b)                 # the domain is outside the binder
            for a in n.args[2:]:
                go(a, b | {v})
            return
        kids = n.args if isinstance(n, ast.Call) else [c for c in ast.iter_child_nodes(n) if isinstance(c, ast.expr)]
        for c in kids:                           # a call's function name is not a variable
            go(c, b)
    go(node, set(bound))
    return out


def domains(node):
    """For each variable a binder in this term binds: the domain's source, unparsed."""
    out = {}
    for n in ast.walk(node):
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in BINDERS and n.args and \
                isinstance(n.args[0], ast.Name) and len(n.args) > 1:
            out[n.args[0].id] = n.args[1]
    return out


def canonical(node):
    """The subterm with its free variables renamed v0, v1, ... in order of first use (bound names kept)."""
    fv = free_vars(node)
    ren = {v: f'v{i}' for i, v in enumerate(fv)}

    class R(ast.NodeTransformer):
        def visit_Name(self, n):
            return ast.copy_location(ast.Name(id=ren.get(n.id, n.id), ctx=n.ctx), n)
    return ast.unparse(R().visit(ast.parse(ast.unparse(node), mode='eval')).body), fv


def graph(term):
    """(nodes, edges, root): nodes are distinct subterm texts; an edge is (operation, operand node ids, result id)."""
    ids, nodes, edges = {}, [], []

    def visit(n):
        text = ast.unparse(n)
        if text in ids:
            return ids[text]
        kids = [visit(c) for c in ast.iter_child_nodes(n) if isinstance(c, ast.expr)]
        i = len(nodes)
        ids[text] = i
        nodes.append(text)
        op = (n.func.id if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) else
              type(getattr(n, 'op', None) or (n.ops[0] if isinstance(n, ast.Compare) else n)).__name__)
        if kids or not isinstance(n, (ast.Name, ast.Constant)):
            edges.append((op, kids, i))
        return i
    root = visit(parse(term))
    return nodes, edges, root


def to_b(arena, term):
    """The question as an interned B object: an operation is apply(symbol, operands); sharing is the graph's."""
    def go(n):
        if isinstance(n, ast.Name):
            return arena.call('var', arena.atom(n.id))
        if isinstance(n, ast.Constant):
            return arena.call('const', arena.atom(n.value))
        op = (n.func.id if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) else
              type(getattr(n, 'op', None) or (n.ops[0] if isinstance(n, ast.Compare) else n)).__name__)
        kids = [c for c in ast.iter_child_nodes(n) if isinstance(c, ast.expr) and not
                (isinstance(n, ast.Call) and c is n.func)]
        return arena.call(op, *(go(c) for c in kids))
    return go(parse(term))


def size(node):
    return sum(1 for _ in ast.walk(node))


def integer_vars(term, params):
    """Variables that range over integers, each with whether it is never negative: the mission's integer
    parameters (as stated), and those bound over integers(lo, hi) (never negative when lo is a number >= 0)."""
    out = {k: v >= 0 for k, v in params.items() if type(v) is int}
    for v, dom in domains(parse(term)).items():
        if isinstance(dom, ast.Call) and isinstance(dom.func, ast.Name) and dom.func.id == 'integers':
            lo = dom.args[0] if dom.args else None
            out[v] = isinstance(lo, ast.Constant) and type(lo.value) is int and lo.value >= 0
    return out


def subquestions(missions, max_size=40, min_size=3):
    """Distinct numeric subquestions of these missions: [dict(text, vars, size, sources)], smallest first."""
    seen = {}
    for m in missions:
        term, params = m['term'], m.get('parameters', {})
        ints = integer_vars(term, params)
        for n in ast.walk(parse(term)):
            if not isinstance(n, (ast.BinOp, ast.Compare, ast.BoolOp, ast.UnaryOp, ast.Call)):
                continue
            if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in DOMAINS:
                continue
            s = size(n)
            if not min_size <= s <= max_size:
                continue
            fv = free_vars(n)
            if not fv or not all(v in ints for v in fv) or len(fv) > 4:
                continue
            text, order = canonical(n)
            q = seen.setdefault(text, dict(text=text, vars=len(order), size=s, sources=[],
                                           nonneg=[True]*len(order)))
            q['sources'].append(m.get('id', term[:40]))
            q['nonneg'] = [a and ints[v] for a, v in zip(q['nonneg'], order)]
    return sorted(seen.values(), key=lambda q: (q['size'], q['text']))


def label(text, values, evaluate, work_cap=200_000):
    """The judge's value of a subquestion at these values of v0, v1, ...: None when it has none."""
    params = {f'v{i}': v for i, v in enumerate(values)}
    m = dict(schema='psolver-v185', kind='evaluate', parameters=params, term=text)
    r = evaluate(m, params, work_cap)
    return r.get('value') if r.get('status') == 'done' else None


def examples(q, rng, evaluate, count, lo=-6, hi=40, small=None):
    """count judged examples ((inputs), value) at random values (from 0..small when small is given, for the
    search's own examples); values the judge rejects are skipped."""
    out, tries = [], 0
    while len(out) < count and tries < count*12:
        tries += 1
        nonneg = q.get('nonneg', [False]*q['vars'])
        vals = tuple(rng.randint(0, small) if small is not None else
                     rng.randint(0 if nn else lo, hi) if rng.random() < 0.6 else rng.randint(0, 12)
                     for nn in nonneg)
        v = label(q['text'], vals, evaluate)
        if v is None or (type(v) not in (int, bool)) or (type(v) is int and abs(v) > 10**15):
            continue                              # no value, not a number, or past what programs may compute
        if any(e[0] == vals for e in out):
            continue
        out.append((vals, v))
    if out and type(out[0][1]) is bool:
        # A yes/no question needs both answers among its examples, or a constant would pass.
        yes = [e for e in out if e[1]]
        no = [e for e in out if not e[1]]
        if len(yes) < max(1, len(out)//4) or len(no) < max(1, len(out)//4):
            return []
    return out
