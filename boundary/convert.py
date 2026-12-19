"""Convert a V185 mission (JSON) into V114's term encoding, for the hidden evaluator.

The mission's term is Python-like text using and/or/not. V114 terms use & | ~ on term objects, so the
conversion is a syntax rewrite only: no constants, bounds or structure are added.
"""
import ast
import json

BINDERS = {'count', 'total', 'maximum', 'minimum', 'exists', 'forall', 'setof', 'image'}
VOCAB = BINDERS | {'integers', 'reals', 'cells', 'points', 'subsets', 'sequences', 'tuples', 'permutations',
                   'functions', 'colourings', 'member', 'card', 'if_', 'abs', 'named', 'And', 'Or', 'Not'}


class Invalid(ValueError):
    pass


class _Rewrite(ast.NodeTransformer):
    def visit_BoolOp(self, node):
        self.generic_visit(node)
        op = ast.BitAnd() if isinstance(node.op, ast.And) else ast.BitOr()
        out = node.values[0]
        for v in node.values[1:]:
            out = ast.BinOp(left=out, op=op, right=v)
        return out

    def visit_UnaryOp(self, node):
        self.generic_visit(node)
        if isinstance(node.op, ast.Not):
            return ast.UnaryOp(op=ast.Invert(), operand=node.operand)
        return node


def load(path):
    with open(path) as f:
        m = json.load(f)
    validate(m)
    return m


def validate(m):
    if m.get('schema') != 'psolver-v185' or m.get('kind') != 'evaluate':
        raise Invalid('expected a psolver-v185 evaluate mission')
    if not isinstance(m.get('parameters'), dict) or not isinstance(m.get('term'), str):
        raise Invalid('mission needs parameters and a term')


def to_v114(m):
    validate(m)
    params = m['parameters']
    tree = ast.parse(m['term'], mode='eval')
    binders = set()
    for n in ast.walk(tree):
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in BINDERS:
            if not n.args or not isinstance(n.args[0], ast.Name):
                raise Invalid('binder variable must be a name')
            binders.add(n.args[0].id)
    for n in ast.walk(tree):
        if isinstance(n, ast.Name) and n.id not in params and n.id not in binders and n.id not in VOCAB \
                and n.id not in ('None', 'True', 'False'):
            raise Invalid('unbound name ' + n.id)
    clash = binders & set(params)
    if clash:
        raise Invalid('binder shadows parameter ' + sorted(clash)[0])
    body = ast.unparse(ast.fix_missing_locations(_Rewrite().visit(tree)))
    lines = ['# Generated from a psolver-v185 mission by boundary/convert.py', 'PARAMS = ' + json.dumps(params)]
    lines += [f'{p} = param("{p}")' for p in sorted(params)]
    lines += [f'{v} = var("{v}")' for v in sorted(binders)]
    lines.append('PROBLEM = ' + body)
    return '\n'.join(lines) + '\n'
