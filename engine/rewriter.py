"""A bounded B tree transducer. Its own program is a legal subject."""
from itertools import islice, zip_longest

import portfolio
from psolve.base_objects import Arena

LEAVES = ('replace', 'grow', 'prune', 'swap')
ARITY = dict.fromkeys(LEAVES, 0) | dict(odd=1, even=1, merge=2, then=2)
SEED = ['merge', ['merge', ['prune'], ['swap']], ['merge', ['replace'], ['grow']]]
MAX_DEPTH, MAX_NODES, WIDTH = 5, 15, 16
CONTROL = {'rank': ('price', 'work', 'rule', 'search', 0),
           'delay': (1, 'interval', 'waited', 0)}


def validate(form):
    """Only a bounded acyclic instruction tree can enter the interpreter."""
    left = MAX_NODES

    def visit(node, depth):
        nonlocal left
        left -= 1
        if (left < 0 or depth > MAX_DEPTH or type(node) is not list or not node
                or type(node[0]) is not str or ARITY.get(node[0]) != len(node)-1):
            raise ValueError('invalid B search program')
        for child in node[1:]:
            visit(child, depth+1)
    visit(form, 1)


def compile_tree(a, form):
    return a.call('edit/'+form[0], *(compile_tree(a, part) for part in form[1:]))


def syntax(tree):
    return [tree.op[5:], *(syntax(arg) for arg in tree.args)]


def merge(xs, ys):
    for x, y in zip_longest(xs, ys):
        if x is not None:
            yield x
        if y is not None:
            yield y


def parts(tree):
    return tree.args if tree.op not in ('term/var', 'term/const') else ()


def local(a, op, tree, domain):
    """One typed change at the current node, using only locally built B data."""
    args = parts(tree)
    if op == 'prune':
        if domain != 'equations':
            yield from args
    elif op == 'swap' and len(args) == 2 and domain != 'equations':
        yield a.call(tree.op, args[1], args[0])
    elif op == 'replace' and not args:
        if domain in CONTROL:
            for atom in CONTROL[domain]:
                yield portfolio.formula(a, atom)
        elif domain == 'self':
            for name in LEAVES:
                yield a.call('edit/'+name)
        else:
            for atom in ((2, 'attempt', 'cases', 'known', 1) if domain == 'feedback' else (1, 0)):
                yield portfolio.formula(a, atom)
    elif op == 'grow':
        if domain in CONTROL:
            for atom in CONTROL[domain]:
                for name in ('sub', 'add'):
                    yield a.call('term/'+name, tree, portfolio.formula(a, atom))
        elif domain == 'self':
            yield a.call('edit/odd', tree)
            yield a.call('edit/even', tree)
            for child in args or (a.call('edit/replace'),):
                yield a.call('edit/then', tree, child)
                yield a.call('edit/merge', child, tree)
        elif domain == 'feedback':
            for x in ('attempt', 'known', 1):
                for name in ('add', 'sub'):
                    yield a.call('term/'+name, portfolio.formula(a, x), tree)
        elif not args:
            for x in ('width', 'rows', 'attempt'):
                for u, v in ((2, x), (x, 2)):
                    yield portfolio.formula(a, ['lt', u, v])


def rewrite(a, op, tree, domain):
    a.pay('edit_visit')
    yield from local(a, op, tree, domain)
    if domain != 'equations':
        for i, child in enumerate(parts(tree)):
            for value in rewrite(a, op, child, domain):
                yield a.call(tree.op, *tree.args[:i], value, *tree.args[i+1:])


def valid_formula(code, depth=0):
    """Integer feedback expressions only. The caller clamps their result."""
    if type(code) is int:
        return code in (1, 2)
    if type(code) is str:
        return code in ('attempt', 'cases', 'known')
    return (depth < 2 and type(code) is list and len(code) == 3 and code[0] in ('add', 'sub')
            and all(valid_formula(x, depth+1) for x in code[1:]))


def execute(a, program, subject, domain):
    """Merge interleaves. Then passes each result to the second transducer."""
    a.pay('edit_dispatch')
    op = program.op[5:]
    args = program.args
    if op == 'merge':
        stream = merge(*(execute(a, child, subject, domain) for child in args))
    elif op == 'then':
        stream = (out for mid in execute(a, args[0], subject, domain)
                  for out in execute(a, args[1], mid, domain))
    elif op in ('odd', 'even'):
        stream = islice(execute(a, args[0], subject, domain), int(op == 'even'), None, 2)
    else:
        stream = rewrite(a, op, subject, domain)
    seen = {subject}
    for result in stream:
        a.pay('edit_distinct')
        if result in seen:
            continue
        seen.add(result)
        if domain == 'self':
            try:
                validate(syntax(result))
            except ValueError:
                continue
        elif domain == 'feedback' and not valid_formula(portfolio.code(result)):
            continue
        yield result
        if len(seen) > WIDTH:
            break


def successors(form, meter):
    """Execute p(p), with no separate algorithm for enumerating successors."""
    validate(form)
    a = Arena(meter)
    program = compile_tree(a, form)
    return [syntax(t) for t in execute(a, program, program, 'self')]


def proposals(form, meter, goal, profile, incumbent=None):
    validate(form)
    a = Arena(meter)
    program = compile_tree(a, form)
    sites = sorted(('feedback', 'equations'), key=lambda k: -profile.get(k, 0))
    for site in sites:
        if not profile.get(site):
            continue
        parent = 1 if site == 'feedback' else 0
        if incumbent and incumbent['site'] == site:
            parent = incumbent['code']
        subject = portfolio.formula(a, parent)
        for t in islice(execute(a, program, subject, site), 4):
            code = portfolio.code(t)
            if site == 'equations' and code == 0:
                continue
            meter.pay('edit_emit')
            yield dict(goal=goal, site=site, code=code)
