"""Lift learned scalar witness programs into composable B-tree rewrites.

A slot beside the branch with the variable is a carried expression.
A demonstrated input can embed another application in place of its variable.
Reconstruct the next request representation with the output in the slot.
No inverse operators or equation rearrangement formulas are supplied.
"""
from itertools import count
from . import universal_discovery as U
from .program_kernel import Invalid

SLOT = ('slot',)
VAR = ('var',)


def dependencies(m, p):
    m.pay('compose_dependencies')
    if p[0] == 'arg':
        return {p[1]}
    if p[0] != 'apply':
        raise Invalid('not a scalar expression')
    return set().union(*(dependencies(m, x) for x in p[2:]))


def bind(m, program, args):
    m.pay('compose_bind')
    if program[0] == 'arg':
        return args[program[1]]
    if program[0] != 'apply':
        raise Invalid('not a scalar expression')
    return U.app(program[1], *(bind(m, z, args) for z in program[2:]))


def compose(m, shape, models):
    """Emit scalar ASTs over original literal positions in traversal order."""
    ports = count()
    def label(x):
        m.pay('compose_label')
        if x == SLOT:
            return ('value', U.arg(next(ports)))
        return (x[0], *(label(y) for y in x[1:]))

    def ground(x):
        m.pay('compose_ground')
        if x == VAR:
            raise Invalid('a required input still contains the variable')
        if x[0] == 'value':
            return x[1]
        return U.app(x[0][5:], *(ground(y) for y in x[1:]))

    def descend(tree, history):
        for pattern, p in models.items():
            m.pay('compose_match')
            if pattern[0] != tree[0] or len(pattern) != 3 or SLOT not in pattern[1:]:
                continue
            carry = pattern.index(SLOT)
            branch = 3 - carry
            if pattern[branch] in (VAR, SLOT):
                continue
            coords, holes = [], []
            def match(x, y):
                m.pay('compose_shape')
                if x == SLOT:
                    coords.append(ground(y))
                elif x == VAR:
                    holes.append(y)
                elif x[0] == y[0] and len(x) == len(y):
                    for a, b in zip(x[1:], y[1:]):
                        match(a, b)
                else:
                    raise Invalid('head mismatch')
            try:
                match(pattern, tree)
            except Invalid:
                continue
            if len(holes) != 1:
                continue
            # Demand use of every input position for a transferable step.
            if dependencies(m, p) != set(range(len(coords))):
                continue
            value = bind(m, p, coords)
            trace = history + (pattern,)
            if holes[0] == VAR:
                if len(trace)>1 or shape != pattern:
                    yield value, trace
            else:
                # Strictly smaller variable-bearing subtree, explicit carry.
                new = list(tree)
                new[branch], new[carry] = holes[0], ('value', value)
                yield from descend(tuple(new), trace)
    yield from descend(label(shape), ())
