"""The elementary operations on B objects (docs/BASELINE.md, B3), and the elementary instruction set beneath them (B2).

The archive's grammar has seven families, at their most generic, acting on any B object:

  combine     pair, push (append a child), join (concatenate)
  separate    child (project), size, drop (delete a child), restrict (keep the children a test accepts)
  transform   map (a program over the children), substitute (replace children equal to one value by another),
              reverse and permute (rearrange the children)
  compare     same (structural equality), and the instruction set's eq, ne, lt, le; choose (pick by a test)
  collect     range (the family 0, 1, ..., n-1)
  abstract    group (children with equal keys, in order of first appearance)
  repeat      iterate (apply n times), until (apply while a test holds), fold (combine the children in order)

The instruction set is the V210 list only: add, sub, mul, div (exact), eq, ne, lt, le, and, or, not. Floor division,
remainder and powers are not here: the engine must rebuild them. Derived moves (quotient = group then cancel,
orbits, repair) are not here either.

Values are integers, exact fractions, booleans and tuples of values (a B tuple's children). A program is a nested
tuple: ('in', i) is the i-th input, ('x',) the argument of the function a higher-order operation applies, ('acc',)
the running value of a fold, ('k', v) a constant 0, 1, 2 or True/False, and ('op', a, b, ...) an application.
`to_b` turns a program into an interned B object. Every operation is charged to a meter; a program that runs past it,
or applies an operation to values of the wrong kind, is undefined (Undefined), never wrong.

`choose` is declared here as part of the compare family: picking by a test. It is the one operation beyond the
grammar's verbs, and it is listed as supplied.
"""
from fractions import Fraction

CAP = 10**18                      # a value past this is undefined


class Undefined(Exception):
    pass


class Meter:
    def __init__(self, limit):
        self.left = limit
        self.used = 0

    def pay(self, n=1):
        self.left -= n
        self.used += n
        if self.left < 0:
            raise Undefined('out of work')


# name -> (family, argument kinds, result kind). Kinds: N number, B boolean, T tuple, A anything; F, G functions of
# x (and of acc and x for a fold) returning A or B.
OPS = {
    # B2, the instruction set
    'add': ('arith', 'NN', 'N'), 'sub': ('arith', 'NN', 'N'), 'mul': ('arith', 'NN', 'N'), 'div': ('arith', 'NN', 'N'),
    'eq': ('compare', 'NN', 'B'), 'ne': ('compare', 'NN', 'B'), 'lt': ('compare', 'NN', 'B'),
    'le': ('compare', 'NN', 'B'), 'and': ('arith', 'BB', 'B'), 'or': ('arith', 'BB', 'B'), 'not': ('arith', 'B', 'B'),
    # B3
    'pair': ('combine', 'AA', 'T'), 'push': ('combine', 'TA', 'T'), 'join': ('combine', 'TT', 'T'),
    'child': ('separate', 'TN', 'A'), 'size': ('separate', 'T', 'N'), 'drop': ('separate', 'TN', 'T'),
    'restrict': ('separate', 'PT', 'T'),
    'map': ('transform', 'FT', 'T'), 'substitute': ('transform', 'TAA', 'T'), 'reverse': ('transform', 'T', 'T'),
    'permute': ('transform', 'TT', 'T'),
    'same': ('compare', 'AA', 'B'), 'choose': ('compare', 'BAA', 'A'),
    'range': ('collect', 'N', 'T'),
    'group': ('abstract', 'FT', 'T'),
    'iterate': ('repeat', 'FAN', 'A'), 'until': ('repeat', 'PFA', 'A'), 'fold': ('repeat', 'GAT', 'A'),
}
FAMILIES = ('combine', 'separate', 'transform', 'compare', 'collect', 'abstract', 'repeat', 'arith')
CONSTANTS = (0, 1, 2, True, False)


def number(v):
    if type(v) is bool or type(v) not in (int, Fraction):
        raise Undefined('not a number')
    return v


def boolean(v):
    if type(v) is not bool:
        raise Undefined('not a boolean')
    return v


def tup(v):
    if type(v) is not tuple:
        raise Undefined('not a tuple')
    return v


def checked(v):
    if type(v) in (int, Fraction) and type(v) is not bool and abs(v) > CAP:
        raise Undefined('too large')
    if type(v) is Fraction and v.denominator == 1:
        return int(v)
    return v


def run(p, inputs, meter, x=None, acc=None, lib=None):
    """The value of program p on the inputs (a tuple of values)."""
    meter.pay()
    h = p[0]
    if h == 'in':
        if p[1] >= len(inputs):
            raise Undefined('no such input')
        return inputs[p[1]]
    if h == 'x':
        if x is None:
            raise Undefined('no argument')
        return x
    if h == 'acc':
        if acc is None:
            raise Undefined('no accumulator')
        return acc
    if h == 'k':
        return p[1]
    if h == 'call':                          # a named library operation (lib: name -> (arity, body))
        if lib is None or p[1] not in lib:
            raise Undefined('unknown name')
        arity, body = lib[p[1]]
        args = tuple(run(a, inputs, meter, x, acc, lib) for a in p[2:])
        return run(body, args, meter, None, None, lib)

    def ev(q, xx=x, aa=acc):
        return run(q, inputs, meter, xx, aa, lib)
    if h in ('add', 'sub', 'mul', 'div'):
        a, b = number(ev(p[1])), number(ev(p[2]))
        if h == 'add':
            return checked(a+b)
        if h == 'sub':
            return checked(a-b)
        if h == 'mul':
            return checked(a*b)
        if b == 0:
            raise Undefined('division by zero')
        return checked(Fraction(a)/b)
    if h in ('eq', 'ne', 'lt', 'le'):
        a, b = number(ev(p[1])), number(ev(p[2]))
        return {'eq': a == b, 'ne': a != b, 'lt': a < b, 'le': a <= b}[h]
    if h == 'and':
        return boolean(ev(p[1])) and boolean(ev(p[2]))
    if h == 'or':
        return boolean(ev(p[1])) or boolean(ev(p[2]))
    if h == 'not':
        return not boolean(ev(p[1]))
    if h == 'pair':
        return (ev(p[1]), ev(p[2]))
    if h == 'push':
        t = tup(ev(p[1]))
        meter.pay(len(t))
        return t+(ev(p[2]),)
    if h == 'join':
        a, b = tup(ev(p[1])), tup(ev(p[2]))
        meter.pay(len(a)+len(b))
        return a+b
    if h == 'child':
        t, i = tup(ev(p[1])), number(ev(p[2]))
        if type(i) is not int or not 0 <= i < len(t):
            raise Undefined('no such child')
        return t[i]
    if h == 'size':
        return len(tup(ev(p[1])))
    if h == 'drop':
        t, i = tup(ev(p[1])), number(ev(p[2]))
        if type(i) is not int or not 0 <= i < len(t):
            raise Undefined('no such child')
        meter.pay(len(t))
        return t[:i]+t[i+1:]
    if h == 'restrict':
        t = tup(ev(p[2]))
        return tuple(c for c in t if boolean(ev(p[1], c)))
    if h == 'map':
        t = tup(ev(p[2]))
        return tuple(ev(p[1], c) for c in t)
    if h == 'substitute':
        t, a, b = tup(ev(p[1])), ev(p[2]), ev(p[3])
        meter.pay(len(t))
        return tuple(b if c == a else c for c in t)
    if h == 'reverse':
        t = tup(ev(p[1]))
        meter.pay(len(t))
        return t[::-1]
    if h == 'permute':
        t, order = tup(ev(p[1])), tup(ev(p[2]))
        if sorted(order) != list(range(len(t))):
            raise Undefined('not a permutation')
        meter.pay(len(t))
        return tuple(t[i] for i in order)
    if h == 'same':
        return ev(p[1]) == ev(p[2])
    if h == 'choose':
        return ev(p[2]) if boolean(ev(p[1])) else ev(p[3])
    if h == 'range':
        n = number(ev(p[1]))
        if type(n) is not int or n < 0 or n > 100_000:
            raise Undefined('bad range')
        meter.pay(n)
        return tuple(range(n))
    if h == 'group':
        t = tup(ev(p[2]))
        keys, groups = [], {}
        for c in t:
            k = ev(p[1], c)
            if k not in groups:
                keys.append(k)
                groups[k] = []
            groups[k].append(c)
        return tuple(tuple(groups[k]) for k in keys)
    if h == 'iterate':
        v, n = ev(p[2]), number(ev(p[3]))
        if type(n) is not int or n < 0:
            raise Undefined('bad count')
        for _ in range(n):
            v = ev(p[1], v)
        return v
    if h == 'until':
        v = ev(p[3])
        while boolean(ev(p[1], v)):
            v = ev(p[2], v)
        return v
    if h == 'fold':
        v = ev(p[2])
        for c in tup(ev(p[3])):
            v = run(p[1], inputs, meter, c, v, lib)
        return v
    raise Undefined(f'unknown operation {h}')


def size_of(p):
    """The number of nodes; a library call counts 1 plus its arguments."""
    if p[0] in ('in', 'x', 'acc', 'k'):
        return 1
    if p[0] == 'call':
        return 1+sum(size_of(a) for a in p[2:])
    return 1+sum(size_of(a) for a in p[1:])


def show(p):
    h = p[0]
    if h == 'in':
        return f'in{p[1]}'
    if h in ('x', 'acc'):
        return h
    if h == 'k':
        return repr(p[1])
    if h == 'call':
        return f'{p[1]}({", ".join(show(a) for a in p[2:])})'
    return f'{h}({", ".join(show(a) for a in p[1:])})'


def to_b(arena, p):
    """A program as an interned B object: ('op', a, ...) is apply(symbol op, ...), leaves are applications too."""
    h = p[0]
    if h == 'k':
        return arena.call('k', arena.atom(p[1]))
    if h == 'in':
        return arena.call('in', arena.atom(p[1]))
    if h in ('x', 'acc'):
        return arena.call(h)
    if h == 'call':
        return arena.call('call', arena.atom(p[1]), *(to_b(arena, a) for a in p[2:]))
    return arena.call(h, *(to_b(arena, a) for a in p[1:]))


HIGHER = {'restrict', 'map', 'group', 'iterate', 'until', 'fold'}


def apply(h, a, meter):
    """A first-order operation on already computed argument values (the same meanings as run)."""
    meter.pay()
    if h in ('add', 'sub', 'mul', 'div'):
        x, y = number(a[0]), number(a[1])
        if h == 'add':
            return checked(x+y)
        if h == 'sub':
            return checked(x-y)
        if h == 'mul':
            return checked(x*y)
        if y == 0:
            raise Undefined('division by zero')
        return checked(Fraction(x)/y)
    if h in ('eq', 'ne', 'lt', 'le'):
        x, y = number(a[0]), number(a[1])
        return {'eq': x == y, 'ne': x != y, 'lt': x < y, 'le': x <= y}[h]
    if h == 'and':
        return boolean(a[0]) and boolean(a[1])
    if h == 'or':
        return boolean(a[0]) or boolean(a[1])
    if h == 'not':
        return not boolean(a[0])
    if h == 'pair':
        return (a[0], a[1])
    if h == 'push':
        return tup(a[0])+(a[1],)
    if h == 'join':
        return tup(a[0])+tup(a[1])
    if h == 'child':
        t, i = tup(a[0]), number(a[1])
        if type(i) is not int or not 0 <= i < len(t):
            raise Undefined('no such child')
        return t[i]
    if h == 'size':
        return len(tup(a[0]))
    if h == 'drop':
        t, i = tup(a[0]), number(a[1])
        if type(i) is not int or not 0 <= i < len(t):
            raise Undefined('no such child')
        return t[:i]+t[i+1:]
    if h == 'substitute':
        t = tup(a[0])
        return tuple(a[2] if c == a[1] else c for c in t)
    if h == 'reverse':
        return tup(a[0])[::-1]
    if h == 'permute':
        t, order = tup(a[0]), tup(a[1])
        if sorted(order) != list(range(len(t))):
            raise Undefined('not a permutation')
        return tuple(t[i] for i in order)
    if h == 'same':
        return a[0] == a[1]
    if h == 'choose':
        return a[1] if boolean(a[0]) else a[2]
    if h == 'range':
        n = number(a[0])
        if type(n) is not int or n < 0 or n > 100_000:
            raise Undefined('bad range')
        meter.pay(n)
        return tuple(range(n))
    raise Undefined(f'not first-order: {h}')
