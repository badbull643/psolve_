"""The C enumerator (enum.c) from Python: build its input, run it, read the program back.

The C program only searches. Every program it returns is run again here with b3.run, the reference meanings, on
every example; a mismatch is reported as no result. So the C code can lose a solution but never admit a wrong one.
"""
from fractions import Fraction
import hashlib
import os
from pathlib import Path
import subprocess

from . import b3, search

HERE = Path(__file__).resolve().parent
NAMES = ["add", "sub", "mul", "div", "eq", "ne", "lt", "le", "and", "or", "not", "pair", "push", "join", "child", "size",
         "drop", "restrict", "map", "substitute", "reverse", "permute", "same", "choose", "range", "group", "iterate",
         "until", "fold"]
SIG = dict(zip(NAMES, ["NN"]*8+["BB", "BB", "B", "AA", "TA", "TT", "TN", "T", "TN", "PT", "FT", "TAA", "T", "TT", "AA",
                                   "BAA", "N", "FT", "FAN", "PFA", "GAT"]))


def binary():
    """Compile enum.c once per source version, into a cache outside the repository."""
    src = (HERE/'enum.c').read_bytes()
    out = Path(os.environ.get('TMPDIR', '/tmp'))/f'b3enum_{hashlib.sha256(src).hexdigest()[:12]}'
    if not out.exists():
        subprocess.run(['gcc', '-O3', '-march=native', '-w', '-o', str(out), str(HERE/'enum.c')], check=True)
    return out


def value(v):
    if type(v) is bool:
        return 'B1' if v else 'B0'
    if type(v) is int:
        return f'I{v}'
    if type(v) is Fraction:
        return f'Q{v.numerator}/{v.denominator}'
    if type(v) is tuple:
        return ' '.join([f'T{len(v)}']+[value(c) for c in v])
    raise ValueError('not a value')


def prefix(p, libnames):
    h = p[0]
    if h == 'in':
        return [f'in{p[1]}']
    if h in ('x', 'acc'):
        return [h]
    if h == 'k':
        return [f'k{list(CONST).index(p[1])}'] if False else [f'k{const_index(p[1])}']
    if h == 'call':
        return [f'L{libnames.index(p[1])}']+[t for a in p[2:] for t in prefix(a, libnames)]
    return [h]+[t for a in p[1:] for t in prefix(a, libnames)]


CONST = b3.CONSTANTS


def const_index(v):
    for i, c in enumerate(CONST):
        if c == v and type(c) is type(v):
            return i
    raise ValueError('not a constant')


def parse(tokens, libnames, lib):
    t = tokens.pop(0)
    if t.startswith('in'):
        return ('in', int(t[2:]))
    if t in ('x', 'acc'):
        return (t,)
    if t[0] == 'k':
        return ('k', CONST[int(t[1:])])
    if t[0] == 'L':
        name = libnames[int(t[1:])]
        return ('call', name)+tuple(parse(tokens, libnames, lib) for _ in range(lib[name][0]))
    return (t,)+tuple(parse(tokens, libnames, lib) for _ in SIG[t])


def samples(examples):
    return search.Search(examples).samples()


def enumerate_(examples, lib=None, order=None, max_cost=9, budget=50_000_000, timeout=120):
    """(program, cost, work, log) of the cheapest program matching the examples, or (None, None, work, log). The
    budget and the work are evaluation steps."""
    lib = dict(lib or {})
    order = dict(order or search.ORDER)
    libnames = sorted(lib)
    ops = [n for n in NAMES if n in order]
    lines = [str(len(ops))+' '+' '.join(f'{NAMES.index(n)} {order[n]}' for n in ops)]
    lines.append(str(len(libnames))+' '+' '.join(f'{lib[n][0]} {order.get(("call", n), 1)} '+' '.join(prefix(lib[n][1], libnames))
                                                 for n in libnames))
    lines.append(str(len(CONST))+' '+' '.join(value(c) for c in CONST))
    lines.append(f'{len(examples[0][0])} {len(examples)}')
    for inputs, target in examples:
        lines.append(' '.join(value(v) for v in inputs)+' '+value(target))
    xs = samples(examples)
    lines.append(str(len(xs))+' '+' '.join(value(v) for v in xs))
    lines.append(f'{max_cost} {budget}')
    try:
        r = subprocess.run([str(binary())], input='\n'.join(lines)+'\n', capture_output=True, text=True,
                           timeout=timeout)
    except subprocess.TimeoutExpired:
        return None, None, budget, 'out of time'
    out = r.stdout.split()
    if not out:
        raise RuntimeError(f'enumerator failed: {r.stderr[-300:]}')
    if out[0] == 'NONE':
        return None, None, int(out[2]), r.stderr          # the work spent, in evaluation steps
    cost = int(out[1])
    prog = parse(out[2:], libnames, lib)
    tried = next((int(l.split()[3]) for l in r.stderr.splitlines() if l.startswith('tried')), None)
    # The reference meanings decide.
    for inputs, target in examples:
        try:
            v = b3.run(prog, inputs, b3.Meter(100_000), lib=lib)
        except b3.Undefined:
            return None, None, tried, 'reference rejected the program'
        if v != target or type(v) is not type(target):
            return None, None, tried, 'reference disagrees'
    return prog, cost, tried, r.stderr


def synthesise(examples, pool, lib=None, order=None, max_cost=9, budget=200_000_000, rounds=6, judge=None):
    """Counterexample-guided search with the C enumerator; every acceptance by the reference interpreter."""
    ex = list(examples)
    tried = 0
    for _ in range(rounds):
        prog, cost, t, log = enumerate_(ex, lib, order, max_cost, budget-tried)
        tried += t or 0
        if prog is None:
            return dict(program=None, tried=tried, examples=len(ex), log=log[-500:])
        bad = None
        for inputs, want in pool:
            try:
                v = b3.run(prog, inputs, b3.Meter(400_000), lib=lib)
            except b3.Undefined:
                v = None
            if v != want or type(v) is not type(want):
                bad = (inputs, want)
                break
        if bad is None and judge is not None:
            bad = judge(prog)
        if bad is None:
            return dict(program=prog, cost=cost, tried=tried, examples=len(ex))
        ex.append(bad)
    return dict(program=None, tried=tried, examples=len(ex))
