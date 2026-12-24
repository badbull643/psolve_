"""Genesis theories, lemmas, certificates and strategies as B objects (the V192 nucleus, psolve/base_objects.py).

The prover works on plain tuples for speed. This module gives every piece of its knowledge a B form, so that it is
the same kind of object as the rest of the engine: interned in one arena, portable as a canonical wire (Arena.pack),
and open to the structural tools that already work on B (anti-unification in psolve/induce_core.py, V2's naming).

    term        ('v', x)          logic/var(x)                      (the convention of induce_core)
                (f, a1, ..)       term/f(a1, ..)
    equation    l = r             genesis/equation(l, r)
    definition  name, kind, eqs   genesis/definition(name, kind, (eq, ..))
    theory                        genesis/theory((definition, ..))
    lemma       l = r, cert       genesis/lemma(name, l, r, cert)    name: a digest of the statement
    certificate (tag, ..)         cert/tag(..), steps as tuples (label, direction, path)
    strategy    move names        genesis/strategy((move, ..), record of limits)

Decoding is exact: decode(encode(x)) == x, and the checker can be run on what comes back from the wire.
"""
from hashlib import sha256
import json

from psolve import base_objects as O


def arena():
    return O.Arena()


# ---------------------------------------------------------------- terms
def term(a, t):
    if t[0] == 'v':
        return a.call('logic/var', a.symbol(t[1]))
    return a.call('term/'+t[0], *(term(a, x) for x in t[1:]))


def unterm(b):
    if b.op == 'logic/var':
        return ('v', b.args[0].atom)
    if b.kind != 'apply' or not b.op.startswith('term/'):
        raise ValueError(f'not a genesis term: {O.show(b)}')
    return (b.op[5:],)+tuple(unterm(x) for x in b.args)


# ---------------------------------------------------------------- definitions and theories
def definition(a, name, kind, eqs):
    return a.call('genesis/definition', a.symbol(name), a.atom(kind),
                  a.seq(*(a.call('genesis/equation', term(a, l), term(a, r)) for l, r in eqs)))


def theory(a, th):
    return a.call('genesis/theory', a.seq(*(definition(a, n, th.kinds[n], th.eqs[n]) for n in th.order)))


def untheory(b):
    from . import defs as D
    th = D.Theory(())
    for d in O.need(b, 'genesis/theory', 1)[0].args:
        name, kind, eqs = O.need(d, 'genesis/definition', 3)
        th.define(name.atom, [(unterm(e.args[0]), unterm(e.args[1])) for e in eqs.args], kind.atom)
    return th


# ---------------------------------------------------------------- certificates
def steps(a, ss):
    return a.seq(*(a.seq(a.datum(list(lab)), a.atom(d), a.seq(*(a.atom(i) for i in path))) for lab, d, path in ss))


def unsteps(b):
    out = []
    for s in b.args:
        lab, d, path = s.args
        out.append((tuple(x.atom for x in lab.children), d.atom, tuple(x.atom for x in path.args)))
    return out


def cert(a, c):
    tag = c[0]
    if tag == 'join':
        return a.call('cert/join', steps(a, c[1]), steps(a, c[2]))
    if tag == 'rw':
        return a.call('cert/rw', steps(a, c[1]), steps(a, c[2]), cert(a, c[3]))
    if tag == 'cases':
        return a.call('cert/cases', term(a, c[1]), cert(a, c[2]), cert(a, c[3]))
    if tag in ('induct', 'natcases'):
        return a.call('cert/'+tag, a.symbol(c[1]), a.symbol(c[2]), cert(a, c[3]), cert(a, c[4]))
    if tag == 'sinduct':
        qmap = a.seq(*(a.seq(a.symbol(k), a.symbol(v)) for k, v in sorted(c[3].items())))
        return a.call('cert/sinduct', a.symbol(c[1]), a.symbol(c[2]), qmap, cert(a, c[4]), cert(a, c[5]))
    if tag == 'gen':
        return a.call('cert/gen', term(a, c[1]), a.symbol(c[2]), cert(a, c[3]))
    if tag == 'subst':
        return a.call('cert/subst', a.atom(c[1]), cert(a, c[2]))
    if tag == 'hypnorm':
        return a.call('cert/hypnorm', a.atom(c[1]), steps(a, c[2]), steps(a, c[3]), cert(a, c[4]))
    if tag == 'absurd':
        return a.call('cert/absurd', a.atom(c[1]))
    if tag == 'eqhyp':
        return a.call('cert/eqhyp', a.atom(c[1]), cert(a, c[2]))
    if tag == 'inst':
        binding = a.seq(*(a.seq(a.symbol(k), term(a, v)) for k, v in sorted(c[2].items())))
        return a.call('cert/inst', a.atom(c[1]), binding, cert(a, c[3]))
    raise ValueError(f'unknown certificate node {tag}')


def uncert(b):
    tag = b.op[5:]
    x = b.args
    if tag == 'join':
        return ('join', unsteps(x[0]), unsteps(x[1]))
    if tag == 'rw':
        return ('rw', unsteps(x[0]), unsteps(x[1]), uncert(x[2]))
    if tag == 'cases':
        return ('cases', unterm(x[0]), uncert(x[1]), uncert(x[2]))
    if tag in ('induct', 'natcases'):
        return (tag, x[0].atom, x[1].atom, uncert(x[2]), uncert(x[3]))
    if tag == 'sinduct':
        return ('sinduct', x[0].atom, x[1].atom, {p.args[0].atom: p.args[1].atom for p in x[2].args},
                uncert(x[3]), uncert(x[4]))
    if tag == 'gen':
        return ('gen', unterm(x[0]), x[1].atom, uncert(x[2]))
    if tag == 'subst':
        return ('subst', x[0].atom, uncert(x[1]))
    if tag == 'hypnorm':
        return ('hypnorm', x[0].atom, unsteps(x[1]), unsteps(x[2]), uncert(x[3]))
    if tag == 'absurd':
        return ('absurd', x[0].atom)
    if tag == 'eqhyp':
        return ('eqhyp', x[0].atom, uncert(x[1]))
    if tag == 'inst':
        return ('inst', x[0].atom, {p.args[0].atom: unterm(p.args[1]) for p in x[1].args}, uncert(x[2]))
    raise ValueError(f'unknown certificate node {tag}')


# ---------------------------------------------------------------- lemmas and libraries
def digest(a, b):
    return sha256(json.dumps(a.pack(b), sort_keys=True, separators=(',', ':')).encode()).hexdigest()[:16]


def statement(a, l, r):
    return a.call('genesis/statement', term(a, l), term(a, r))


def lemma(a, l, r, c):
    s = statement(a, l, r)
    return a.call('genesis/lemma', a.symbol('lemma-'+digest(a, s)), s, cert(a, c))


def library(a, th, lemmas, certs, inactive=()):
    """The whole of what a prover knows, as one B object: theory, lemmas with their proofs, retired lemmas."""
    return a.call('genesis/library', theory(a, th),
                  a.seq(*(lemma(a, l, r, c) for (l, r), c in zip(lemmas, certs))),
                  a.seq(*(a.atom(i) for i in sorted(inactive))))


def unlibrary(b):
    th, lems, inactive = O.need(b, 'genesis/library', 3)
    lemmas, certs = [], []
    for lm in lems.args:
        _, s, c = O.need(lm, 'genesis/lemma', 3)
        lemmas.append((unterm(s.args[0]), unterm(s.args[1])))
        certs.append(uncert(c))
    return untheory(th), lemmas, certs, {x.atom for x in inactive.args}


def save(path, th, lemmas, certs, inactive=()):
    a = arena()
    with open(path, 'w') as f:
        json.dump(a.pack(library(a, th, lemmas, certs, inactive)), f, separators=(',', ':'))


def load(path):
    a = arena()
    with open(path) as f:
        return unlibrary(a.unpack(json.load(f)))


# ---------------------------------------------------------------- strategies
def strategy(a, moves, limits):
    return a.call('genesis/strategy', a.seq(*(a.symbol(m) for m in moves)), a.datum(dict(limits)))


def unstrategy(b):
    moves, limits = O.need(b, 'genesis/strategy', 2)
    return tuple(m.atom for m in moves.args), O.Arena().value(limits)
