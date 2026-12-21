"""Trusted part. The planner can only propose a permutation of coordinates.

Materialise every original local function. Each contraction keeps *all*
surviving coordinates it reads. No assertion from an experiment is trusted.
"""
from itertools import product
from math import prod

import own_cases as C
from inquiry.spaces import require, interval, integer


def split(t, op):
    if t.op == op:
        for child in t.args:
            yield from split(child, op)
    else:
        yield t


def coordinates(d, m):
    def values(t):
        lo, hi = interval(t, m)
        require(0 < hi-lo+1 <= 32, 'finite alphabet needed')
        return range(lo, hi+1)
    if d.op == 'term/dom_sequences':
        alphabet, n = d.args
        length = integer(n, m)
        require(2 <= length <= 64, 'sequence size')
        return (values(alphabet),)*length
    require(d.op == 'term/dom_tuples' and 2 <= len(d.args) <= 64, 'need independent coordinates')
    return tuple(values(c) for c in d.args)


def scope(t, x, n, m):
    m.pay('read_scope')
    if t.op == 'term/index' and t.args[0] is x:
        i = integer(t.args[1], m)
        require(0 <= i < n, 'dynamic coordinate')
        return {i}
    if t.op == 'term/const':
        v = t.args[0].atom
        require(type(v) in (int, bool) and v.bit_length() <= 40, 'literal')
        return set()
    require(t.op in (*C.ELEMENTARY, 'term/and', 'term/or', 'term/not', 'term/if',
                     'term/neg', 'term/abs', 'term/mod', 'term/floordiv', 'term/mul'),
            'unsupported factor')
    return set().union(*(scope(c, x, n, m) for c in t.args))


class Task:
    def __init__(self, tree, m):
        self.op = tree.op
        require(self.op in ('term/count','term/total','term/exists','term/maximum','term/minimum'),
                'unsupported objective')
        self.x, domain, *body = tree.args
        self.domains = coordinates(domain, m)
        self.sizes = tuple(map(len, self.domains))
        self.extreme = self.op in ('term/minimum', 'term/maximum')
        self.factors = []
        guard = body[-1]
        parts = [(t, True) for t in split(guard, 'term/and')]
        if len(body) == 2:
            parts.extend((t, False) for t in split(body[0], 'term/add' if self.extreme else 'term/mul'))
        require(len(parts) <= 256, 'factor limit')
        for t, boolean in parts:
            axes = tuple(sorted(scope(t, self.x, len(self.domains), m)))
            self.factors.append((axes, t, boolean))
        self.scopes = tuple(frozenset(k) for k, _, _ in self.factors if k)
        require(self.scopes, 'constant problem')

    def table(self, axes, t, boolean, m):
        values = [None]*len(self.sizes)
        vm = C.Run(m)
        table = {}
        for key in product(*(self.domains[i] for i in axes)):
            m.pay('materialise', len(axes)+1)
            for i, value in zip(axes,key):
                values[i] = value
            value = vm.value(t, {self.x.args[0].atom: values})
            if boolean:
                require(type(value) is bool, 'predicate type')
                value = ((0 if value else None) if self.extreme else int(value))
            require(value is None or (type(value) is int and value.bit_length() <= 128), 'factor type')
            table[key] = value
        return axes, table

    def execute(self, order, m):
        n = len(self.sizes)
        require(len(order) == n and all(type(i) is int for i in order)
                and sorted(order) == list(range(n)), 'invalid elimination certificate')
        factors = [self.table(*f, m) for f in self.factors]
        return self._contract(order,m,self.domains,factors)

    def _contract(self,order,m,domains,factors):
        """Internal contraction for native tables or replayed quotient tables."""
        sizes = tuple(map(len,domains))
        combine = max if self.op == 'term/maximum' else min
        trace = []
        for i in order:
            m.pay('partition', len(factors)+1)
            group = [(s,t) for s,t in factors if i in s]
            factors = [(s,t) for s,t in factors if i not in s]
            remaining = tuple(sorted(set().union(*(set(s) for s,_ in group))-{i}))
            axes = (i,)+remaining
            ports = [(tuple(axes.index(j) for j in s), t) for s,t in group]
            trace.append([i, list(remaining), prod(sizes[j] for j in axes)])
            table = {}
            for key in product(*(domains[j] for j in remaining)):
                best = None
                total = 0
                m.pay('output_cell', len(key)+1)
                for v in domains[i]:
                    m.pay('reduce')
                    data = (v,)+key
                    z = 0 if self.extreme else 1
                    for positions, t in ports:
                        m.pay('read_factor', 2+len(positions))
                        u = t[tuple(data[j] for j in positions)]
                        if u is None:
                            z = None
                            break
                        m.pay('combine', 1+(z.bit_length()+u.bit_length())//64)
                        z = z+u if self.extreme else z*u
                    if z is not None:
                        if self.extreme:
                            best = z if best is None else combine(best,z)
                        else:
                            total += z
                table[key] = best if self.extreme else total
            factors.append((remaining, table))
        require(all(not s for s,_ in factors), 'open axis')
        vals = [t[()] for _,t in factors]
        m.pay('final', len(vals))
        require(None not in vals, 'empty extremum')
        value = sum(vals) if self.extreme else prod(vals)
        return (bool(value) if self.op == 'term/exists' else value), trace
