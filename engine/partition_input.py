"""Translate literal comparisons into finite observations and check their scope."""
from collections import Counter
from itertools import product
import operator

from invention import need
from mask_relations import clauses
from partition_search import merge

OPS = {'term/eq': operator.eq, 'term/ne': operator.ne, 'term/le': operator.le, 'term/lt': operator.lt}
SCALAR = set(OPS) | {'term/var', 'term/const', 'term/add', 'term/sub', 'term/mul',
                     'term/neg', 'term/mod', 'term/floordiv', 'term/abs', 'term/if',
                     'term/and', 'term/or', 'term/not', 'term/index'}


def reindex(m, factor, mapping, base):
    """Substitute coordinates in a finite table, including diagonal restriction."""
    scope, table = factor
    mapped = tuple(mapping[i] for i in scope)
    dest = tuple(sorted(set(mapped)))
    if mapped == dest:
        m.pay('rename', len(scope)+len(table))
        return dest, table
    positions = [dest.index(i) for i in mapped]
    values = []
    for values_at_dest in product(range(base), repeat=len(dest)):
        m.pay('reindex', len(scope)+1)
        offset = 0
        for pos in positions:
            offset = base*offset + values_at_dest[pos]
        values.append(table[offset])
    return dest, tuple(values)


class Problem:
    def __init__(self, lab):
        self.lab, self.m = lab, lab.m
        need(lab.task.op == 'term/count', 'requires a finite count')
        self.x, domain, predicate = lab.task.args
        self.name = self.x.args[0].atom
        self.identity, self.symbols = self.dimensions(domain)
        self.maps, self.generators, self.filters = [], {}, []
        self.constraints, self.sums = [], []
        self.strict = None
        for c in clauses(predicate):
            if self.leaders(c) or self.aggregate(c):
                continue
            self.local(c, {})
        need(self.generators, 'no equality observations')

    def dimensions(self, d):
        if d.op == 'term/dom_sequences':
            alphabet, length = d.args
            symbols = tuple(self.interval(alphabet, {}))
            n = self.number(length, {})
        else:
            need(d.op in ('term/dom_functions', 'term/dom_colourings'), 'requires a finite product')
            axes = self.interval(d.args[0], {})
            need(axes.start == 0, 'coordinates must start at zero')
            n = len(axes)
            if d.op == 'term/dom_functions':
                symbols = tuple(self.interval(d.args[1], {}))
            else:
                k = self.number(d.args[1], {})
                need(1 <= k <= 16, 'colour limit')
                symbols = tuple(range(k))
        need(1 <= n <= 96 and 1 <= len(symbols) <= 16, 'product dimensions')
        return tuple(range(n)), symbols

    def number(self, t, env):
        # No object or free names are present in a coordinate expression.
        def legal(z):
            self.m.pay('check_numeric')
            need(z.op in SCALAR and z.op != 'term/index', 'indirect numeric expression')
            if z.op == 'term/var':
                need(z.args[0].atom in env, 'unbound coordinate')
            elif z.op == 'term/const':
                need(type(z.args[0].atom) in (int, bool), 'nonnumeric constant')
            else:
                for c in z.args:
                    legal(c)
        legal(t)
        v = self.lab.run.value(t, env)
        need(type(v) is int and v.bit_length() <= 60, 'invalid numeric value')
        return v

    def interval(self, d, env):
        need(d.op == 'term/dom_integers', 'requires integer binder')
        a, b = (self.number(z, env) for z in d.args)
        need(b-a < 256, 'binder too large')
        return range(a, b+1)

    def bind(self, t, env):
        var, d = t.args[:2]
        key = var.args[0].atom
        need(key != self.name and key not in env, 'shadowed coordinate')
        for i in self.interval(d, env):
            self.m.pay('bind_coordinate')
            yield {**env, key: i}

    def read(self, t, env):
        need(t.op == 'term/index' and t.args[0] is self.x, 'not a direct read')
        i = self.number(t.args[1], env)
        need(0 <= i < len(self.identity), 'coordinate out of range')
        return i

    def observe(self, links):
        p = merge(self.m, self.identity, links)
        self.generators.setdefault(p, None)
        return p

    def leaders(self, c):
        if c.op != 'term/forall':
            return False
        body = c.args[2]
        equal = None
        if body.op == 'term/or':
            equal, body = body.args
        if body.op != 'term/exists' or body.args[2].op != 'term/and':
            return False
        less, prefix = body.args[2].args
        if less.op != 'term/lt' or prefix.op != 'term/forall':
            return False
        need(self.strict in (None, equal is None), 'mixed strict and weak leaders')
        self.strict = equal is None
        if equal is not None:
            need(equal.op == 'term/forall', 'unrecognized tie test')

        # Check one common order of every coordinate, with exact equality
        # at all earlier positions. No assumptions about the rearrangement.
        def pattern(binder, comparison, expected):
            v = binder.args[0]
            need(comparison.op == expected and comparison.args[0] is self.lab.t('index', self.x, v),
                 'different comparison order')
            rhs = comparison.args[1]
            need(rhs.op == 'term/index' and rhs.args[0] is self.x, 'not a rearrangement')
            return rhs.args[1]

        u = body.args[0]
        transform = pattern(body, less, 'term/lt')

        def same_map(binder):
            v = binder.args[0]
            expression = pattern(binder, binder.args[2], 'term/eq')
            def rename(t):
                self.m.pay('rename_bound')
                if t is v:
                    return u
                if t.op == 'term/var':
                    need(t is not u or v is u, 'prefix depends on later position')
                    return t
                if t.op == 'term/const':
                    return t
                need(t.op in SCALAR, 'nested index expression')
                return self.lab.t(t.op[5:], *(rename(z) for z in t.args))
            need(rename(expression) is transform, 'different tie and comparison maps')

        same_map(prefix)
        if equal is not None:
            same_map(equal)
        r = c.args[0]
        need(r is not self.x and u not in (self.x, r) and
             prefix.args[0] not in (self.x, r, u) and
             (equal is None or equal.args[0] not in (self.x, r)), 'captured index')
        for env in self.bind(c, {}):
            need(tuple(self.interval(body.args[1], env)) == self.identity, 'partial comparison')
            if equal is not None:
                need(tuple(self.interval(equal.args[1], env)) == self.identity, 'partial tie')
            mapping = []
            for j, local in enumerate(self.bind(body, env)):
                need(self.interval(prefix.args[1], local) == range(j), 'incorrect prefix')
                mapping.append(self.read(less.args[1], local))
            g = tuple(mapping)
            need(not self.strict or g != self.identity, 'strict self comparison')
            self.maps.append(g)
            self.observe(list(enumerate(g)))
        return True

    def aggregate(self, c):
        if c.op not in OPS:
            return False
        expr, bound = c.args
        flip = False
        if bound.op in ('term/count', 'term/total'):
            expr, bound = bound, expr
            flip = True
        if expr.op not in ('term/count', 'term/total'):
            return False
        endpoint = self.number(bound, {})
        compare = OPS[c.op]
        def test(value):
            return compare(endpoint, value) if flip else compare(value, endpoint)

        body = expr.args[2]
        nested = body.op == 'term/forall'
        atom = body.args[2] if nested else body
        if (expr.op == 'term/count' and atom.op == 'term/eq'
                and all(x.op == 'term/index' for x in atom.args)):
            patterns = []
            for env in self.bind(expr, {}):
                domains = self.bind(body, env) if nested else [env]
                links = [tuple(self.read(x, ctx) for x in atom.args) for ctx in domains]
                patterns.append(self.observe(links))

            def accept(has):
                self.m.pay('check_filter', 1+len(patterns))
                return test(sum(has(p) for p in patterns))
            self.filters.append(accept)
            return True
        if expr.op == 'term/total':
            need(expr.args[3] is self.lab.const(True), 'conditional total')
        self.sums.append(([self.factor(body, env, expr.op == 'term/count')
                           for env in self.bind(expr, {})], test))
        return True

    def local(self, t, env):
        if t.op == 'term/forall':
            for ctx in self.bind(t, env):
                self.local(t.args[2], ctx)
        else:
            self.constraints.append(self.factor(t, env, True))

    def factor(self, t, env, boolean):
        reads = set()
        def visit(z):
            self.m.pay('factor_scope')
            need(z.op in SCALAR, 'unsupported global condition')
            if z.op == 'term/index':
                reads.add(self.read(z, env))
            elif z.op == 'term/var':
                need(z.args[0].atom in env, 'whole product read')
            elif z.op != 'term/const':
                for child in z.args:
                    visit(child)
        visit(t)
        fields = tuple(sorted(reads))
        self.m.pay('factor_table', len(self.symbols)**len(fields))
        table = []
        for values in product(self.symbols, repeat=len(fields)):
            value = self.lab.run.value(t, {**env, self.name: dict(zip(fields, values))})
            need(type(value) is (bool if boolean else int), 'ill-typed table')
            table.append(int(value))
        return fields, tuple(table)

    def verify_invariance(self, group):
        for g in group:
            if g == self.identity:
                continue
            for factors in [self.constraints]+[fs for fs, _ in self.sums]:
                other = Counter(reindex(self.m, f, g, len(self.symbols)) for f in factors)
                need(other == Counter(factors), 'side condition changes under action')
