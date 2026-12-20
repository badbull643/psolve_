"""A microscope over B terms. A probe substitutes a size and runs the
inherited strict enumerator. The checker, labels and task IDs are absent.
"""
import own_cases as C
from psolve import base_objects as B
from inquiry.spaces import statement, require
from inquiry.lab import identity
from .machine import need, size


class World:
    def __init__(self, mission, m):
        self.m = m
        a = self.a = B.Arena(m)
        require(mission.get('kind')=='evaluate','need evaluation')
        t = statement(a,mission)
        self.key = identity(a,t)
        numbers = []

        def read(x):
            m.pay('open_inspect')
            if x.op == 'term/const':
                v = x.args[0].atom
                require(type(v) in (int,bool) and v.bit_length()<=48,'integer signals')
                if type(v) is int:
                    numbers.append(v)
                return ['bool' if type(v) is bool else 'const',int(v)]
            require(x.kind=='apply' and x.op.startswith('term/'),'term')
            if x.op=='term/var':
                return ['var',x.args[0].atom]
            require(x.op!='term/pow' and (not x.op.startswith('term/dom_') or
                    x.op=='term/dom_integers'),'unsupported experiment')
            return [x.op[5:],*(read(c) for c in x.args)]
        self.tree = read(t)
        size(self.tree)
        self.n = max(numbers,default=0)
        require(self.n>=64,'no large positive coordinate')
        self.constants = list(dict.fromkeys([v for v in numbers if 1<v<=32]+[2,3,4,5,6,7,8]))[:12]
        # Check on the far side of the other explicit scales as well.
        self.stress = min(self.n-1,2*max([abs(v) for v in numbers if v!=self.n] or [0])+1)
        self.cache = {}

    def experiment(self, edits):
        # Vary constants independently, including ones that aren't the
        # default size. Never allow generated programs to create host code.
        need(type(edits) is list)
        mapping = {}
        for pair in edits:
            old,new = pair
            need(type(old) is int and type(new) is int and abs(new)<=abs(old))
            mapping[old] = new
        return self.evaluate(mapping)

    def probe(self, i):
        need(type(i) is int and 0<i<self.n)
        self.m.pay('open_probe')
        if i not in self.cache:
            self.cache[i] = self.evaluate({self.n:i})
        return self.cache[i]

    def evaluate(self,mapping):
        a = self.a

        def build(p):
            op,*rest = p
            if op in ('const','bool','var'):
                v, = rest
                if op=='const' and v in mapping:
                    v = mapping[v]
                if op=='bool':
                    v = bool(v)
                return a.call('term/'+('var' if op=='var' else 'const'),a.atom(v))
            return a.call('term/'+op,*(build(x) for x in rest))
        program = C.plan(a,build(self.tree))
        y = C.Run(self.m).value(program,{})
        need(type(y) is int and y.bit_length()<=256)
        return y
