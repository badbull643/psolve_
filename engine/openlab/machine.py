"""A small reflective machine. Code and data are ordinary B list literals.

No host eval, imports, files, random state or objects supplied by the caller.
The only external operation is a request to the current lab. A private slice
stops a non-halting proposal without taking down the other researchers.
"""
from operator import add, sub, mul, floordiv, mod, lt, eq


class Fault(Exception):
    pass


def need(ok):
    if not ok:
        raise Fault()


def size(t, limit=4096, depth=0):
    # Count expanded size, including shared subtrees. Stop before expansion.
    need(limit > 0 and depth <= 60)
    if type(t) is list:
        k = 1
        for x in t:
            k += size(x, limit-k, depth+1)
        return k
    need((type(t) is int and t.bit_length() <= 512) or
         (type(t) is str and len(t) <= 128))
    return 1


def put(t, old, new):
    if t == old:
        return new
    return [put(x, old, new) for x in t] if type(t) is list else t


OPS = {'+':add, '-':sub, '*':mul, '//':floordiv, '%':mod, '<':lt, '=':eq}
WORDS = [*OPS, 'if','list','quote','len','at','cat','slice','range','map','fold',
         'run','while','let','subst','request','flat','islist']


class VM:
    def __init__(self, meter, fuel, request=None):
        self.m, self.left, self.request = meter, fuel, request

    def tick(self, n=1):
        k = min(n,self.left)
        self.m.pay('open_vm', k)
        self.left -= k
        need(k == n)

    def checked(self, value):
        self.tick(size(value))
        return value

    def run(self, code, env):
        try:
            return self.step(code, env)
        except (KeyError, TypeError, ArithmeticError, ValueError, IndexError, RecursionError):
            raise Fault() from None

    def step(self, expr, env):
        self.tick()
        if type(expr) is int:
            return expr
        if type(expr) is str:
            return env[expr] if expr.startswith('$') else expr
        op, *args = expr
        need(type(op) is str)

        def go(t):
            return self.step(t, env)

        if op == 'quote':
            value, = args
            return value
        if op == 'if':
            c, a, b = args
            return go(a if go(c) else b)
        if op == 'let':
            name, x, body = args
            need(type(name) is str and name.startswith('$'))
            return self.step(body, {**env,name:go(x)})
        if op == 'run':
            source, x = args
            return self.step(go(source), {**env,'$arg':go(x)})
        if op == 'while':
            start, cond, body = args
            local = dict(env)
            local['$acc'] = go(start)
            while self.step(cond,local):
                local['$acc'] = self.step(body,local)
            return local['$acc']
        if op in ('map','fold'):
            seq, *init, body = args
            xs = go(seq)
            need(type(xs) is list and len(init) == int(op=='fold'))
            acc = go(init[0]) if init else []
            room = 4095
            for x in xs:
                value = self.step(body,{**env,'$it':x,'$acc':acc if init else 0})
                if init:
                    acc = value
                else:
                    k = size(value,room)
                    room -= k
                    self.tick(k)
                    acc.append(value)
            return acc
        values = [go(t) for t in args]
        if op in OPS:
            a,b = values
            if op == '=':
                self.tick(size(a)+size(b))
            else:
                need(type(a) is int and type(b) is int)
                self.tick((a.bit_length()+b.bit_length())//64)
            v = int(OPS[op](a,b))
            need(v.bit_length()<=512)
            return v
        if op == 'list':
            return self.checked(values)
        if op == 'cat':
            need(all(type(v) is list for v in values))
            self.tick(sum(map(len,values)))
            return self.checked([x for v in values for x in v])
        if op == 'subst':
            t,old,new = values
            self.tick(size(t)*size(old))
            return self.checked(put(t,old,new))
        if op == 'range':
            a,b = values
            need(0 <= b-a <= 1024)
            return self.checked(list(range(a,b)))
        x,*rest = values
        if op == 'islist':
            return int(type(x) is list)
        if op == 'request':
            need(self.request is not None and not rest)
            return self.checked(self.request(x))
        need(type(x) is list)
        if op == 'at':
            i, = rest
            return x[i]
        if op == 'len':
            return len(x)
        if op == 'slice':
            a,b = rest
            return self.checked(x[a:b])
        if op == 'flat':
            need(all(type(v) is list for v in x))
            return self.checked([y for v in x for y in v])
        raise Fault()
