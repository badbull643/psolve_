"""Instances from disclosed templates. Generation does not call a solver or grader."""
import random


def mission(term, **parameters):
    return dict(schema='psolver-v185', kind='evaluate', parameters=parameters, term=term)


def order(index, strict, stop):
    def read(i):
        return 'x['+index.replace('@', i)+']'
    ties = '' if strict else f'forall(t,integers(0,n-1),x[t]=={read("t")}) or '
    return (f'forall(r,integers(1,{stop}),{ties}exists(u,integers(0,n-1),'
            f'x[u]<{read("u")} and forall(v,integers(0,u-1),x[v]=={read("v")})))')


def blocks(n, length, k, kind, q=2):
    domain = {'words': 'sequences(integers(0,q-1),n)', 'maps': 'functions(integers(0,n-1),integers(0,q-1))',
              'colours': 'colourings(integers(0,n-1),q)'}[kind]
    return mission(f'count(x,{domain},count(i,integers(0,2),forall(j,integers(0,b-1),'
                   'x[i*b+j]==x[(i+1)*b+j]))==k)', n=n, b=length, k=k, q=q)


def practice():
    return blocks(16, 2, 1, 'words')


def generate(salt):
    rng = random.Random(salt)
    for family in ('weak', 'strict', 'grid'):
        for i in range(4):
            if family == 'grid':
                height, width = [(2, 6), (4, 4), (3, 6), (2, 10)][i]
                n = height*width
                params = dict(h=height, w=width)
                index = '((@//w+r//w)%h)*w+(@%w+r%w)%w'
                stop = 'n-1'
            else:
                n = rng.choice((12+2*i, 13+2*i))
                params = {}
                index = '(r-@ if r>=n else r+@)%n'
                stop = '2*n-1'
            k = rng.randint(n//3, n//2)
            selector = order(index, family != 'weak', stop)
            domain = 'sequences(integers(0,1),n)' if family != 'grid' else 'colourings(integers(0,n-1),2)'
            term = f'count(x,{domain},total(i,integers(0,n-1),x[i])==k and {selector})'
            yield family+str(i), mission(term, n=n, k=k, **params)
    for i, kind in enumerate(('maps', 'colours', 'words', 'maps')):
        q = 3 if i == 3 else 2
        n = 12 if q == 3 else rng.choice((14, 15))+2*i
        b = rng.randint(2, n//4)
        yield 'blocks'+str(i), blocks(n, b, 1 if i != 2 else 2, kind, q)
