"""Deterministic observation generators. The learner sees rows only."""
import random
from itertools import combinations, product
from math import gcd


def grid(x,y):
    return len(list(product(range(x),range(y))))


def cross(x,y):
    a=set(range(x))
    b=set(range(x,x+y))
    return len({(i,j) for i in a for j in b})


def walk(n,start,step):
    for _ in range(n):
        start+=step
    return start


def triangle(n):
    return sum(range(1,n+1))


def boundary(x,y):
    cells=set(product(range(x),range(y)))
    return sum((i+u,j+v) not in cells for i,j in cells
               for u,v in ((0,1),(1,0),(-1,0),(0,-1)))


def rectangle_edges(x,y):
    return sum(i+1<x or False for i in range(x) for j in range(y))+sum(
        j+1<y for i in range(x) for j in range(y))


def truth(x,y):
    return len({(i,j) for i in range(x) for j in range(y) if i==0 or j==0})


WAVES=[
 [('sets','union',lambda x,y:len(set(range(x))|set(range(x,x+y)))),
  ('geometry','square',lambda x,y:grid(x,x)),
  ('graphs','bipartite',cross),
  ('logic','or',truth)],
 [('dynamics','advance',lambda x,y:walk(x,y,1)),
  ('counting','ordered',lambda x,y:len([(i,j) for i in range(x) for j in range(x) if i!=j])),
  ('geometry','strip',lambda x,y:grid(x,y+1)),
  ('sets','two copies',lambda x,y:len(list(product([0,1],range(x)))))],
 [('graphs','clique',lambda x,y:len(list(combinations(range(x),2)))),
  ('dynamics','drift',lambda x,y:walk(x,x,y)),
  ('number theory','multiples',lambda x,y:sum(i for i in range(1,2*x+1) if i%2==0)),
  ('geometry','border',boundary)],
 [('sets','cartesian layers',lambda x,y:grid(x,y+2)),
  ('geometry','box',lambda x,y:grid(x,x)*y),
  ('logic','exclusive',lambda x,y:sum((i==0)!=(j==0) for i in range(x) for j in range(y))),
  ('graphs','grid edges',rectangle_edges)],
 [('dynamics','double drift',lambda x,y:walk(x,2*x,2*y)),
  ('counting','ordered triples',lambda x,y:6*len(list(combinations(range(x),3)))),
  ('number theory','coprime count',lambda x,y:sum(gcd(i,x)==1 for i in range(1,x+1))),
  ('graphs','two cliques',lambda x,y:2*len(list(combinations(range(x),2))))],
]
# Reference families. Values generated locally from definitions at positive n.
EXTERNAL=[
 ('A000217',triangle),('A000290',lambda n:grid(n,n)),
 ('A000292',lambda n:sum(triangle(k) for k in range(1,n+1))),
 ('A000326',lambda n:sum(3*k-2 for k in range(1,n+1))),
 ('A000384',lambda n:sum(4*k-3 for k in range(1,n+1)))]
MODES=['frozen','passive','supplied','once','fifo','full']


def generate(seed,shuffle=False):
    rng=random.Random(seed)
    batch=[]
    pairs=list(product(range(3,16),range(3,16)))
    rng.shuffle(pairs)
    unseen=list(product(range(17,29),range(17,29)))
    rng.shuffle(unseen)
    for wave in WAVES:
        group=[]
        for domain,name,fn in wave:
            train=[(x,y,fn(x,y)) for x,y in [pairs.pop() for _ in range(6)]]
            test=[(x,y,fn(x,y)) for x,y in [unseen.pop() for _ in range(4)]]
            group.append(dict(domain=domain,name=name,train=train,test=test))
        batch.append(group)
    if shuffle:
        pool=sum(batch,[])
        rng.shuffle(pool)
        batch=[pool[i:i+4] for i in range(0,len(pool),4)]
    refs=[dict(domain='OEIS',name=name,train=[(x,fn(x)) for x in range(2,8)],
               test=[(x,fn(x)) for x in (11,17,23,32)]) for name,fn in EXTERNAL]
    return dict(waves=batch,refs=refs)
