"""Only the harness has access to these constructors."""
from math import comb, factorial
from cp82_worlds import EXTERNAL


def fibonacci(n):
    x,y=0,1
    for _ in range(n):
        x,y=y,x+y
    return x


TRAIN=[
 ('graphs','clique',lambda n:comb(n,2)),
 ('sets','subsets',lambda n:2**n),
 ('logic','ternary strings',lambda n:3**n),
 ('counting','permutations',factorial),
 ('geometry','square lattice',lambda n:(n+1)**2),
 ('dynamics','doubling with immigration',lambda n:2**(n+1)-1),
 ('counting','triples',lambda n:comb(n,3)),
 ('number theory','sum squares',lambda n:sum(i*i for i in range(n+1))),
 ('graphs','triangles with coloring',lambda n:3*comb(n,3)),
 ('geometry','cube lattice',lambda n:(n+1)**3),
 ('logic','nonempty truth sets',lambda n:2**n-1),
 ('graphs','labeled graphs',lambda n:2**comb(n,2)),
 ('counting','four choices',lambda n:comb(n,4)),
 ('geometry','hypercube volume',lambda n:n**4),
 ('dynamics','cumulative ternary',lambda n:sum(3**i for i in range(n))),
 ('number theory','sum cubes',lambda n:sum(i**3 for i in range(n+1))),
 ('graphs','five cliques',lambda n:comb(n,5)),
 ('sets','five colors excluding one word',lambda n:5**n-1),
 ('logic','even parity words of length n+1 plus marker',lambda n:2**n+1),
 ('number theory','divisor count',lambda n:sum((n+1)%k==0 for k in range(1,n+2)))]
EXAM=[
 ('graphs','ordered triangles',lambda n:6*comb(n,3)),
 ('geometry','offset fourth power',lambda n:(n+2)**4),
 ('sets','five element multisets',lambda n:comb(n+4,5)),
 ('logic','nonconstant ternary outputs on n+1 sites',lambda n:3**(n+1)-3),
 ('counting','shifted permutations',lambda n:factorial(n+2)),
 ('number theory','sum fourth powers',lambda n:sum(i**4 for i in range(n+1))),
 ('dynamics','affine orbit',lambda n:4*5**n+3),
 ('dynamics','Fibonacci',fibonacci),
 ('number theory','divisor sum',lambda n:sum(k for k in range(1,n+2) if (n+1)%k==0)),
 ('graphs','hypercube edges',lambda n:(n*2**n)//2),
 ('counting','edge tricolorings',lambda n:3**comb(n,2)),
 ('geometry','cube shell',lambda n:(n+3)**3-(n+2)**3)]
EXAM.extend(('reference',name,lambda n,f=f:f(n+1)) for name,f in EXTERNAL)
