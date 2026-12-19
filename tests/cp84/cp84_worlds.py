"""Only the experiment harness sees names, domains and source definitions."""
from math import comb, factorial
from cp83_worlds import TRAIN,EXAM
HISTORY=TRAIN+EXAM


def orbit(a,b,x,y,n):
    for _ in range(n):
        x,y=y,a*y+b*x
    return x


def delayed(n):
    s=[0,1,1]
    while len(s)<=n: s.append(sum(s[-3:]))
    return s[n]


def divisors(n):
    return [j for j in range(1,n+1) if n%j==0]


def partitions(n):
    table=[1]+[0]*n
    for j in range(1,n+1):
        for k in range(j,n+1): table[k]+=table[k-j]
    return table[n]


TRANSFER=[
 ('dynamics','Lucas',lambda n:orbit(1,1,2,1,n)),
 ('dynamics','Pell',lambda n:orbit(2,1,0,1,n)),
 ('dynamics','three lags',delayed),
 ('graphs','ladder tilings',lambda n:orbit(1,1,1,1,n)),
 ('graphs','colored hypercube edges',lambda n:3*n*2**n//2),
 ('geometry','six-dimensional volume',lambda n:(n+1)**6),
 ('geometry','fifth power shell',lambda n:(n+1)**5-n**5),
 ('sets','six-element subsets',lambda n:comb(n,6)),
 ('sets','six-element multisets',lambda n:comb(n+5,6)),
 ('logic','words avoiding triples of ones',lambda n:sum_trib(n)),
 ('logic','four-valued nonconstant words',lambda n:4**(n+1)-4),
 ('counting','Catalan',lambda n:comb(2*n,n)//(n+1)),
 ('counting','partitions',partitions),
 ('counting','derangements',lambda n:sum((-1)**j*(factorial(n)//factorial(j)) for j in range(n+1))),
 ('number theory','squared divisor sum',lambda n:sum(j*j for j in divisors(n+1))),
 ('number theory','proper divisor sum',lambda n:sum(divisors(n+1)[:-1])),
 ('number theory','odd divisor count',lambda n:sum(j%2 for j in divisors(n+1))),
 ('number theory','sum fifth powers',lambda n:sum(j**5 for j in range(n+1))),
 ('dynamics','mixed orbit',lambda n:orbit(3,-2,2,5,n)),
 ('graphs','binary tree levels excluding root',lambda n:2**(n+1)-2)]


def sum_trib(n):
    s=[1,2,4]
    while len(s)<=n: s.append(sum(s[-3:]))
    return s[n]
