"""Independent exact references. No PSolver imports."""
from math import comb, gcd, factorial, prod, isqrt
from itertools import permutations, combinations
from collections import Counter
from functools import cache

def descents():
    # Inclusion-exclusion on allowed cuts into increasing blocks.
    n=23
    desc=list(range(3,n,3))
    out=0
    for k in range(len(desc)+1):
        for cuts in combinations(desc,k):
            ends=(0,)+cuts+(n,)
            out+=(-1)**(len(desc)-k)*(factorial(n)//prod(factorial(b-a) for a,b in zip(ends,ends[1:])))
    return out

def arches():
    # Match the first point, divide the remaining intervals. Adjacent pairs are Dyck peaks.
    @cache
    def count(n,k):
        if not n: return int(k==0)
        if k<=0 or k>n: return 0
        return count(n-1,k-1)+sum(count(i,h)*count(n-i-1,k-h) for i in range(1,n) for h in range(1,k+1))
    val=count(16,6)
    assert val==comb(16,6)*comb(16,5)//16
    return val

def queens():
    N=12
    full=(1<<N)-1
    def choose(i,cols,left,right):
        if i==N:return 1
        allowed=full & ~(cols|left|right|(1<<i)|(1<<(N-1-i)))
        total=0
        while allowed:
            b=allowed&-allowed
            allowed-=b
            total+=choose(i+1,cols|b,(left|b)<<1,(right|b)>>1)
        return total
    return choose(0,0,0,0)

def progression():
    # Adding an element forbids every third point completing a pair.
    n=35
    ban=[[0]*n for _ in range(n)]
    for i in range(n):
        for d in range(1,(n-i+1)//2):
            for a,b,c in permutations([i,i+d,i+2*d]):ban[a][b]|=1<<c
    best=()
    def dfs(chosen,available):
        nonlocal best
        if len(chosen)>len(best): best=chosen
        while len(chosen)+available.bit_count()>len(best):
            bit=available&-available
            i=bit.bit_length()-1
            available-=bit
            nxt=available
            for j in chosen: nxt&=~ban[i][j]
            dfs(chosen+(i,),nxt)
    dfs((3,16),((1<<n)-1)&~((1<<3)|(1<<16)|ban[3][16]))
    assert not any(i+k==2*j for i,j,k in combinations(sorted(best),3))
    return len(best)

def weighted():
    @cache
    def value(i,mask):
        if i>64:return 0
        shift=(mask*2)%32
        leave=value(i+1,shift)
        if mask&16 or mask&3==3:return leave
        return max(leave,(i*i+3*i+1)%17+value(i+1,shift+1))
    return value(1,0)

def parts():
    # Remove 1,3,...,17. The rest is a partition into at most nine parts.
    p=[1]+[0]*90
    for i in range(1,10):
        for j in range(i,len(p)):p[j]+=p[j-i]
    return p[-1]

def visible():
    return sum(gcd(x,y)==1 for x in range(1,15341//7+1) for y in range(1,(15341-7*x)//11+1))

def floors():
    period=113*79
    q,r=divmod(123456789,period)
    out=0
    for i in range(1,period+1):
        a,b=(7*i+3)//113,(5*i+11)//79
        u,v=7*79,5*113
        t=q+(i<=r)
        out+=a*b*t+(a*v+b*u)*(t*(t-1)//2)+u*v*(t*(t-1)*(2*t-1)//6)
    return out

def domino():
    @cache
    def count(mask):
        if not mask:return 1
        bit=mask&-mask
        i=bit.bit_length()-1
        return sum(count(mask^bit^(1<<j)) for j in (i+1,i+14)
                   if (j==i+14 or i%14<13) and mask&(1<<j))
    return count(((1<<56)-1)^1^(1<<42))

def parking():
    @cache
    def f(i,left,target):
        if left==0:return int(target==0)
        if i>13 or target<i*left or target>13*left:return 0
        return sum(comb(left,k)*f(i+1,left-k,target-k*i) for k in range(max(0,left+i-13),left+1))
    return f(1,13,70)

def squares():
    bound=256
    while True:
        ways=Counter()
        for b in range(2,isqrt(bound)+1):
            for a in range(1,min(b-1,isqrt(bound-b*b))+1): ways[a*a+b*b]+=1
        answers=[n for n,k in ways.items() if k==8]
        if answers:return min(answers)
        bound*=2

def necklaces():
    # Average over rotations. Mark a zero, distribute at most two ones in each gap.
    total=0
    for r in range(28):
        n=gcd(28,r)
        repeats=28//n
        if 12%repeats:continue
        k=12//repeats
        z=n-k
        coeff=sum(comb(z,j)*comb(z-j,k-2*j) for j in range(k//2+1))
        assert n*coeff%z==0
        total+=n*coeff//z
    assert total%28==0
    return total//28


def answers():
    jobs = [descents, arches, queens, progression, weighted, parts, visible, floors,
            domino, parking, squares, necklaces]
    return {key: f() for key, f in zip('04 05 06 07 08 09 10 12 13 14 15 16'.split(), jobs)}
