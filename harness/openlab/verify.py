"""Second calculation of all scored references, independent of PSolver."""
from pathlib import Path
import json
import re
import sys


def reference(q):
    term = q['mission']['term']
    f = q['family']
    n = int(re.search(r'integers\([01],(\d+)\)',term)[1])
    def read(pattern):
        return int(re.search(pattern,term)[1])
    xs = range(1,n+1)
    if f=='intervals':
        k = read(r',(\d+)\*\(')
        return sum(k*(n+1-i)*i*(i-1) for i in xs)
    if f=='ripple':
        k = read(r'%(\d+)')
        return sum((i%k)**2 for i in xs)
    if f=='packages':
        k = read(r',(\d+)\*i')
        return min(k*i-n for i in xs if k*i>=n)
    if f=='divisors':
        return sum(n//i for i in xs)
    if f=='saturation':
        k = read(r'<(\d+)')
        return sum(1 if i*i<k*k*k*k else 2 for i in xs)
    if f=='middle':
        return sum(3*i//4-i//2 for i in xs)
    if f=='mirror':
        a = read(r'abs\((\d+)')
        return sum(abs(a*(2*i-n)) for i in xs)
    if f=='moments':
        b = read(r'i\+(\d+)')
        k = read(r'%(\d+)')
        return sum(i*(i+b) for i in xs if i%k==0)
    if f=='wedge':
        return sum(min(i,n-i)+1 for i in range(n+1))
    if f=='peak':
        b = read(r'j\+(\d+)')
        return max((n-j)*(j+b) for j in range(n+1))
    if f=='alternating':
        k = read(r'x\+(\d+)')
        return sum((-1)**i*i*(i+k) for i in xs)
    if f=='squarefront':
        a = read(r'<=(\d+)')
        return sum(i*i<=a*n for i in range(n+1))
    if f=='delayed':
        k = read(r'>(\d+)')
        return sum(max(i-k,0) for i in xs)
    if f=='intercepts':
        a,b = map(int,re.findall(r'(\d+)\*x',term))
        return sum(max(0,(n-a*x)//b+1) for x in range(n+1))
    if f=='clocks':
        a,b = map(int,re.findall(r'%(\d+)',term))
        return sum(i%a==0 and (i//a)%b==0 for i in xs)
    if f=='walks':
        from functools import lru_cache
        length = read(r'\),(\d+)\)')
        @lru_cache(None)
        def count(x,left):
            if not 0<=x<=n:
                return 0
            if not left:
                return 1
            return count(x-1,left-1)+count(x+1,left-1)
        return sum(count(x,length-1) for x in range(n+1))
    raise ValueError(f)


if __name__=='__main__':
    for path in sys.argv[1:]:
        cases = json.loads(Path(path).read_text())
        for q in cases:
            assert reference(q)==q['reference'],q
        print(path,len(cases),'verified')
