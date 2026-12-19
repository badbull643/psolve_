"""V178 generic compositions of a syntax-production budget. No mathematical domains or semantics."""
def comps(n,k):
    if k==0:
        if n==0:yield ()
    elif k==1:yield (n,)
    else:
        for i in range(n+1):
            for x in comps(n-i,k-1):yield (i,*x)

