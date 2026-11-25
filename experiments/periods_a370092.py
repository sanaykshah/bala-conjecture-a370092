from math import comb
N=700
a=[1]
for n in range(1,N):
    s=sum((1-(-1)**j-(-2)**j)*comb(n,j)*a[n-j] for j in range(1,n+1))
    assert s%2==0
    a.append((-1)**n + s//2)
print(a[:10])
from sympy import totient
def evper(seq,k,start_max=200):
    r=[x%k for x in seq]
    for T in range(1,200):
        # find smallest start s with r[n+T]==r[n] for all n>=s
        s=None
        for st in range(0,start_max):
            if all(r[n+T]==r[n] for n in range(st,len(r)-T)): s=st;break
        if s is not None: return T,s
    return None
for k in [3,4,5,6,7,8,9,10,12,16,25,27,32,64,128,256,512,1024,81,49,11,13]:
    T,s=evper(a,k); print(k,'period',T,'starts',s,'phi',totient(k),'divides' if totient(k)%T==0 else 'NO')
