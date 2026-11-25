from math import comb, factorial, lcm
exec(open('odd_prime_thresholds.py').read().split("def dmax")[0])
def ok2(p,m,d,E,emin,n0=80):
    if d>vp(factorial(m),p): return False
    for e in range(emin,E+1):
        mod=p**(e+d); ph=p**(e-1)*(p-1)
        def a(n):
            s=sum((-1)**(m-j)*comb(m,j)*pow(j,n,mod) for j in range(m+1))%mod
            return (s//p**d)%(p**e)
        if any(a(n+ph)!=a(n) for n in range(n0,n0+3*ph+3)): return False
    return True
def dm(p,m,E,emin):
    d=0
    while ok2(p,m,d+1,E,emin): d+=1
    return d
import math
def flog(x,p):
    k=0
    while p**(k+1)<=x: k+=1
    return k
M=34
d2=[dm(2,m,7,2) for m in range(1,M+1)]
print('p=2 (k>2 only) v2(m!)-dmax :',[vp(factorial(m),2)-d2[m-1] for m in range(1,M+1)])
print('   floor(log2(m-1))        :',[flog(m-1,2) if m>1 else 0 for m in range(1,M+1)])
d3=[dm(3,m,4,1) for m in range(1,31)]
print('p=3 v3(m!)-dmax            :',[vp(factorial(m),3)-d3[m-1] for m in range(1,31)])
print('   floor(log3(m-1))        :',[flog(m-1,3) if m>1 else 0 for m in range(1,31)])
# Kwong-type check: minimal period of S(n,k) mod p^N for n large
def stirling_col(k,N,mod):
    # S(n,k) mod mod for n=0..N via recurrence
    S=[[0]*(k+1) for _ in range(N+1)]; S[0][0]=1
    for n in range(1,N+1):
        for j in range(1,k+1): S[n][j]=(j*S[n-1][j]+S[n-1][j-1])%mod
    return [S[n][k] for n in range(N+1)]
def minper(seq,start):
    for T in range(1,len(seq)//3):
        if all(seq[n+T]==seq[n] for n in range(start,len(seq)-T)): return T
for p,N in [(3,2),(3,3),(5,2),(2,3),(2,4),(2,5)]:
    mod=p**N; res=[]
    for k in range(2,14):
        col=stirling_col(k,1400,mod); T=minper(col,200)
        pred=(p-1)*p**(N-1+flog(k-1,p))
        res.append(f'{k}:{T}{"" if T==pred else "≠"+str(pred)}')
    print(f'min period S(n,k) mod {p}^{N} vs (p-1)p^(N-1+floor(log_p(k-1))):',' '.join(res))
