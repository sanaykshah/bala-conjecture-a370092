from fractions import Fraction as Fr
from math import comb, factorial
import itertools, random
N=160
# Stirling S(n,m) table
S=[[0]*(N+1) for _ in range(N+1)]; S[0][0]=1
for n in range(1,N+1):
    for m in range(1,n+1): S[n][m]=m*S[n-1][m]+S[n-1][m-1]
def series(num,den,M):  # num/den power series, den[0]=1
    c=[Fr(0)]*M
    for m in range(M):
        t=Fr(num[m]) if m<len(num) else Fr(0)
        for i in range(1,min(m,len(den)-1)+1): t-=den[i]*c[m-i]
        c[m]=t
    return c
def seq(num,den):
    c=series(num,den,N+1)
    return [sum(c[m]*factorial(m)*S[n][m] for m in range(n+1)) for n in range(N)]
def v(x,p):
    x=Fr(x)
    if x==0: return 99
    a,b,k=x.numerator,x.denominator,0
    while a%p==0: a//=p;k+=1
    while b%p==0: b//=p;k-=1
    return k
def theta(num,den,p):
    c=series(num,den,N+1); return min(Fr(v(c[m],p),m) for m in range(1,N+1) if c[m]!=0)
def period(a,k):
    r=[int(x)%k for x in a]
    for T in range(1,70):
        if all(r[n+T]==r[n] for n in range(70,len(r)-T)): return T
    return None
def report(name,num,den,p=2,E=7):
    a=seq(num,den)
    integral=all(Fr(x).denominator==1 for x in a)
    th=theta(num,den,p)
    pers=[period(a,p**e) if integral else None for e in range(1,E+1)]
    print(f'{name:38s} p={p} min v(c_m)/m={str(th):6s} integer={integral} periods mod p^e:',pers)
h=Fr(1,2)
report('A370092 (1+y)/(1-y^2-y^3/2)',[1,1],[1,0,-1,-h])
report('1/(1-y^2/2)',[1],[1,0,-h])
report('1/(1-y^3/2)',[1],[1,0,0,-h])
report('1/(1-y^4/2)',[1],[1,0,0,0,-h])
report('1/(1-y^4/4)',[1],[1,0,0,0,-Fr(1,4)])
report('1/(1-y^6/4)',[1],[1,0,0,0,0,0,-Fr(1,4)])
report('1/(1-y^3/4)',[1],[1,0,0,-Fr(1,4)])
report('1/(1-y-y^2/2)',[1],[1,-1,-h])
report('1/(1-y^2/4)',[1],[1,0,-Fr(1,4)])
report('integral control 1/(1-y)',[1],[1,-1])
report('p=3: 1/(1-y^3/3)',[1],[1,0,0,-Fr(1,3)],p=3,E=5)
report('p=3: 1/(1-y^6/3)',[1],[1,0,0,0,0,0,-Fr(1,3)],p=3,E=5)
print('--- siblings ---')
# A370456: e.g.f. 2e^{2x}/Q(e^x) = (1+y)^2/(1-y^2-y^3/2); A370163: 2(1+e^x)/Q = (2+y)/(1-y^2-y^3/2)
report('A370456 (1+y)^2/(1-y^2-y^3/2)',[1,2,1],[1,0,-1,-h])
report('A370163 (2+y)/(1-y^2-y^3/2)',[2,1],[1,0,-1,-h])
from sympy import totient
for name,num in [('A370456',[1,2,1]),('A370163',[2,1])]:
    a=seq(num,[1,0,-1,-h]); print(name,[int(x) for x in a[:8]], 'phi-check k=3..40:', all((totient(k)%period(a,k)==0) for k in range(3,41)))
