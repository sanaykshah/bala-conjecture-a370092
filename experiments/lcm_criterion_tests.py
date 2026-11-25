from math import comb, factorial, lcm
from fractions import Fraction as Fr
import random
from sympy import totient, primerange
def vp(x,p):
    v=0
    while x%p==0: x//=p; v+=1
    return v
def Lam(m):
    if m<=3: return 1
    if m==4: return 3
    return lcm(*range(1,m))
# (a) linear odd-p theorem: v_p(m!) - (ceil(m/(2p-1))-1) >= floor(log_p(m-1)) for all m
def flog(x,p):
    k=0
    while p**(k+1)<=x: k+=1
    return k
for p in [3,5,7,11,13]:
    bad=[m for m in range(2,3000) if vp(factorial(m),p)-((m+2*p-2)//(2*p-1)-1) < flog(m-1,p)]
    print(f'p={p}: linear bound v_p(c_m) > -m/(2p-1) implies lcm criterion for m<3000:', not bad, bad[:5])
print('p=2: 2/5 bound implies lcm criterion for m<3000:',
      all(vp(factorial(m),2)-((2*m-1)//5) >= (flog(m-1,2) if m>=5 else 0) for m in range(1,3000)))
# (b) random G satisfying the lcm criterion exactly at the edge: c_m = Lam(m)/m! * random int
random.seed(1)
N=170
def seq_from_b(b):   # a(n)=sum b_m S(n,m) with b_m=c_m m! (integers), via surj/m! ... use Stirling table
    S=[[0]*(N+1) for _ in range(N+1)]; S[0][0]=1
    for n in range(1,N+1):
        for m in range(1,n+1): S[n][m]=m*S[n-1][m]+S[n-1][m-1]
    return [sum(b[m]*S[n][m] for m in range(min(n,len(b)-1)+1)) for n in range(N)]
def period(a,k,start=90):
    r=[x%k for x in a]
    for T in range(1,40):
        if all(r[n+T]==r[n] for n in range(start,len(r)-T)): return T
    return None
fails=0
for trial in range(12):
    M=random.randint(6,30)
    b=[Lam(m)*random.randint(-5,5) for m in range(M+1)]   # c_m = b_m/m! has the max allowed denominators
    a=seq_from_b(b)
    for k in range(3,40):
        T=period(a,k)
        if T is None or totient(k)%T: fails+=1; print('FAIL',trial,k,T)
print('random lcm-edge G: failures =',fails)
# (c) one step beyond the edge at a single (m,p) breaks it
for (m,p) in [(5,2),(9,2),(5,3),(10,3),(9,5),(13,7),(4,3),(3,3)]:
    b=[0]*(m+1); b[m]=Fr(Lam(m),p)
    a=[x for x in seq_from_b(b)]
    integral=all(Fr(x).denominator==1 for x in a)
    ks=[k for k in range(3,40) if integral and (period([int(x) for x in a],k) is None or totient(k)%period([int(x) for x in a],k))]
    print(f'beyond edge m={m}, extra 1/{p}: integral={integral}, violating k:',ks[:6])
