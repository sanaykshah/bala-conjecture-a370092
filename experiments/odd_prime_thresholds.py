from math import comb, factorial
def vp(x,p):
    if x==0: return 99
    v=0
    while x%p==0: x//=p; v+=1
    return v
def ok(p,m,d,E,n0=80):
    # G = y^m / p^d ; a(n) = surj(n,m)/p^d ; check mod p^e period | phi(p^e) for e=1..E
    if d>vp(factorial(m),p): return False      # integrality
    for e in range(1,E+1):
        mod=p**(e+d); ph=p**(e-1)*(p-1)
        def a(n): 
            s=sum((-1)**(m-j)*comb(m,j)*pow(j,n,mod) for j in range(m+1))%mod
            return (s//p**d)%(p**e)
        for n in range(n0, n0+3*ph+3):
            if a(n+ph)!=a(n): return False
    return True
def dmax(p,m,E):
    d=0
    while ok(p,m,d+1,E): d+=1
    return d
for p,E,M in [(2,6,26),(3,4,22),(5,3,22),(7,3,22)]:
    row=[dmax(p,m,E) for m in range(1,M+1)]
    print(f'p={p}: dmax(m) for m=1..{M}:',row)
    print(f'      v_p(m!)              :',[vp(factorial(m),p) for m in range(1,M+1)])
    if p==2: print('      formula ceil(2m/5)-1 :',[(2*m-1)//5 for m in range(1,M+1)])
