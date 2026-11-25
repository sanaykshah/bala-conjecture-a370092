# Key Lemma: for all m>=1, n>=0:  v2(L_m(n)) >= 1 + floor(m/3),
#   L_m(n) = sum_{odd j<=m} (-1)^(m-j) C(m,j) j^n log_2(j)   (2-adic log)
from math import comb, floor, log2
def s2(x): return bin(x).count('1')
def v2int(x):
    if x==0: return 10**9
    v=0
    while x%2==0: x//=2; v+=1
    return v
def vfact(l): return l-s2(l)
# (A) analytic bound B(m) = min_l [ l - floor(log2 l) + v2(l!) + max(0, m-1-2l) ]
def B(m): return min(l-(l.bit_length()-1)+vfact(l)+max(0,m-1-2*l) for l in range(1,m+200))
bad=[m for m in range(1,2001) if B(m) < 1+m//3]
print('analytic bound fails only for m in', bad)
# for m beyond 2000: B(m) >= m-2-2*log2(m) and that exceeds 1+m/3 once m>=40; check claim
print('tail inequality ok for m>=40..10^6:', all(m-2-2*log2(m) >= 1+m/3 for m in range(40,10**6)))
# sanity: B(m) >= m-2-2log2(m) on a range
print('B(m)>=m-2-2log2 m on 1..2000:', all(B(m)>=m-2-2*log2(m) for m in range(1,2001)))
# (B) exact check for the finitely many failing m: L_m(n) mod 2^K depends only on n mod 2^max(K-2,1)
def log2adic(j,P):
    # log of odd j, mod 2^P, via log(1+2u)=sum (-1)^(k+1)(2u)^k/k ; returns integer mod 2^P
    u=(j-1)//2; mod=2**P; tot=0; k=1
    while k - (k.bit_length()-1) <= P+5 or k<5:
        num=(2*u)**k; vk=v2int(k); odd=k>>vk
        term=(num>>vk)*pow(odd,-1,mod)   # 2^k u^k / k, exact since vk<=k
        tot+= term if k%2 else -term
        k+=1
        if k>4*P+40: break
    return tot%mod
allok=True
for m in bad+[1,2]:
    K=1+m//3; P=K+2; mod=2**P; per=2**max(K-2,1)
    logs={j:log2adic(j,P) for j in range(1,m+1,2)}
    worst=10**9
    for n in range(per):
        L=sum((-1)**(m-j)*comb(m,j)*pow(j,n,mod)*logs[j] for j in range(1,m+1,2))%mod
        worst=min(worst, v2int(L) if L else P)
    ok=worst>=K; allok&=ok
    print(f'm={m:2d} need v2>={K}  min over n: {worst if worst<P else ">="+str(P)}  {"OK" if ok else "FAIL"}')
print('ALL OK' if allok else 'SOMETHING FAILS')
