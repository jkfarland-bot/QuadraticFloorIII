# For each ell and each character lambda of Q_ell with lambda^2 != 1, find a prime p with Im F_lambda(p) != 0,
# using F_lambda = -2 sum_s lambda(s)(sigma(s)-eps_s) (fibre identity, verified in fib.py).
import cmath, math
from fib import S, adm, isprime, prim_root
for l in (7,11,13,17,19,23,29,31):
    reps=adm(l); g=prim_root(l); lg={}; x=1
    for j in range(l-1): lg[x]=j; x=x*g%l
    M=(l-1)//2; res=[]
    for j in range(1,M):                      # lambda_j = psi_j restricted; lambda^2 = 1 iff 2j = 0 mod M
        if (2*j)%M==0: continue
        first=None
        for p in [q for q in range(3,400) if isprime(q) and q!=l]:
            F=-2*sum(cmath.exp(2j*math.pi*j*lg[s]/(l-1))*(S(l,B,C,p)-(-1)**C) for s,(B,C) in reps.items())
            if abs(F.imag)>1e-6: first=p; break
        res.append(first)
    print("ell=%d: nonreal lambda count %d, first p with Im F != 0:"%(l,len(res)),res)
