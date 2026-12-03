# Non-elimination at ell = 7: neither coordinate a = Re F, b = Im F/sqrt3 of the cubic fibre sum is
# alpha + beta p + sum_d gamma_d h_d(p) with coefficients depending only on p mod 56 (rows: first 20 primes p = 1 mod 56).
import subprocess
from fractions import Fraction
from math import isqrt
DS=[1,2,3,5,6,7,10,11,13,14,15,17,19,21,22,23,26]
def isprime(n): return n>1 and all(n%q for q in range(2,isqrt(n)+1))
def sqfree(n): return all(n%(q*q) for q in range(2,isqrt(n)+1))
def fund(m): return -m if (-m)%4==1 else -4*m
def S(A,B,C,p): return sum((-1)**((A*n*n+B*n+C)//p) for n in range(p))
def det(M):
    M=[[Fraction(x) for x in r] for r in M]; n=len(M); d=Fraction(1)
    for i in range(n):
        pv=next((r for r in range(i,n) if M[r][i]!=0),None)
        if pv is None: return 0
        if pv!=i: M[i],M[pv]=M[pv],M[i]; d=-d
        d*=M[i][i]
        for r in range(i+1,n):
            f=M[r][i]/M[i][i]
            if f: M[r]=[x-f*y for x,y in zip(M[r],M[i])]
    return d
ps=[p for p in range(57,100000,56) if isprime(p) and all(sqfree(d*p) for d in DS)][:20]
Ds=[str(fund(d*p)) for p in ps for d in DS]
H=list(map(int,subprocess.run(["./hcl"]+Ds,capture_output=True,text=True).stdout.split()))
hrows=[H[17*i:17*i+17] for i in range(20)]
A=[];Bc=[]
for p in ps:
    T1,T2,T4=S(7,1,0,p)-1,S(7,3,0,p)-1,S(7,5,0,p)-1
    A.append(-(2*T1-T2-T4)); Bc.append(T4-T2)
for name,col in (("a = Re F",A),("b = Im F/sqrt3",Bc)):
    M=[[1,p]+hr+[x] for p,hr,x in zip(ps,hrows,col)]
    print(name,": primes",ps[0],"..",ps[-1],"det =",det(M))
