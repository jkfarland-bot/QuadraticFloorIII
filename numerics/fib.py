# B3 checks: (1) fibre identity of Paper III Cor. fibres at A = ell for ell in {7,11,13,17,19,23} against Bernoulli
# numbers of explicitly built characters; (2) the explicit ell = 7 formulas.
import cmath, math
def isprime(n): return n>1 and all(n%q for q in range(2,int(n**.5)+1))
def leg(a,p): r=pow(a%p,(p-1)//2,p); return 0 if r==0 else (1 if r==1 else -1)
def S(A,B,C,p): return sum((-1)**((A*n*n+B*n+C)//p) for n in range(p))
def chi_m4(x): return 0 if x%2==0 else (1 if x%4==1 else -1)
def kappa(p):
    if p%4==1: return lambda x: 0 if x%2==0 else (1 if x%8 in (1,3) else -1)   # chi_{-8}
    return lambda x: 0 if x%2==0 else (1 if x%8 in (1,7) else -1)              # chi_8
def eta(p):
    k=kappa(p); return lambda x: 0 if x%2==0 else k(x)*leg(x,p)
def prim_root(l): return next(g for g in range(2,l) if all(pow(g,(l-1)//q,l)!=1 for q in range(2,l) if (l-1)%q==0 and isprime(q)))
def chars(l):
    g=prim_root(l); lg={}; x=1
    for j in range(l-1): lg[x]=j; x=x*g%l
    return [ (j, (lambda j: (lambda a: 0 if a%l==0 else cmath.exp(2j*math.pi*j*lg[a%l]/(l-1))))(j)) for j in range(l-1)], g
def Bq(th,q): return sum(x*th(x) for x in range(1,q+1))/q
def adm(l):
    Ql=sorted({b*b%l for b in range(1,l)}); reps={}
    for s in Ql:
        B=next(b for b in range(1,4*l,2) if b%l and b*b%l==s); C=(B*B-1)//(4*l); reps[s]=(B,C)
    return reps
worst=0; n=0
for l in (7,11,13,17,19,23):
    cs,g=chars(l); reps=adm(l); M=(l-1)//2
    for p in [q for q in range(3,90) if isprime(q) and q!=l]:
        et=eta(p); q8=8*l*p
        sig={s:S(l,B,C,p)-(-1)**C for s,(B,C) in reps.items()}
        for j in range(M):
            psi0=cs[j][1]
            lhs=sum(psi0(s)*sig[s] for s in sig)
            rhs=0
            for jj in (j,j+M):
                psi=cs[jj][1]; d=jj%2   # psi(-1)=(-1)^jj
                th=(lambda psi,d: (lambda x: et(x)*(chi_m4(x) if d else (1 if x%2 else 0))*psi(x)))(psi,d)
                rhs+=Bq(th,q8)
            rhs*=-0.5
            worst=max(worst,abs(lhs-rhs)); n+=1
print("fibre identity: %d cases, max error %.2e"%(n,worst))
# ell = 7 explicit: omega(2) = zeta3 ; theta1 = chi_{-8p} omega, theta2 = chi_{-56p} omega = eta*chi_{-4}*chi_7*omega
z=cmath.exp(2j*math.pi/3)
def h_from_B(th,q): return -Bq(th,q).real
rows=[]
for p in [q for q in range(3,200) if isprime(q) and q!=7]:
    et=eta(p); q8=56*p
    g7=3; lg7={}; x=1
    for j in range(6): lg7[x]=j; x=x*3%7
    om=lambda a: 0 if a%7==0 else z**(2*lg7[a%7]) if False else (z**((lg7[a%7]*2)%3))  # 3->z^2, 2=3^2->z^4=z
    assert abs(om(2)-z)<1e-12
    chi7=lambda a: leg(a,7)
    F=Bq(lambda x: et(x)*om(x),q8)+Bq(lambda x: et(x)*chi_m4(x)*chi7(x)*om(x),q8)
    T1,T2,T4=S(7,1,0,p)-1,S(7,3,0,p)-1,S(7,5,0,p)-1
    h8=-Bq(et,8*p).real; h56=-Bq(lambda x: et(x)*chi_m4(x)*chi7(x),q8).real
    ok1=abs((T1+T2+T4)-0.5*((1+leg(p,7))*h8+h56))<1e-8
    ok2=abs(F-(-(2*T1-T2-T4)-1j*math.sqrt(3)*(T2-T4)))<1e-8
    rows.append((p,ok1,ok2,round(F.real,6),round(F.imag/math.sqrt(3),6),T1+1,T2+1,T4+1,round(h8),round(h56)))
print("ell=7 explicit formulas hold:",all(r[1] and r[2] for r in rows),"on",len(rows),"primes")
for r in rows[:10]: print(r)
