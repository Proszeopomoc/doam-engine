#!/usr/bin/env python3
"""Cofactor budget and sparse parameter j=5*p^e, exact certificates.
The general implication uses the already audited Frobenius bound and
the separately archived compiler-trusted lower threshold.
Unfactored residual is retained; no assumption of primality.
"""
from pathlib import Path
from math import gcd,lcm,isqrt,prod
import json

def mul(a,b):
    return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def pw(a,n):
    r=(1,0)
    while n:
        if n&1:r=mul(r,a)
        a=mul(a,a);n//=2
    return r
def conj(a):return (a[0],-a[1])
def recurrence(k,T,N,s0,s1):
    for _ in range(k):
        s0,s1=s1,T*s1-N*s0
    return s0
A=(8,1);B=(-4,7);U=(2,-1);V=(3,2)
assert mul(U,V)==A and tuple(-x for x in mul(U,conj(V)))==B
assert 82*65**2<2**19 and 65**24<2**145
assert 19*50+145*250==37200 and 4+48*250<2**14
assert 37214<37767

# F_-(5) for j=5*p^e, p inert and e odd.
F=4+68*mul(pw(A,4),pw(conj(A),240))[0]+2*mul(mul((4,1),pw(B,4)),pw(conj(B),240))[0]
F2=4+65**4*(recurrence(236,16,65,68,544)+recurrence(236,-8,65,8,-18))
assert F==F2 and F!=0
N=abs(F)
known=[(2,4),(3,1),(2927,1),(835643,1),(1013603,1),(1127461,1)]
assert all(p>1 and all(p%d for d in range(2,isqrt(p)+1)) for p,e in known)
K=prod(p**e for p,e in known);assert N%K==0
R=N//K;assert R*K==N and gcd(R,K)==1
# Exact Fermat witness, if present, is only a compositeness certificate.
witness=next((a for a in range(2,101) if gcd(a,R)==1 and pow(a,R-1,R)!=1),None)
M=lcm(260,7,17)
target=next(r for r in range(M) if r%260==87 and r%7==6 and r%17==16)
periods=[]
for p,e in known:
    if p<=997:continue
    assert gcd(p,M)==1
    r=1;k=0;ok=[]
    while True:
        if r==target:ok.append(k)
        r=r*p%M;k+=1
        if r==1:break
    assert not ok
    periods.append({'p':p,'order_mod_gate':k,'allowed_exponents':ok})
gcds={'U_imag':gcd(N,pw(U,240)[1]),'V_imag':gcd(N,pw(V,240)[1]),
      'R_plus':gcd(N,65**120-1),'R_minus':gcd(N,65**120+1)}
assert gcds=={'U_imag':48,'V_imag':48,'R_plus':48,'R_minus':2}
assert 4+240*N**51<2**37767
assert 4+240*N**52>=2**37767
report={'cofactor_budget':{'hypothesis':'p>997, j=p^e*t at a zero, e>=1',
          'minimum_et':255,'contradiction_if_et_le':250,'index_power_bound_if_et_le':37214,
          'archive_power_floor':37767},
        'sparse_j_equals_5_p_pow_e':{'necessary_p_mod4':3,'necessary_e_odd':True,'minimum_e':53,
        'reflected_F5':str(F),'absolute_F5_digits':len(str(N)),'known_prime_powers':known,
        'unfactored_residual':str(R),'residual_digits':len(str(R)),
        'residual_fermat_compositeness_witness':witness,
        'gate_modulus':M,'gate_residue':target,'excluded_known_large_prime_periods':periods,
        'axis_scale_gcds':gcds,'sparse_branch_closed':False}}
Path('cofactor_sparse_results.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8',newline='\n')
print(json.dumps({'budget_et_min':255,'F_digits':len(str(N)),'min_sparse_e':53,
                  'known_large_primes_excluded':len(periods),'residual_digits':len(str(R)),
                  'residual_compositeness_witness':witness,'gcds':gcds},sort_keys=True))
