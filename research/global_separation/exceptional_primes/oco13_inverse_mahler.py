import json
from pathlib import Path
P=13
H=80
N=64
I=5
M=P
for h in range(1,H):
    I += M*((-(I*I+1)//M)*pow(2*I,-1,P)%P)
    M *= P
    assert (I*I+1)%M==0
A=(2+I)*(3-2*I)%M
B=(2-I)*(3-2*I)%M
c=34*pow(A,4,M)%M
d=(4+I)*pow(B,4,M)%M
x=pow(A,48,M); y=pow(B,48,M)
def F(j,q):
    return (4+48*j+c*pow(x,j,q)+d*pow(y,j,q))%q
def inv(t):
    j=(t-F(0,P))*pow(48,-1,P)%P
    q=P
    for h in range(1,H):
        Q=q*P
        j+=q*((((t-F(j,Q))%Q)//q)*pow(48,-1,P)%P)
        q=Q
    assert F(j,M)==t%M
    return j
def val(z):
    z%=M
    if not z:return H
    v=0
    while z%P==0:v+=1;z//=P
    return v
r=[inv(t) for t in range(N+1)]
rows=[]
for m in range(N+1):
    v=val(r[0]); rows.append({'m':m,'valuation_capped_at_H':v,'unit_mod13':r[0]//P**v%P if v<H else None})
    r=[(b-a)%M for a,b in zip(r,r[1:])]
result={'precision':H,'inverse_differences':rows,'all_inverse_values_verified':True,'scope':'finite experiment; no bound on zero blocks of tau13 or gamma13'}
Path('exceptional_primes/oco13_inverse_mahler.json').write_text(json.dumps(result,indent=2)+'\n')
print([(r['m'],r['valuation_capped_at_H']) for r in rows])
