import json,math
from pathlib import Path
P=Path('exceptional_primes')
a=json.loads((P/'forced_orbit_phase.json').read_text())
b=json.loads((P/'joint65_support_jump.json').read_text())
R,L=int(a['R'],16),int(a['L'],16)
r,l=int(b['r'],16),int(b['L'],16)
assert R%l==r and L%l==0 and 0<R<L and R>=2**149450
def tr(t,u,v,n,m):
    x,y=1,0
    for bit in bin(n)[2:]:
        x,y=(x*x-65*y*y)%m,(2*x*y+t*y*y)%m
        if bit=='1':x,y=-65*y%m,(x+t*y)%m
    return (x*u+y*v)%m
def C(n,m):return tr(16,68,544,n,m)+tr(-8,8,-46,n,m)
D=l
for p,m,_,_ in a['steps']:
    assert all(p%q for q in range(2,math.isqrt(p)+1)) and p>13
    assert D%m and D%(m//p)==0 and (D*p)%m==0
    T=(p*p-1)*(m//p)
    assert D%T==0 and (R+C(R%T,m))%m==0
    D*=p
assert D==L
for x in a['rows']:
    p=x['p'];T=x['T']
    assert l%(48*T)==0 and (r-4)//48%T==x['forced_phase']
    assert L%(48*T)==0 and L%p==0
    assert (R-4)//48%T==x['forced_phase'] and (R-4)//48%p==x['j_mod_p']!=0
    assert (4+C(4+48*x['forced_phase'],p))%p==x['correction']!=0
    for y in x['archived']:assert (4+C(4+48*y,p))%p==0
print('PASS',len(a['rows']),sum(len(x['archived']) for x in a['rows']),'prior direct',sum(l%x['p']==0 for x in a['rows']),'prior full period',sum(l%(48*x['T'])==0 for x in a['rows']),'previously compatible phases',sum((y-(r-4)//48)%math.gcd(l//48,x['T'])==0 for x in a['rows'] for y in x['archived']))
