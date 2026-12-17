import json,math
from pathlib import Path
from sympy import factorint
from global_small_phase_orders import power,mul,prime_exact
P=Path('exceptional_primes')
base=json.loads((P/'joint65_support_jump.json').read_text())
R,L=int(base['r'],16),int(base['L'],16)
arc=json.loads((P/'prime_exact_gate_formula.json').read_text())
rows=[x for x in arc['rows'] if any(c['capzero'] for c in x['phases'])]
assert len(rows)==44
steps=[]
def extend(p,e):
    global R,L
    if L%p**e==0:return
    assert prime_exact(p) and p>13
    for q,b in factorint(p*p-1).items():
        assert q<p
        extend(int(q),int(b))
    m=1
    while L%(m*p)==0:m*=p
    while m<p**e:
        M=m*p;T=m*(p*p-1)
        assert L%T==0
        x=R%T
        for z in [(8,1),(-4,7)]:assert power(z,T,M)==(1,0)
        a=power((8,1),x,M);b=power((-4,7),x,M)
        v=(R+68*a[0]+8*b[0]-2*b[1])%M
        assert v%m==0
        t=(-v//m*pow(L//m,-1,p))%p
        R+=L*t;L*=p
        assert R<L and (R+68*a[0]+8*b[0]-2*b[1])%M==0
        steps.append([p,M,x,t])
        m=M
out=[]
for row in sorted(rows,key=lambda a:a['p']):
    p,S,G=row['p'],row['S'],row['G'];T=S*G
    assert p%4==3 and math.gcd(S,G)==1 and (p+1)%S==(p-1)%G==0
    for q,b in factorint(48*T).items():
        assert q<p
        extend(int(q),int(b))
    assert L%(48*T)==0
    phase=((R-4)//48)%T
    A,B=[power(z,48,p) for z in [(8,1),(-4,7)]]
    assert power(A,T,p)==power(B,T,p)==(1,0)
    for q in factorint(T):assert power(A,T//q,p)!=(1,0) or power(B,T//q,p)!=(1,0)
    y=power((8,1),4+48*phase,p);z=power((-4,7),4+48*phase,p)
    res=(4+68*y[0]+8*z[0]-2*z[1])%p
    # actual n mod p forced by the correction, independently confirm via full p^2-1 extension
    extend(p,1)
    assert (4-R)%p==res
    known=[c['phase'] for c in row['phases'] if c['capzero']]
    out.append(dict(p=p,T=T,forced_phase=phase,archived=known,match=phase in known,
      gcd=math.gcd(phase,T),least_gcd=math.gcd(5,T),j_mod_p=((R-4)//48)%p,correction=res))
ans=dict(count=len(out),matched=sum(x['match'] for x in out),forced=[x['p'] for x in out if x['j_mod_p']==0],
  least_gcd_pass=sum(x['gcd']==x['least_gcd'] for x in out),new_steps=len(steps),
  additional_forced=sorted({p for p,*_ in steps if (R-4)%p==0}),lower_exp=R.bit_length()-1,
  rows=out,steps=steps,R=hex(R),L=hex(L))
print({k:v for k,v in ans.items() if k not in ('rows','steps','R','L')})
print(next(x for x in out if x['p']==101603))
(P/'forced_orbit_phase.json').write_text(json.dumps(ans,indent=2)+'\n')
