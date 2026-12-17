import math,json
from pathlib import Path
from sympy import primerange,factorint
P=Path('exceptional_primes')
b=json.loads((P/'forced_orbit_phase.json').read_text())
R,L=int(b['R'],16),int(b['L'],16)
d=json.loads((P/'forced_support_scan.json').read_text())
vs={(p,m):v for p,m,v in d['rows']}
assert len(vs)==len(d['rows'])
primes=set(primerange(2,1000001))
assert {p for p,m in vs if p==m}==primes-{2,3,5,7,13}
def tr(t,u,v,n,m):
    x,y=1,0
    for bit in bin(n)[2:]:
        x,y=(x*x-65*y*y)%m,(2*x*y+t*y*y)%m
        if bit=='1':x,y=-65*y%m,(x+t*y)%m
    return (x*u+y*v)%m
def correction(x,m):return (tr(16,68,544,x,m)+tr(-8,8,-46,x,m))%m
def join(a,b):
    x,m=a;y,n=b
    return x+m*((y-x)*pow(m,-1,n)%n),m*n
def combine(rows):
    while len(rows)>1:
        rows=[join(rows[i],rows[i+1]) for i in range(0,len(rows)-1,2)]+(rows[-1:] if len(rows)%2 else [])
    return rows[0]
top={};seed={};hits=[]
for (p,m),v in sorted(vs.items()):
    assert p in primes and 0<=v<m and m==p*top.get(p,1)
    if m>p:assert v%(m//p)==vs[p,m//p]
    top[p]=m
    T=(p-1 if p%4==1 else p*p-1)*(m//p)
    x=0
    for q,k in factorint(T).items():
        q=int(q);g=q**int(k)
        if q in (2,3,5,7,13):
            if g not in seed:
                assert L%g==0
                seed[g]=R%g
            y=seed[g]
        else:
            assert q<p or (q==p and g<m)
            y=vs[q,g]
        x+=y*(T//g)*pow(T//g,-1,g)
    x%=T
    assert (correction(x,m)+v)%m==0
    assert tr(16,1,0,T,m)==tr(-8,1,0,T,m)==1
    assert tr(16,0,1,T,m)==tr(-8,0,1,T,m)==0
    if m==p and v==4:hits.append(p)
assert hits==[]
a,t=combine([(vs[p,m],m) for p,m in top.items()])
g=math.gcd(t,L);assert (a-R)%g==0
u=t//g;z=R+L*((a-R)//g*pow(L//g,-1,u)%u);M=L*u
assert z%t==a and z%L==R and 0<z<M
assert (z-4)%240==0 and math.gcd((z-4)//240,M//240)==1
out=dict(limit=1000000,verified=len(vs),n_lower_exp=z.bit_length()-1,w_lower_exp=((z-4)//240).bit_length()-1,modulus_bits=M.bit_length(),hits=hits)
print(out,flush=True)
out.update(R=hex(z),L=hex(M))
(P/'forced_support_replay.json').write_text(json.dumps(out)+'\n')
