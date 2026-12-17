import json,sys,time,math
from pathlib import Path
sys.set_int_max_str_digits(0)
P=Path('exceptional_primes')
src=Path('prime_contact_smith_exact263.py').read_text()
exec(compile(src[:src.index('start=time.perf_counter()')],'exact_defs','exec'))
start=time.perf_counter()
p,d,u,v,G=263,11,1,3,131
# Both actual orders are prime: angular t != 1 and scalar -P/4 != 1.
# Use homogeneous Phi_131(-P,4) and quotient Phi_11(t).
a=[(0,0)]*d
for k,z in [(u,CA),(-u,(CA[0],-CA[1])),(v,CB),(-v,(CB[0],-CB[1]))]:
    a[k%d]=add(a[k%d],z)
neg=[(-x,-y) for x,y in a]
F=[(1,0)]+[(0,0)]*(d-1)
q=1
for k in range(1,G):
    F=conv(F,neg,None);q*=4;F[0]=add(F[0],(q,0))
# F*(P+4)=P^G+4^G exactly in cyclic quotient.
ap=a[:];ap[0]=add(ap[0],(4,0));assert conv(F,ap,None)==coeff(d,u,v,G)
def fold(c):return [sub(z,c[-1]) for z in c[:-1]]
def mat(c):
    return [list(row) for row in zip(*[fold(c[-j:]+c[:-j] if j else c) for j in range(d-1)])]
M=mat(F);n=d-1;D=bareiss(M);assert D!=(0,0) and D[1]==0
adj=[]
for j in range(n):
    z=bareiss([row[:j]+row[j+1:] for row in M[1:]])
    if j%2:z=(-z[0],-z[1])
    adj.append(z)
g=(0,0)
for z in adj:g=ggcd(g,z)
s=gdiv(D,g);b=[gdiv(z,g) for z in adj]
def dot(a,b):
    r=(0,0)
    for x,y in zip(a,b):r=add(r,gm(x,y))
    return r
assert [dot(row,b) for row in M]==[s]+[(0,0)]*(n-1)
content=(0,0)
for z in b:content=ggcd(content,z)
assert content==(1,0)
# Actual torsion angular phase r=8 and scalar phase j=1031.
m=p**3
X,Y=[power(normone_base(z,m),p**4,m) for z in [(8,1),(-4,7)]]
z=power(X,8,m) # u=1, gamma=a
assert z[0]%p!=1 or z[1]%p!=0
assert power(z,d,m)==(1,0)
def eval(c,z,m):
    r=(0,0)
    for a in c[::-1]:r=add(gm(r,z,m),a,m)
    return r
assert val(eval(a,z,m),p,3)==0
assert val(eval(ap,z,m),p,3)==0
assert val(eval(F,z,m),p,3)==2
assert vp(s,p)==2
out=dict(scope='Exact cyclotomic primitive angular and scalar block of fixed p263 tuple; factor Phi131(-P,4) in Phi11(t) quotient. No new prime search, no unknown-parameter bound.',p=p,dimension=n,det_digits=digits(D),cofactor_gcd_digits=digits(g),largest_factor_digits=digits(s),v_det=vp(D,p),v_minor_gcd=vp(g,p),v_largest=vp(s,p),previous_norm_bound_digits=len(str(323000**1300)),det=list(map(str,D)),cofactor_gcd=list(map(str,g)),largest_factor=list(map(str,s)),primitive_inverse_column=[list(map(str,z)) for z in b],seconds=time.perf_counter()-start)
(P/'prime_contact_smith_cyclotomic263.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
print({k:v for k,v in out.items() if k not in ['det','cofactor_gcd','largest_factor','primitive_inverse_column']},flush=True)

# Combine with the archived two-relation gcd, not a new scan.
r=next(r for r in json.loads((P/'prime_harmonic_contact_gcd.json').read_text())['rows'] if r['p']==263)
L=int(r['lattice_gcd']['value']);assert s[1]==0
out['lattice_gcd']=L;out['combined_gcd']=math.gcd(abs(s[0]),L**2)
assert out['combined_gcd']==263**2
(P/'prime_contact_smith_cyclotomic263.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
