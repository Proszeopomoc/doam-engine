"""Exact reduced quadratic norm bound for the archived p263 chart."""
import json,sys,time,math
from pathlib import Path
sys.set_int_max_str_digits(0)
P=Path('exceptional_primes')
src=Path('prime_contact_smith_exact263.py').read_text()
exec(compile(src[:src.index('start=time.perf_counter()')],'exact_defs','exec'))
start=time.perf_counter()
p,d,u,v,G=263,11,1,3,131
a=[(0,0)]*d
for k,z in [(u,CA),(-u,(CA[0],-CA[1])),(v,CB),(-v,(CB[0],-CB[1]))]:
    a[k%d]=add(a[k%d],z)
# Scalar primitive root average: H=(G-1)*(P^2+16)-8*P.
h=[sub(gm((G-1,0),x),gm((8,0),y)) for x,y in zip(conv(a,a,None),a)]
h[0]=add(h[0],(16*(G-1),0))
def fold(c): return [sub(z,c[-1]) for z in c[:-1]]
def mat(c): return [list(row) for row in zip(*[fold(c[-j:]+c[:-j] if j else c) for j in range(d-1)])]
H=bareiss(mat(h));assert H[1]==0 and H[0]>0
# The upper-bound norm is not a divisibility certificate for the contact.
L=21891331
assert H[0]%p==186 and math.gcd(H[0], L**2)==1
# Independent determinant from SymPy, on only the small quadratic matrix.
import sympy as sp
sm=sp.Matrix([[x+sp.I*y for x,y in row] for row in mat(h)])
assert sp.expand(sm.det(method='domain-ge'))==H[0]
# One polynomial per angular chart, independent of the scalar order G.
# h_k = k*(P^2+16)-8*P; norm has degree d-1 in k.
q=conv(a,a,None);q[0]=add(q[0],(16,0))
def H_at(k):
    z=bareiss(mat([sub(gm((k,0),x),gm((8,0),y)) for x,y in zip(q,a)]))
    assert z[1]==0
    return z[0]
K=sp.symbols('K')
poly=sp.Poly(sp.interpolate([(k,H_at(k)) for k in range(d)],K),K)
assert poly.degree()==d-1 and poly.eval(G-1)==H[0]
for k in (12,16,30,130,256):
    assert poly.eval(k)==H_at(k)
# Cross-check the parametric formula at synthetic small odd-prime scalar orders.
test_orders=[]
for g0 in (3,5,7,11,13,17,31):
    f=[(1,0)]+[(0,0)]*(d-1)
    nk=[(-x,-y) for x,y in a]
    for k in range(1,g0):
        f=conv(f,nk,None);f[0]=add(f[0],(4**k,0))
    det0=bareiss(mat(f));assert det0[0]>0 and det0[1]==0
    b0=int(poly.eval(g0-1))**((g0-1)//2)//(g0-1)**((d-1)*(g0-1)//2)
    assert det0[0]<=b0
    test_orders.append(dict(G=g0,det_digits=len(str(det0[0])),bound_digits=len(str(b0))))
# AM-GM across scalar roots at each angular phase.
num=H[0]**((G-1)//2)
den=(G-1)**((d-1)*(G-1)//2)
bound=num//den
old=json.loads((P/'prime_contact_smith_cyclotomic263.json').read_text())
D=int(old['det'][0]);s=int(old['largest_factor'][0])
assert D>0 and s>0 and s<=D<=bound
# One-shot RMS bound for comparison, exact rational mean.
Q=2*(CA[0]**2+CA[1]**2+CB[0]**2+CB[1]**2)
P1=2*(CA[0]+CB[0])
mean_num=(G-1)*(d*Q-P1*P1+16*(d-1))+8*P1
mean_den=(d-1)*(G-1)
rms=(mean_num**((d-1)*(G-1)//2))//(mean_den**((d-1)*(G-1)//2))
assert bound<=rms<323000**((d-1)*(G-1))
# Every real x: F_(2m+1)(x) >= 4^(2m)/2. Thus det >= lower^dim,
# and every nonzero Gaussian annihilator s has |s| >= lower.
lo=4**(G-1)//2
assert lo**(d-1)<=D<=s**(d-1)
out=dict(scope='Fixed archived p263 primitive chart; quadratic norm AM-GM bound, no prime search or global index claim.',p=p,d=d,G=G,quadratic_norm=str(H[0]),quadratic_norm_digits=len(str(H[0])),quadratic_norm_mod_p=H[0]%p,quadratic_norm_lattice_gcd=math.gcd(H[0],L**2),parametric_coefficients_descending=[str(x) for x in poly.all_coeffs()],synthetic_order_checks=test_orders,rms_bound_digits=len(str(rms)),bound_digits=len(str(bound)),exact_det_digits=len(str(D)),exact_smith_digits=len(str(s)),prior_bound_digits=old['previous_norm_bound_digits'],uniform_lower_digits=len(str(lo)),relative_excess_ppb_ceiling=((bound-D)*10**9+D-1)//D,upper_bound=str(bound),seconds=time.perf_counter()-start)
(P/'prime_contact_quadratic_norm263.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
print({k:v for k,v in out.items() if k!='upper_bound'},flush=True)
