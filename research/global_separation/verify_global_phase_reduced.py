#!/usr/bin/env python3
"""Independent exact replay of reduced phase-order envelope."""
import json,sys
from math import gcd,lcm,prod,isqrt
from pathlib import Path
import sympy as sp
from global_phase_norm_lcm import polynomial,cyclotomic
from global_small_phase_orders import exact_order,power,readout,A,B,GATES
sys.set_int_max_str_digits(0)
a=json.loads(Path('global_phase_reduced_results.json').read_text())
x=sp.symbols('x'); L=1; total=0
for row in a['norm_rows']:
    d=row['d']; m=lcm(4,d); f=sp.Poly(sp.cyclotomic_poly(m,x),x)
    assert tuple(map(int,f.all_coeffs()))==cyclotomic(m)[::-1]
    for v in row['orbits']:
        poly=sp.Poly.from_list(polynomial(d,v['phase'])[::-1],x)
        N=abs(int(sp.resultant(f,poly)))
        assert N==int(v['full_norm'])==int(v['minimal_norm'])**v['stabilizer_size']
        assert v['stabilizer_size']*v['orbit_size']==f.degree()
        L=lcm(L,int(v['minimal_norm']));total+=1
assert L==int(a['minimal_norm_lcm'])
Q=int(a['unfactored_residual'])
assert Q*prod(p**e for p,e in a['extracted_factors'])==L
assert all(all(p%d for d in range(2,isqrt(p)+1)) for p,e in a['extracted_factors'])
assert [(r['p'],r['norm_exponent']) for r in a['local_checks']]==[(p,e) for p,e in a['extracted_factors'] if p>997]
count=0
for row in a['local_checks']:
    p,e,P=row['p'],row['norm_exponent'],row['period']
    q=p-1 if p%4==1 else p*p-1
    qs=row['q_factors']
    assert prod(l**h for l,h in qs)==q
    assert all(all(l%d for d in range(2,isqrt(l)+1)) for l,h in qs)
    assert P==lcm(exact_order(power(A,48,p),p,q,qs),exact_order(power(B,48,p),p,q,qs))
    rs=sorted({r*(P//d) for d in range(1,a['limit']+1) if P%d==0
               for r in range(d) if gcd(r,d)==1
               and all((r*(P//d)-v)%gcd(P,m)==0 for v,m in GATES)})
    cap=0
    assert row['checks']
    for k,data in enumerate(row['checks'],1):
        m=p**k;step=48*m
        assert data['k']==k and k<=e
        assert power(A,step*P,m)==power(B,step*P,m)==(1,0)
        vals=[[r,readout(4+step*(r*pow(m,-1,P)%P),m)] for r in rs]
        assert vals==data['residues'];count+=len(vals)
        rs=[r for r,z in vals if z==0]
        if not rs:
            assert k==len(row['checks'])
            break
        cap=k
    assert not rs or len(row['checks'])==e
    assert cap==row['cap']
U=Q*prod(r['p']**r['cap'] for r in a['local_checks'])
assert U==int(a['envelope']) and L%U==0
for key,name in [('initial','teich_smooth_support_results.json'),('joint','teich_joint_phase_results.json')]:
    J=int(json.loads(Path(name).read_text())['smooth_j_upper'])
    N=4+48*J*U
    assert N==int(a['bounds'][key]['n_upper']) and N<2**37767
print('PASS: independent resultant comparisons',total,'prime factors',len(a['extracted_factors']),
      'local readouts',count,'envelope bits',U.bit_length(),
      'index bounds',[(k,v['n_bits']) for k,v in a['bounds'].items()])
