#!/usr/bin/env python3
"""Exhaustive finite cyclotomic ring product witnesses for d<=10.
Independent polynomial arithmetic via SymPy over ZZ.
Each actual exact-order tuple is covered by a product of distinct
conjugate factors equal to a nonzero integer modulo Phi_m.
No assertion about a hypothetical natural zero is encoded as an axiom.
"""
import json,sys
from itertools import product
from math import gcd,lcm
from pathlib import Path
import sympy as sp
sys.set_int_max_str_digits(0)
a=json.loads(Path('global_phase_reduced_results.json').read_text())
x=sp.symbols('x')
COEFFS=((126242,68544),(126242,-68544),(-11884,12737),(-11884,-12737))
def low(poly):
    return [int(c) for c in poly.all_coeffs()[::-1]]
def poly_for(m,d,phase):
    return sp.Poly(4+sum(c[0]*x**(r*(m//d))+c[1]*x**((r*(m//d)+m//4)%m)
                        for c,r in zip(COEFFS,phase)),x,domain=sp.ZZ)
def run():
    rows=[]; covered_total=0; count=0
    for row in a['norm_rows']:
        d=row['d'];m=lcm(4,d);f=sp.Poly(sp.cyclotomic_poly(m,x),x,domain=sp.ZZ)
        units=[k for k in range(m) if gcd(k,m)==1]
        factors={}
        records=[]
        for v in row['orbits']:
            P=poly_for(m,d,v['phase'])
            orbit={}
            for k in units:
                g=sp.Poly(P.as_expr().subs(x,x**k),x,domain=sp.ZZ).rem(f)
                orbit[tuple(low(g))]=g
            assert len(orbit)==v['orbit_size']
            prod_poly=sp.Poly(1,x,domain=sp.ZZ)
            for key,g in sorted(orbit.items()):
                assert key not in factors
                factors[key]=len(records)
                prod_poly=(prod_poly*g).rem(f)
            assert prod_poly.degree()==0 and abs(int(prod_poly.nth(0)))==int(v['minimal_norm'])
            records.append({'representative':v['phase'],'factors_low_first':[list(k) for k in sorted(orbit)],
                            'signed_product_mod_cyclotomic':str(int(prod_poly.nth(0)))})
        coverage=[]
        for r,s,t in product(range(d),repeat=3):
            w=(r+s-t)%d
            if gcd(gcd(gcd(gcd(d,r),s),t),w)!=1:continue
            g=poly_for(m,d,(r,s,t,w)).rem(f)
            key=tuple(low(g))
            assert key in factors,(d,r,s,t,w)
            coverage.append({'phase':[r,s,t,w],'witness':factors[key]})
        assert len(coverage)==row['exact_order_tuples']
        rows.append({'d':d,'m':m,'cyclotomic_low_first':low(f),'products':records,'coverage':coverage})
        count+=len(records);covered_total+=len(coverage)
        print('d',d,'products',len(records),'tuples',len(coverage),flush=True)
    report={'limit':a['limit'],'product_count':count,'exact_order_tuple_count':covered_total,'rows':rows}
    Path('global_phase_ring_witnesses.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8',newline='\n')
    print('PASS: products',count,'exact tuples',covered_total,flush=True)
if __name__=='__main__':run()
