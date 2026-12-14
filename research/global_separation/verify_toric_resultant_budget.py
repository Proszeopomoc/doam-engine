#!/usr/bin/env python3
"""Exact elimination identities and integer budgets. Not a Matveev proof."""
from pathlib import Path
import json
import sympy as s
x,y=s.symbols('x y')
G=(x+1)*y+x+68
examples=[1+x*x+y, x**4+y**7+3*s.I*x*y, x**2*y**2+3*x*y+5,
          G, G**2*(1+x*x+y), (x+1)**4*y**4-(x+68)**4]
# Identity is coefficientwise: (x+1)^m P(x,y)-R(x)=G Q(x,y).
records=[]
for expr in examples:
    P=s.Poly(expr,x,y,extension=s.I)
    removed=0
    while True:
        Q,r=P.div(s.Poly(G,x,y,extension=s.I))
        if not r.is_zero:break
        P=Q;removed+=1
    d=int(P.degree(x));m=int(P.degree(y))
    R=s.expand(sum(c*x**i*(-x-68)**j*(x+1)**(m-j) for (i,j),c in P.terms()))
    assert R!=0
    assert s.Poly(R,x,extension=s.I).degree()<=d+m
    _,rem=s.Poly(s.expand((x+1)**m*P.as_expr()-R),x,y,extension=s.I).div(s.Poly(G,x,y,extension=s.I))
    assert rem.is_zero
    records.append({'degree_x':d,'degree_y':m,'G_factors_removed':removed,'resultant_degree':int(s.Poly(R,x,extension=s.I).degree())})
# Verify exact coarse exponent budgets, with L=2^100.
L=2**100
assert (L+1)**2+L+2*(L+1)<2**204
assert 2*2**204+20*(L+1)<2**206
assert 2**206+3<2**207
assert 2*(2*L)+4<=2**103
assert (2*L)*2**207+4<=2**310
assert 3*30**6*3**6<2**42
assert 2**42*2**202*2**7*2**103*2**310<2**670
assert 2**670+2**307<2**671
assert L*2**671==2**771
assert 2**204+3*(L+1)+5*L+1<2**205
assert 2**775*1028<2**1024
assert 1024<37767
report={'symbolic_checks':records,'total_degree_budget':str(L),'log_coefficient_budget':str(L),
        'field_degree_max_bits_exponent':101,'coarse_matveev_exponent':670,
        'root_product_exponent':771,'endgame_exponent':775,'index_bound_exponent':1024,
        'scope':'Exact symbolic and integer checks only. Classical Matveev and height estimates are used in the written argument, not yet integrated in Lean. No arithmetic cut computed.'}
Path('toric_resultant_budget_results.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8',newline='\n')
print(json.dumps(report,sort_keys=True))
