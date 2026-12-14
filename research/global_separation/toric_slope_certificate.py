#!/usr/bin/env python3
"""Finite combinatorial checks in the classical function-field slope argument.
Does not assert an arithmetic Vojta bound or verify Brownawell-Masser.
"""
import json
from itertools import combinations
from pathlib import Path
corners=[(0,0),(1,0),(0,1),(1,1)]
def delta(i,j):return tuple(a-b for a,b in zip(corners[i],corners[j]))
def det(a,b):return a[0]*b[1]-a[1]*b[0]
rows=[]
for i,j in combinations(range(5),2):
    complement=sorted(set(range(5))-{i,j})
    if j==4:
        diffs=[delta(a,b) for a,b in combinations(complement,2)]
        assert any(abs(v[0])==1 and v[1]==0 for v in diffs)
        assert any(abs(v[1])==1 and v[0]==0 for v in diffs)
        kind='G_in_pair'
    else:
        d=delta(i,j)
        remaining=[k for k in complement if k!=4]
        e=delta(*remaining)
        if d[0]==0 or d[1]==0:
            assert det(d,e)==0
            kind='edge_pair_exception'
        else:
            assert abs(det(d,e))==2
            kind='diagonal_pair'
    rows.append({'pair':[i,j],'triple':complement,'kind':kind})
assert len(rows)==10
assert 256*(16+3)<=2**16
assert 64*2**37761==2**37767
assert 36*5<256
report={'terms':['68','x','y','xy','-G'],'partitions':rows,
        'curve_height_factor':36,'chosen_inverse_slope':72,
        'additive_constant_budget_exponent':37761,
        'scope':'Exact finite checks for classical slope argument and conditional arithmetic endgame. No arithmetic constant has been obtained.'}
Path('toric_slope_certificate.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8',newline='\n')
print(json.dumps(report,sort_keys=True))
