"""Reproduce the two positive controls with actual zeros beyond the prefix."""
import json
from pathlib import Path
from clock_test import clock,schedule,value
cases=[("constant_zero_200",(((-100,0),(1,0)),),200),
       ("periodic_zero_200",(((1,0),(0,1)),((-101,0),(1,0))),200)]
out=[]
for name,terms,n in cases:
    r=clock(terms,schedule(tuple(z for c,z in terms),997))
    assert int(r["first_tail_candidate"])==n and value(terms,n)==0 and not r["prefix_zeros"]
    out.append(dict(r,name=name,known_zero=n,exact_value=value(terms,n)))
print(json.dumps(out,indent=2))
