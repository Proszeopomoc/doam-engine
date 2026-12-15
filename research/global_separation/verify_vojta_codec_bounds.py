#!/usr/bin/env python3
"""Bit-length bounds for the pinned Mathlib codec. Never materialize
integers above the small exact threshold. No change to solver semantics."""
from dataclasses import dataclass
import json
from pathlib import Path
@dataclass(frozen=True)
class B:
    lo:int
    hi:int
    v:int|None=None
def n(x):
    assert x>=0
    return B(x.bit_length(),x.bit_length(),x)
def pair(a,b,succ=0):
    lo=max(a.lo,b.lo); hi=max(a.hi,b.hi)
    if a.v is not None and b.v is not None and hi<=2048:
        x,y=a.v,b.v
        return n((y*y+x if x<y else x*x+x+y)+succ)
    assert lo>0
    return B(2*lo-1,2*hi+succ)
def tup(*xs):
    assert len(xs)>=2
    z=xs[-1]
    for x in reversed(xs[:-1]):z=pair(x,z)
    return z
def lst(*xs):
    z=n(0)
    for x in reversed(xs):z=pair(x,z,1)
    return z
def integer(x):return n(2*x if x>=0 else -2*x-1)
def rat(a,b=1):return tup(integer(a),n(b))
def coeff(*a):return lst(*(rat(x) for x in a))
def term(indices,c):return tup(lst(*(n(x) for x in indices)),coeff(c))
def poly(*ts):return lst(*(term(i,c) for i,c in ts))
one=poly(([],1));x=poly(([0],1));y=poly(([1],1));xy=poly(([0,1],1))
def recipe(*ps):return lst(tup(n(0),lst(),lst(),lst(*ps)))
segre=recipe(one,x,y,xy);trivial=recipe(one)
height=tup(segre,trivial)
boundary=poly(([0,3,3],1),([0,3,1],1),([0,3,2],1),([0,3,0],68))
guards=lst(*(coeff(p) for p in (2,5,13,17,67)))
contact=tup(guards,n(1),lst(tup(segre,lst(boundary))))
packet=tup(height,height,contact)
patch=tup(n(2),lst())
field=coeff(1,0,1)
patches=lst(tup(patch,packet))
core=tup(field,patches)
inp=tup(core,tup(n(1),rat(1,2)))
query=tup(core,tup(n(3),rat(1,2)),tup(n(0),integer(-1)))
trial=poly(([0,0,1,1],1),([0,0,1],69),([0,0],68),([0,1,1],69),([0,1],4761),([0],4692),([1,1],68),([1],4692),([],4624))
answer=tup(tup(n(0),trial),n(0))
idx=tup(answer,n(0))
parts={"field":field,"segre":segre,"height":height,"boundary":boundary,"contact":contact,"packet":packet,"core":core,"input":inp,"query":query,"trial_cut":trial,"answer":answer,"index":idx}
report={k:{"min_bits":b.lo,"max_bits":b.hi,"min_bytes":(b.lo+7)//8,"max_bytes":(b.hi+7)//8} for k,b in parts.items()}
# For any successor tag j and x>=2:
# pack([x]) = x*x+x+1, and term([1,j],[x]) >= pack([x])^2+1 > x^4.
# Thus x_m >= 2^(4^m) and at m=18 needs >=8 GiB for one integer.
assert 4**18//8==8*1024**3
out={"scope":"Source-level bit length interval, independent of concrete materialization",
"codec":"pinned Nat.pair, Encodable.encodeList, product, integer and Bool codecs",
"bounds":report,"clock_lower_bound":"if zero term >=2, successor numeral after m steps >=2^(4^m); at m=18 at least 8 GiB",
"query_code_lower_bound":"2^(min_bits-1), number of unary successor applications",
"not_a_cut":True}
Path("vojta_codec_bounds.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf-8",newline="\n")
print(json.dumps(out,indent=2))
