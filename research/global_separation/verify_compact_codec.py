#!/usr/bin/env python3
"""Replay the exact pinned numerical codec with FLINT. Store the
counter, never its unary expansion. Does not execute a solver step."""
import hashlib,json,sys,time
from pathlib import Path
sys.path.insert(0,r"D:\SKOLEM_NEW_HARD_DEPS")
from flint import fmpz,__version__ as flint_version
def n(x):
    assert x>=0
    return fmpz(x)
def pair(a,b,succ=0):
    return (b*b+a if a<b else a*a+a+b)+succ
def tup(*xs):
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
def main():
    start=time.monotonic()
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
    bounds=json.loads(Path(__file__).with_name("vojta_codec_bounds.json").read_text())["bounds"]
    result={}
    for k,v in parts.items():
        b=v.bit_length()
        assert bounds[k]["min_bits"]<=b<=bounds[k]["max_bits"]
        raw=int(v).to_bytes((b+7)//8,"big")
        result[k]={"bits":b,"bytes":len(raw),"sha256_big_endian":hashlib.sha256(raw).hexdigest()}
    # A compact numeral is run(succTag, count, con(zeroTag)).
    # Binary exact counter is persisted locally, not expanded.
    root=Path("D:/DOAM_VOJTA_BUILD")
    for k,v in (("query",query),("answer",answer)):
        raw=int(v).to_bytes((v.bit_length()+7)//8,"big")
        path=root/("compact-"+k+"-counter.bin")
        path.write_bytes(raw)
        assert fmpz(int.from_bytes(path.read_bytes(),"big"))==v
        assert hashlib.sha256(path.read_bytes()).hexdigest()==result[k]["sha256_big_endian"]
    out={"scope":"Exact numerical codec replay; no actual Herbrand search or cut",
         "flint":flint_version,"all_bounds_pass":True,"values":result,
         "compact_term_nodes":2,"counter_binary_roundtrip":"PASS",
         "elapsed_seconds":round(time.monotonic()-start,3),
         "limitation":"Exact independent source replay, not a Lean proof that this concrete large codec value equals Encodable.encode. Clock tags not extracted."}
    Path("compact_codec_report.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf-8",newline="\n")
    print(json.dumps(out,indent=2))
if __name__=="__main__":main()
