"""Reproducible 4,851-instance dataset (root pairs and coefficient set from PR14/18).
This is a new engine benchmark, not an upstream runtime comparison.
"""
import argparse,json,time,platform
from itertools import product
from collections import Counter
from pathlib import Path
from doam import *
PAIRS=[((-8,1),(-7,4)),((-9,2),(-7,6)),((-12,1),(-9,8)),((-13,4),(-11,8)),((-14,3),(-13,6)),((-14,5),(-11,10)),((-16,3),(-12,11)),((-17,4),(-16,7)),((-18,1),(-17,6)),((-19,2),(-14,13)),((-19,4),(-16,11))]
COEFS=[(k,0) for k in range(-6,7) if k]+[(0,k) for k in (1,2,3)]+[(k,k) for k in (1,2,3)]+[(k,-k) for k in (1,2,3)]
def dataset():return [((a,z),(b,w)) for z,w in PAIRS for a,b in product(COEFS,repeat=2)]
def main():
    p=argparse.ArgumentParser();p.add_argument("--prime-limit",type=int,default=44);p.add_argument("--budget",type=int,default=100000);p.add_argument("--gate-limit",type=int,default=20000);p.add_argument("--output",default="benchmark_results.json");a=p.parse_args()
    seqs=dataset();assert len(seqs)==4851
    t=time.perf_counter();rs=discover_many(seqs,a.prime_limit,a.budget,64,a.gate_limit);elapsed=time.perf_counter()-t
    counts=dict(Counter(r["status"] for r in rs));assert sum(counts.values())==4851
    records=[{"terms":s,**r} for s,r in zip(seqs,rs)]
    for s,r in zip(seqs,rs):
        if r["status"]=="ZERO":assert value(s,r["index"])==0
    report={"engine":VERSION,"python":platform.python_version(),"platform":platform.platform(),"scope":{"dataset":len(seqs),"prime_limit_exclusive":a.prime_limit,"row_budget_per_sequence":a.budget,"gate_limit":a.gate_limit,"prefix":64},"counts":counts,"seconds":elapsed,"records":records}
    with open(a.output,"x",encoding="utf-8") as f:json.dump(report,f,indent=2)
    print(json.dumps({k:v for k,v in report.items() if k!="records"},indent=2))
if __name__=="__main__":main()
