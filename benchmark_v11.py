"""Version-to-version full dataset comparison; same inputs and bounded search."""
import json, time, platform
from collections import Counter
from pathlib import Path
from benchmark import dataset
from doam import VERSION,normalize,value,Certificate,verify
from extended import extend_many

def main():
    seqs=dataset(); old=json.loads(Path("benchmark_results.json").read_text(encoding="utf-8"))
    assert [normalize(r["terms"]) for r in old["records"]]==[normalize(t) for t in seqs]
    start=time.perf_counter();rs=extend_many(seqs);elapsed=time.perf_counter()-start
    counts=dict(Counter(r["status"] for r in rs));new=[];regressions=[]
    for i,(t,r,b) in enumerate(zip(seqs,rs,old["records"])):
        if r["status"]=="ZERO":assert value(t,r["index"])==0
        if b["status"]!="UNKNOWN" and r["status"]!=b["status"]:regressions.append(i)
        if b["status"]=="UNKNOWN" and r["status"]!="UNKNOWN":new.append(i)
    assert not regressions,regressions
    report={"engine":VERSION,"python":platform.python_version(),"platform":platform.platform(),"scope":old["scope"],"seconds":elapsed,"counts":counts,"previous_counts":old["counts"],"new_indices":new,"regressions":regressions,"records":[{"terms":t,**r} for t,r in zip(seqs,rs)]}
    with open("benchmark_results_v11.json","x",encoding="utf-8") as f:json.dump(report,f,indent=2)
    print(json.dumps({k:v for k,v in report.items() if k not in ("records","new_indices")},indent=2))
    print("New certificates:",len(new))
if __name__=="__main__":main()
