#!/usr/bin/env python3
"""Isolated native diagnostic, no builds, no unbounded search.
Stop only our subprocess tree if system commit headroom is low.
"""
import ctypes,json,os,shutil,subprocess,time,sys
from pathlib import Path
from run_vojta_native_windows import ROOT,REPO,PREFIX,ENV,sha,stamp

class MEM(ctypes.Structure):
    _fields_=[("dwLength",ctypes.c_ulong),("dwMemoryLoad",ctypes.c_ulong)]+[(s,ctypes.c_ulonglong) for s in ("ullTotalPhys","ullAvailPhys","ullTotalPageFile","ullAvailPageFile","ullTotalVirtual","ullAvailVirtual","ullAvailExtendedVirtual")]
def avail():
    m=MEM();m.dwLength=ctypes.sizeof(m)
    if not ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(m)):
        raise ctypes.WinError()
    return m.ullAvailPageFile

status=ROOT/"split-diagnostic-status.json"
records=[]
def save(stage,**kw):
    d=dict(timestamp=stamp(),pid=os.getpid(),stage=stage,records=records,**kw)
    tmp=status.with_suffix(".tmp");tmp.write_text(json.dumps(d,indent=2)+"\n",encoding="utf-8");os.replace(tmp,status)
    print(json.dumps(d),flush=True)

def stage(name,args,seconds=300):
    log=ROOT/(name+".log")
    if avail()<4*1024**3:
        result=dict(name=name,status="skipped_low_commit",log=str(log))
    else:
        save(name,command=[str(x) for x in args])
        with log.open("wb") as f:
            p=subprocess.Popen([str(x) for x in args],cwd=ROOT,env=ENV,stdout=f,stderr=subprocess.STDOUT)
            start=time.monotonic();reason=None;minimum=avail()
            while p.poll() is None:
                left=avail();minimum=min(minimum,left)
                if left<3*1024**3:reason="low_commit"
                elif time.monotonic()-start>seconds:reason="timeout"
                if reason:
                    subprocess.run(["taskkill","/PID",str(p.pid),"/T","/F"],stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
                    p.wait(timeout=30);break
                time.sleep(0.5)
            result=dict(name=name,status=reason or ("ok" if p.returncode==0 else "failed"),exit_code=p.returncode,min_commit_bytes=minimum,log=str(log))
    records.append(result);save("stage_complete")
    return result["status"]=="ok"

def main():
    lib=ROOT/".lake/build/lib/lean"
    assert (lib/"OAI/NumberTheory/EffectiveVojta/Main.olean").is_file()
    for name in ("ToricVojtaConfigDiag.lean","ToricVojtaClockDiag.lean","ToricVojtaAxiomDiag.lean"):
        src=REPO/"research/global_separation"/name
        shutil.copy2(src,ROOT/name)
    lake=PREFIX/"bin/lake.exe";lean=PREFIX/"bin/lean.exe"
    base=[lake,"env",lean]
    # Audit original imported theorems before attempting extraction.
    stage("split-axioms",base+["ToricVojtaAxiomDiag.lean"],120)
    ok=stage("split-config",base+["-o",lib/"ToricVojtaConfigDiag.olean","ToricVojtaConfigDiag.lean"])
    if ok:
        stage("split-clock",base+["ToricVojtaClockDiag.lean"],120)
    else:
        records.append(dict(name="split-clock",status="not_run_config_unavailable"))
    save("complete_no_full_search",note="Full uncompressed search deliberately not run; codec bound and prior GMP failure make it unsafe.")
if __name__=="__main__":
    try:main()
    except Exception as e:
        save("failed",error=str(e));raise
