#!/usr/bin/env python3
"""Persistent owner-PC native Windows build of the exact pinned Vojta solver.
Run with Python 3.12. All files/logs on D:. No changes to Docker or other PCs.
"""
import hashlib,json,os,shutil,subprocess,sys,time,traceback
from pathlib import Path
ROOT=Path("D:/DOAM_VOJTA_BUILD")
REPO=Path("D:/DOAM_ENGINE")
TOOLS=Path("D:/AI_TOOLCHAINS")
LOG=ROOT/"local-native-build.log"
STATUS=ROOT/"local-native-status.json"
PIN="0a7d702ba75db81ba09de7600adeefcd637588c1"
MATHLIB="d13f23b723b8a846827a245b89c10fc7d3f11612"
VERSION="4.34.1"
PREFIX=TOOLS/f"lean-{VERSION}-windows"
ENV=os.environ.copy()
ENV["LEAN_NUM_THREADS"]="1"
ENV["TEMP"]=ENV["TMP"]=str(ROOT/"tmp")
ENV["MATHLIB_CACHE_DIR"]=str(ROOT/"mathlib-cache")
ENV["GIT_CONFIG_COUNT"]="1"
ENV["GIT_CONFIG_KEY_0"]="core.longpaths"
ENV["GIT_CONFIG_VALUE_0"]="true"
ENV["PATH"]=str(PREFIX/"bin")+os.pathsep+ENV["PATH"]
def stamp(): return time.strftime("%Y-%m-%dT%H:%M:%SZ",time.gmtime())
def status(stage,**extra):
    d=dict(timestamp=stamp(),stage=stage,pid=os.getpid(),source_commit=PIN,mathlib_commit=MATHLIB,lean_version=VERSION,**extra)
    temp=STATUS.with_suffix(".tmp")
    temp.write_text(json.dumps(d,indent=2)+"\n",encoding="utf-8")
    os.replace(temp,STATUS)
    print(json.dumps(d),flush=True)
def run(args,cwd=ROOT,timeout=None):
    args=[str(a) for a in args]
    print(stamp(),"RUN",args,flush=True)
    subprocess.run(args,cwd=cwd,env=ENV,check=True,timeout=timeout,stdout=sys.stdout,stderr=subprocess.STDOUT)
def output(args,cwd=ROOT):
    return subprocess.check_output([str(a) for a in args],cwd=cwd,env=ENV,text=True,encoding="utf-8",errors="replace").strip()
def sha(p):
    with p.open("rb") as f:return hashlib.file_digest(f,"sha256").hexdigest()
def main():
    ROOT.mkdir(exist_ok=True)
    TOOLS.mkdir(exist_ok=True)
    (ROOT/"tmp").mkdir(exist_ok=True)
    (ROOT/"mathlib-cache").mkdir(exist_ok=True)
    status("verify_sources")
    m=json.loads((ROOT/"source_manifest.json").read_text(encoding="utf-8"))
    assert m["commit"]==PIN and m["module_count"]==1327 and len(m["sha256"])==1327
    bad=[f for f,h in m["sha256"].items() if not (ROOT/f).is_file() or sha(ROOT/f)!=h]
    if bad: raise RuntimeError(f"source mismatch: {bad[:8]}")
    for f in ["ToricVojtaInput.lean","ToricVojtaProbe.lean","decode_toric_cut.py","audit_vojta_probe.py"]:
        shutil.copy2(REPO/"research/global_separation"/f,ROOT/f)
    print("SOURCE_HASHES_OK",len(m["sha256"]),flush=True)
    lean=PREFIX/"bin/lean.exe"
    lake=PREFIX/"bin/lake.exe"
    if not lean.is_file() or not lake.is_file():
        status("download_native_lean")
        asset=f"lean-{VERSION}-windows.zip"
        release=json.loads(output(["gh","api",f"repos/leanprover/lean4/releases/tags/v{VERSION}"]))
        a=next(x for x in release["assets"] if x["name"]==asset)
        archive=TOOLS/asset
        if not archive.is_file() or archive.stat().st_size!=a["size"]:
            run(["curl.exe","--fail","--location","--retry","3","--continue-at","-","--output",archive,a["browser_download_url"]],TOOLS)
        assert archive.stat().st_size==a["size"]
        digest=sha(archive)
        if a.get("digest"):
            assert a["digest"]=="sha256:"+digest
        print("LEAN_ARCHIVE_SHA256",digest,"official_digest",a.get("digest"),flush=True)
        status("extract_native_lean")
        run(["tar.exe","-xf",archive,"-C",TOOLS],TOOLS)
    assert lean.is_file() and lake.is_file()
    status("check_toolchain")
    ver=output([lean,"--version"])
    print(ver,flush=True)
    assert VERSION in ver
    print(output([lake,"--version"]),flush=True)
    status("resolve_mathlib")
    # Keep any existing local build; Lake checks dependency hashes.
    run([lake,"update"])
    got=output(["git","-C",ROOT/".lake/packages/mathlib","rev-parse","HEAD"])
    assert got==MATHLIB,got
    status("mathlib_cache")
    run([lake,"exe","cache","get"])
    status("build_problem")
    run([lake,"build","OAI.NumberTheory.EffectiveVojta.Problem"])
    lib=ROOT/".lake/build/lib/lean"
    lib.mkdir(parents=True,exist_ok=True)
    status("typecheck_concrete_input")
    run([lake,"env",lean,"-o",lib/"ToricVojtaInput.olean","ToricVojtaInput.lean"])
    run([sys.executable,"decode_toric_cut.py"])
    status("build_actual_solver")
    run([lake,"build","OAI.NumberTheory.EffectiveVojta.Main"])
    status("run_bounded_probe")
    for name in ("toric_accepted_cut.txt","toric_negative_control_accepted.txt","toric_accepted_cut_report.json"):
        f=ROOT/name
        if f.exists(): f.rename(ROOT/(name+"."+str(time.time_ns())+".previous"))
    probe=ROOT/"toric-probe.check.log"
    with probe.open("w",encoding="utf-8") as f:
        subprocess.run([str(lake),"env",str(lean),"ToricVojtaProbe.lean"],cwd=ROOT,env=ENV,stdout=f,stderr=subprocess.STDOUT,check=True,timeout=1800)
    print(probe.read_text(encoding="utf-8",errors="replace"),flush=True)
    run([sys.executable,"audit_vojta_probe.py",probe])
    if (ROOT/"toric_accepted_cut.txt").is_file():
        run([sys.executable,"decode_toric_cut.py","--cut-file","toric_accepted_cut.txt","--output","toric_accepted_cut_report.json"])
        status("candidate_cut_returned_not_geometry_certified")
    else:
        text=probe.read_text(encoding="utf-8",errors="replace")
        assert "NO_CANDIDATE_IN_16_STEPS" in text,"no recognizable outcome"
        status("bounded_probe_no_candidate")
if __name__=="__main__":
    with LOG.open("a",encoding="utf-8",buffering=1) as log:
        sys.stdout=log;sys.stderr=log
        try:main()
        except BaseException as e:
            traceback.print_exc()
            status("failed",error=str(e))
            sys.exit(1)
