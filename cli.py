"""Command line interface. JSON in, JSON out. Standard library only."""
import argparse, json, sys
from pathlib import Path
from doam import *
from extended import extend,extend_many
from recurrence import solve_recurrence,verify_modular,decompose
from geometry import hard_square_sieve

def read(path):return json.loads(Path(path).read_text(encoding="utf-8-sig"))
def terms(arg):return {"eq13":EQ13,"hard":HARD}[arg] if arg in ("eq13","hard") else normalize(read(arg)["terms"])
def output(obj,path=None):
    raw=json.dumps(obj,indent=2,ensure_ascii=False)+"\n"
    if path:
        with open(path,"x",encoding="utf-8") as f:f.write(raw)
    else:print(raw,end="")
def cert_from(raw):
    c=dict(raw.get("certificate",raw));c["primes"]=tuple(c["primes"]);return Certificate(**c)
def main():
    parser=argparse.ArgumentParser(description="DOAM Engine "+VERSION)
    parser.add_argument("--version",action="version",version=VERSION)
    sub=parser.add_subparsers(dest="cmd",required=True)
    for name in ("solve","batch"):
        p=sub.add_parser(name);p.add_argument("input");p.add_argument("--prime-limit",type=int,default=44);p.add_argument("--budget",type=int,default=100000);p.add_argument("--start",type=int,default=64);p.add_argument("--gate-limit",type=int,default=20000);p.add_argument("--output");p.add_argument("--multi",action="store_true")
    p=sub.add_parser("verify");p.add_argument("input");p.add_argument("certificate");p.add_argument("--budget",type=int,default=100000)
    p=sub.add_parser("recurrence");p.add_argument("input");p.add_argument("--root-bound",type=int,default=32);p.add_argument("--budget",type=int,default=100000);p.add_argument("--output")
    p=sub.add_parser("verify-recurrence");p.add_argument("input");p.add_argument("certificate");p.add_argument("--root-bound",type=int,default=32);p.add_argument("--budget",type=int,default=100000)
    p=sub.add_parser("geometry-sieve");p.add_argument("--budget",type=int,default=200000);p.add_argument("--output")
    p=sub.add_parser("value");p.add_argument("input");p.add_argument("n",type=int);p.add_argument("--modulus",type=int)
    p=sub.add_parser("check-at");p.add_argument("input");p.add_argument("n",type=int);p.add_argument("p",type=int)
    a=parser.parse_args()
    try:
        if a.cmd in ("solve","batch"):
            opts=dict(prime_limit=a.prime_limit,budget=a.budget,start=a.start,gate_limit=a.gate_limit)
            single=extend if a.multi else discover
            batch=extend_many if a.multi else discover_many
            obj=single(terms(a.input),**opts) if a.cmd=="solve" else batch([normalize(x["terms"]) for x in read(a.input)],**opts)
            output(obj,a.output)
        elif a.cmd=="verify":output(verify(terms(a.input),cert_from(read(a.certificate)),a.budget))
        elif a.cmd=="recurrence":
            r=read(a.input);output(solve_recurrence(r["coefficients"],r["initial"],a.root_bound,a.budget),a.output)
        elif a.cmd=="verify-recurrence":
            r=read(a.input);raw=read(a.certificate);c=raw.get("certificate",raw)
            if "recurrence_sha256" in c:output(verify_modular(r["coefficients"],r["initial"],c,a.budget))
            else:
                t=decompose(r["coefficients"],r["initial"],a.root_bound)
                output(verify(t,cert_from(raw),a.budget) if t else result("UNKNOWN",reason="unsupported decomposition"))
        elif a.cmd=="geometry-sieve":output(hard_square_sieve(budget=a.budget),a.output)
        elif a.cmd=="value":
            if a.modulus is None and a.n>256:raise ValueError("exact CLI output limited to n<=256; use --modulus")
            output({"value":value(terms(a.input),a.n,a.modulus)})
        else:output(check_at(terms(a.input),a.n,a.p))
        return 0
    except (ValueError,TypeError,KeyError,OSError) as exc:
        print("ERROR: "+str(exc),file=sys.stderr);return 2
if __name__=="__main__":sys.exit(main())
