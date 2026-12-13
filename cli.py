"""Command line interface. JSON in, JSON out. Standard library only."""
import argparse, json, sys
from pathlib import Path
from doam import *

def read(path):return json.loads(Path(path).read_text(encoding="utf-8-sig"))
def terms(arg):return {"eq13":EQ13,"hard":HARD}[arg] if arg in ("eq13","hard") else normalize(read(arg)["terms"])
def output(obj,path=None):
    raw=json.dumps(obj,indent=2,ensure_ascii=False)+"\n"
    if path:
        with open(path,"x",encoding="utf-8") as f:f.write(raw)
    else:print(raw,end="")
def main():
    parser=argparse.ArgumentParser(description="DOAM Engine "+VERSION)
    parser.add_argument("--version",action="version",version=VERSION)
    sub=parser.add_subparsers(dest="cmd",required=True)
    for name in ("solve","batch"):
        p=sub.add_parser(name);p.add_argument("input");p.add_argument("--prime-limit",type=int,default=44);p.add_argument("--budget",type=int,default=100000);p.add_argument("--start",type=int,default=64);p.add_argument("--gate-limit",type=int,default=20000);p.add_argument("--output")
    p=sub.add_parser("verify");p.add_argument("input");p.add_argument("certificate");p.add_argument("--budget",type=int,default=100000)
    p=sub.add_parser("value");p.add_argument("input");p.add_argument("n",type=int);p.add_argument("--modulus",type=int)
    p=sub.add_parser("check-at");p.add_argument("input");p.add_argument("n",type=int);p.add_argument("p",type=int)
    a=parser.parse_args()
    try:
        if a.cmd in ("solve","batch"):
            opts=dict(prime_limit=a.prime_limit,budget=a.budget,start=a.start,gate_limit=a.gate_limit)
            obj=discover(terms(a.input),**opts) if a.cmd=="solve" else discover_many([normalize(x["terms"]) for x in read(a.input)],**opts)
            output(obj,a.output)
        elif a.cmd=="verify":
            c=read(a.certificate);c=c.get("certificate",c);c=dict(c);c["primes"]=tuple(c["primes"])
            output(verify(terms(a.input),Certificate(**c),a.budget))
        elif a.cmd=="value":
            if a.modulus is None and a.n>256:raise ValueError("exact CLI output limited to n<=256; use --modulus")
            output({"value":value(terms(a.input),a.n,a.modulus)})
        else:output(check_at(terms(a.input),a.n,a.p))
        return 0
    except (ValueError,TypeError,KeyError,OSError) as exc:
        print("ERROR: "+str(exc),file=sys.stderr);return 2
if __name__=="__main__":sys.exit(main())
