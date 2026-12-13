"""Exact forced factor structure and power-residue obstruction.
Uses the previously verified CRT class; does not decide the Skolem instance.
"""
import json,sys,math,time
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from doam import HARD,powg,value,prime
sys.set_int_max_str_digits(30000)

def val(n,p):
    k=0
    while n%p==0:n//=p;k+=1
    return k

def main():
    old=json.loads(Path("block_hensel_4096.json").read_text())
    r=int(old["residue"]);L=int(old["modulus"])
    original_r,original_L=r,L
    steps=[]
    for p in (37,173):
        assert val(L,p)==1 and r%p==0
        M=p*p
        assert all(powg(z,L,M)==(1,0) for c,z in HARD)
        v=value(HARD,r,M)
        assert v%p==0
        t=(-v//p*pow(L//p,-1,p))%p
        r+=t*L;L*=p
        assert value(HARD,r,M)==0
        steps.append({"prime":p,"digit":t,"residue_mod_prime_squared":r%M})
    assert r%original_L==original_r and L%original_L==0
    ps=[p for p in range(2,1022) if prime(p)]
    forced={p:val(r,p) for p in ps if r%p==0}
    assert forced=={2:2,37:1,173:1},forced
    assert all(val(L,p)>e for p,e in forced.items())
    g=math.prod(p**e for p,e in forced.items())
    assert g==math.gcd(r,L)==25604
    m=r//g;H=L//g
    assert math.gcd(m,H)==1
    witnesses=[]
    for e in ps:
        for q in ps:
            if (q-1)%e==0 and H%q==0 and pow(m%q,(q-1)//e,q)!=1:
                witnesses.append({"exponent_prime":e,"witness_prime":q,"cofactor_residue":m%q,
                                  "power_test":pow(m%q,(q-1)//e,q)})
                break
    report={"scope":"necessary factor restrictions for every zero, assuming the preceding CRT certificate",
      "forced_valuations":forced,"forced_factor":g,"cofactor_coprime_to_all_primes_through":1021,
      "new_residue":str(r),"new_modulus":str(L),"steps":steps,
      "excluded_power_exponents_prime_divisors":[w["exponent_prime"] for w in witnesses],
      "power_witnesses":witnesses,"candidate_digits":len(str(r))}
    with open("factor_structure.json","x",encoding="utf-8") as f:json.dump(report,f,indent=2)
    print(json.dumps({k:v for k,v in report.items() if k not in ("new_residue","new_modulus","power_witnesses")},indent=2))
if __name__=="__main__":main()
