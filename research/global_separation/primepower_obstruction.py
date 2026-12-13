"""Prime-power cofactor obstruction: exact finite certificate."""
import json,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from doam import HARD,mul,powg,value,factors,prime

def conjugate(z):return z[0],-z[1]
def correction(n,reflect=False):
    return sum(2*mul(c,powg(conjugate(z) if reflect else z,n))[0] for c,z in HARD)

def main():
    S=correction(4);R=correction(4,True)
    assert S==228716==4*57179
    assert R==243500==4*5**3*487
    assert prime(57179) and prime(487)
    assert 57179%4==3 and 487%4==3 and 5%4==1
    assert 487%12==7 and 7*7%12==1
    assert all(powg(z,16,17)==(1,0) for c,z in HARD)
    assert all(powg(z,48,48)==(1,0) for c,z in HARD)
    assert [n for n in range(48) if value(HARD,n,48)==0]==[4]
    assert S%17==15
    assert 57179%17==8
    residues=sorted({4*pow(8,2*j,17)%17 for j in range(4)})
    assert pow(8,8,17)==1 and 2 not in residues
    # General Frobenius: z^(p^e) = z or conjugate(z) mod p,
    # reflecting exactly for p=3 mod 4 and odd e.
    tests=0
    for p in (3,5,7,11,13,17,19,23,487,57179):
        for e in range(1,7):
            n=4*p**e
            assert value(HARD,n,p)==correction(4,p%4==3 and e%2==1)%p
            tests+=1
    report={"scope":"all n=4*p^e, p odd prime, e>=1; mathematical proof in UPPER_ROUTES.md",
        "correction":S,"correction_reflected":R,"factorization":factors(S),
        "reflected_factorization":factors(R),"possible_even_exponent_prime":57179,
        "possible_odd_exponent_prime":487,"required_mod17":2,
        "even_exponent_mod17_residues":residues,"frobenius_identity_tests":tests}
    with open("primepower_obstruction_results.json","x",encoding="utf-8") as f:json.dump(report,f,indent=2)
    print(json.dumps(report,indent=2))
if __name__=="__main__":main()
