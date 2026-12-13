"""Verify the finite hypotheses for the enormous CRT step and chord identity.
Does not calculate axis residues at the enormous indices.
"""
import json,sys,math,time
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from doam import mul,powg,norm
from critical_axis import axis_root
from fractions import Fraction
if hasattr(sys,"set_int_max_str_digits"):sys.set_int_max_str_digits(0)

def add(a,b):return (a[0]+b[0],a[1]+b[1])
def sub(a,b):return (a[0]-b[0],a[1]-b[1])
def Q(k):return mul((4,-1),powg((4,7),2*k))
def W(k):return add(mul((34,0),powg((8,1),2*k)),Q(k))

def main():
    start=time.perf_counter()
    base=Path(__file__).resolve().parent
    data=json.loads((base/"factor_structure.json").read_text())
    r=int(data["new_residue"]);L=int(data["new_modulus"])
    assert 0<r<L and r%48==4 and L%48==0 and L%4==0
    k0=r//2;h=L//2;e=0;m=h
    while m%5==0:e+=1;m//=5
    assert m%2==0 and h==2*5**e*(m//2) and h%5**(e+1)!=0
    t=h//25;assert h==25*t and t>=32 and e+1<=2*k0
    j=next(j for j in range(10) if k0+j*h>=110*t)
    assert j==4 and k0+4*h>=110*t>k0+3*h
    assert 169**110>2*65**135
    assert 12870*32<2**32
    p,I=axis_root((2,-1),e+1);lam=pow(4+7*I,2,p)
    assert pow(lam,h,p)==1
    bracket=(k0*(pow(lam,h,p)-1)-h)%p
    assert bracket!=0
    for j1 in range(20):
        k=k0+j1*h
        assert (k*(pow(lam,h,p)-1)-h)%p==bracket
    # The relative rotating chord formula does not assume a shared ray.
    checks=0
    for k in (0,1,2,10,48,100,256):
        for d in (0,1,2,3,7,24,48,100):
            a=powg((8,1),2*d);b=powg((4,7),2*d)
            delta=sub(W(k+d),mul(a,W(k)))
            assert delta==mul(sub(b,a),Q(k))
            assert norm(delta)==17*65**(2*k)*norm(sub(b,a))
            checks+=1
    out={"scope":"exact finite hypotheses for generic theorem; CRT bound itself is the existing Python certificate, not a fully Lean-reflected CRT proof",
      "source":"factor_structure.json","candidate_step_digits":len(str(L)),
      "half_step_digits":len(str(h)),"v5_half_step":e,
      "half_step_mod_625":h%625,"lambda_mod_625":lam%625,
      "lambda_power_mod_625":pow(lam,h,625),"bracket_mod_625":bracket,
      "k0_over_h_approx":float(Fraction(k0,h)),
      "first_pair_start_0_based":j,"first_pair_start_1_based":j+1,
      "growth_condition":"h=25*t, t>=32, k>=110*t",
      "all_growth_hypotheses_verified_by_exact_integer_arithmetic":True,
      "chord_exact_checks":checks,"seconds":time.perf_counter()-start}
    with (base/"general_neighbor_results.json").open("x",encoding="utf-8") as f:json.dump(out,f,indent=2)
    print(json.dumps(out,indent=2))
if __name__=="__main__":main()
