"""Generate kernel-checkable examples of the joint-axis theorem.
This is a finite proof demonstration, not an all-index search.
Run from the repo root. No external dependencies.
"""
import json,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from critical_axis import axis_root
from doam import value,HARD

def cert(n):
    assert n>=4 and n%2==0
    k=n//2
    P,I=axis_root((2,-1),n);Q,J=axis_root((3,2),n)
    E=(4-I)*pow(4+7*I,n,P)%P
    a=-I*(k+E)%P;b=-J*k%Q
    M=P*Q;r=(a+P*((b-a)*pow(P,-1,Q)%Q))%M
    if 2*r>M:r-=M
    R=65**k
    assert (r+I*(k+E))%P==0 and (r+J*k)%Q==0
    assert -M<=2*r<=M
    assert abs(r)<29*R or abs(r)>39*R
    assert value(HARD,n)!=0
    return {"n":n,"k":k,"I":str(I),"J":str(J),"r":str(r),
            "side":"inside_inner_radius" if abs(r)<29*R else "outside_outer_radius"}

def main():
    rows=[cert(n) for n in (4,52,100)]
    lean=["import JointAxisCore","set_option maxHeartbeats 10000000",
          "set_option maxRecDepth 20000","set_option exponentiation.threshold 2048",
          "namespace DOAMJointAxis","open GlobalSeparation",""]
    for row in rows:
        n,k,I,J,r=[row[x] for x in ("n","k","I","J","r")]
        lean += [
          f"theorem certificate_{n} : hard (2*{k}) ≠ 0 := by",
          f"  apply hard_nonzero_of_axis {k} (by decide) ({I}) ({J}) ({r}) <;> decide",
          f"#print axioms DOAMJointAxis.certificate_{n}",""]
    lean+=["end DOAMJointAxis",""]
    base=Path("research/global_separation")
    (base/"JointAxisExamples.lean").write_text("\n".join(lean),encoding="utf-8")
    (base/"joint_axis_examples.json").write_text(json.dumps(rows,indent=2)+"\n",encoding="utf-8")
    print([(r["n"],r["side"]) for r in rows])
if __name__=="__main__":main()
