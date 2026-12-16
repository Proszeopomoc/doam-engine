import Lean
namespace OrbitalPrimitiveCore
def step (p : Int × Int) : Int × Int :=
 ((2*p.1+p.2)%1139,(2*p.2-p.1)%1139)
def advance (n : Nat) (p : Int × Int) : Int × Int :=
 match n with
 | 0 => p
 | n+1 => advance n (step p)
def phase (j : Nat) := advance (48*j) (1132,1115)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finite_certificate :
 (List.range 187).all (fun j =>
  let (a,b) := phase j
  decide (Int.gcd (Int.gcd (38*a-b) (30*b-a)) 1139 = 1)) = true := by native_decide
theorem period_certificate : phase 187 = phase 0 := by native_decide
theorem determinant_divisor (a b h l g r s A B : Int)
 (hh : h=38*a-b) (hl : l=30*b-a)
 (ha : r*a+s*b=1) (hg : h=g*A) (hj : l=g*B) :
 1139=g*(r*(30*A+B)+s*(A+38*B)) := by
  have e1 : 30*h+l=1139*a := by omega
  have e2 : h+38*l=1139*b := by omega
  clear hh hl
  grind
#print axioms finite_certificate
#print axioms period_certificate
#print axioms determinant_divisor
end OrbitalPrimitiveCore
