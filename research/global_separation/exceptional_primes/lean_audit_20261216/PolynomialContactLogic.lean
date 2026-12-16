import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.Ring

namespace DOAMPolynomialContact
open Polynomial
set_option autoImplicit false
noncomputable section

variable {F : Type*} [Field F] [DecidableEq F]

def H (S : Nat) (W K : Polynomial F) : Polynomial F :=
  EuclideanDomain.gcd (X^S-1) (EuclideanDomain.gcd W K)

theorem root_criterion (S : Nat) (W K : Polynomial F) (z : F) :
    (H S W K).IsRoot z ↔ z^S=1 ∧ W.eval z=0 ∧ K.eval z=0 := by
  unfold H
  rw [Polynomial.isRoot_gcd_iff_isRoot_left_right,
    Polynomial.isRoot_gcd_iff_isRoot_left_right]
  simp [Polynomial.IsRoot, sub_eq_zero]

theorem common_root (S : Nat) (W K : Polynomial F) (z : F)
    (hz : z^S=1) (hw : W.eval z=0) (hk : K.eval z=0) :
    (H S W K).eval z=0 :=
  (root_criterion S W K z).2 ⟨hz,hw,hk⟩

theorem no_root_of_unit_gcd (S : Nat) (W K : Polynomial F)
    (hu : H S W K=1) (z : F) (hz : z^S=1)
    (hw : W.eval z=0) (hk : K.eval z=0) : False := by
  have h := common_root S W K z hz hw hk
  rw [hu, eval_one] at h
  exact one_ne_zero h

-- The next digit of the divided Frobenius defect is zero exactly when
-- the original defect is divisible by the square of the base.
theorem divided_defect (p D w : Int) (hp : p≠0)
    (h : D^2-D=p*w) : p∣w ↔ p^2∣D^2-D := by
  rw [h,pow_two,Int.mul_dvd_mul_iff_left hp]

-- The same lemma for the actual p-th power (no primality assumption needed).
theorem frobenius_digit (p D w : Int) (q : Nat) (hp : p≠0)
    (h : D^q-D=p*w) : p∣w ↔ p^2∣D^q-D := by
  rw [h,pow_two,Int.mul_dvd_mul_iff_left hp]

theorem unit_cancel_square (p D b v : Int)
    (hv : p^2∣D*v-1) : p^2∣D*b ↔ p^2∣b := by
  constructor
  · intro h
    have H := dvd_mul_of_dvd_left h v
    have E := dvd_mul_of_dvd_left hv b
    have C := dvd_sub H E
    convert C using 1 <;> ring
  · intro h
    exact dvd_mul_of_dvd_right h D

#print axioms root_criterion
#print axioms common_root
#print axioms no_root_of_unit_gcd
#print axioms divided_defect
#print axioms frobenius_digit
#print axioms unit_cancel_square
end
end DOAMPolynomialContact
