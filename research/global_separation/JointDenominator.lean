import CircleContactPoint
import Mathlib.RingTheory.Coprime.Basic

/-! Exact denominator reduction for the two reflected x coordinates.
The coprimality premises at a hypothetical zero are archived
in the joint norm elimination / linear resultant audits. -/
namespace DOAMDenominator
open DOAMCircleContact
set_option autoImplicit false

theorem reduced_denominator (D C z a b : Int)
    (hc : IsCoprime D C) (h : D*a=b*(D*z+C)) : D ∣ b := by
  apply hc.dvd_of_dvd_mul_right
  refine ⟨a-b*z,?_⟩
  linear_combination -h

theorem exact_norm_factor (a b : Int) :
    (38*a-b)^2+(30*b-a)^2 =
      17*((9*a-2*b)^2+(2*a+7*b)^2) := by ring

theorem dual_norm_factor (a b : Int) :
    (38*a+b)^2+(30*b+a)^2 =
      17*((9*a+2*b)^2+(2*a-7*b)^2) := by ring

theorem dual_norm_margin (a b : Int) :
    841*(a^2+b^2) ≤ (38*a+b)^2+(30*b+a)^2 := by
  simpa only [neg_sq,sub_neg_eq_add,show 30*(-b)-a= -(30*b+a) by ring] using norm_margin a (-b)

theorem norm_upper (a b : Int) :
    (38*a-b)^2+(30*b-a)^2 ≤ 1521*(a^2+b^2) := by
  nlinarith [sq_nonneg (a+b),sq_nonneg a,sq_nonneg b]

theorem cancellation_divisibility (D E C F A B Z : Int)
    (hc : IsCoprime E F)
    (h : D*E*Z=A*C*E+B*F*D) : E ∣ B*D := by
  apply hc.dvd_of_dvd_mul_right
  refine ⟨D*Z-A*C,?_⟩
  linear_combination -h

theorem cancellation_size (D E C F A B Z : Int)
    (hD : 0<D) (hE : 0<E) (hB : B ≠ 0)
    (hc : IsCoprime E F)
    (h : D*E*Z=A*C*E+B*F*D) :
    E.natAbs ≤ B.natAbs*D.natAbs := by
  have hd := cancellation_divisibility D E C F A B Z hc h
  have hn : B*D ≠ 0 := mul_ne_zero hB (ne_of_gt hD)
  have H := Int.natAbs_le_of_dvd_ne_zero hd hn
  simpa only [Int.natAbs_mul] using H

-- With the two exact orbital norm bounds, any nonzero coefficient
-- of the larger-denominator reflection is exponentially large.
theorem orbital_cancellation_bound
    (n : Nat) (D E C F A B Z : Int)
    (hD : 0<D) (hE : 0<E) (hB : B ≠ 0)
    (hc : IsCoprime E F)
    (h : D*E*Z=A*C*E+B*F*D)
    (hu : 17*D ≤ 1521*5^n)
    (hl : 841*13^n ≤ 17*E) :
    841*13^n ≤ 1521*(B.natAbs:Int)*5^n := by
  have H := cancellation_size D E C F A B Z hD hE hB hc h
  have H' : E ≤ (B.natAbs:Int)*D := by
    have H'' : (E.natAbs:Int) ≤ ((B.natAbs*D.natAbs:Nat):Int) := by exact_mod_cast H
    simpa only [Int.natCast_mul,Int.natAbs_of_nonneg hD.le,Int.natAbs_of_nonneg hE.le] using H''
  have hb : 0≤(B.natAbs:Int) := by positivity
  calc
    841*13^n ≤ 17*E := hl
    _ ≤ 17*((B.natAbs:Int)*D) := by gcongr
    _ = (B.natAbs:Int)*(17*D) := by ring
    _ ≤ (B.natAbs:Int)*(1521*5^n) := by gcongr
    _ = 1521*(B.natAbs:Int)*5^n := by ring

#print axioms reduced_denominator
#print axioms exact_norm_factor
#print axioms dual_norm_factor
#print axioms dual_norm_margin
#print axioms norm_upper
#print axioms cancellation_divisibility
#print axioms cancellation_size
#print axioms orbital_cancellation_bound
end DOAMDenominator
