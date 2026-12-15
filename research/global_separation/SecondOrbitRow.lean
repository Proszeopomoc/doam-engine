import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Exact obstruction audit for deriving a second fixed linear row
from the relaxed orbital geometry and finite congruences.
No claim about all synchronized Gaussian powers. -/
namespace DOAMSecondRow

def orbitalF (a b c d : Int) : Int :=
  38*a*c+a*d-b*c-30*b*d

def readout (A B C D E G a b c d : Int) : Int :=
  A*a*c+B*a*d+C*b*c+D*b*d-E*orbitalF a b c d+G

-- Any finite-modulus coset retains four independent mixed directions.
-- This is a polynomial identity argument, not an assertion that the
-- coset consists of genuine orbital points.
theorem coset_row_rigidity
    (m a b c d A B C D E G : Int) (hm : m ≠ 0)
    (h : ∀ x y z w : Int,
      readout A B C D E G (a+m*x) (b+m*y) (c+m*z) (d+m*w)=0) :
    A=38*E ∧ B=E ∧ C= -E ∧ D= -30*E ∧ G=0 := by
  have h0 := h 0 0 0 0
  have h1 := h 1 0 0 0
  have h2 := h 0 1 0 0
  have h3 := h 0 0 1 0
  have h4 := h 0 0 0 1
  have h13 := h 1 0 1 0
  have h14 := h 1 0 0 1
  have h23 := h 0 1 1 0
  have h24 := h 0 1 0 1
  simp only [readout, orbitalF, mul_zero, mul_one, add_zero] at *
  have ha : (A-38*E)*m^2=0 := by
    linear_combination h13-h1-h3+h0
  have hb : (B-E)*m^2=0 := by
    linear_combination h14-h1-h4+h0
  have hc : (C+E)*m^2=0 := by
    linear_combination h23-h2-h3+h0
  have hd : (D+30*E)*m^2=0 := by
    linear_combination h24-h2-h4+h0
  have hm2 : m^2 ≠ 0 := pow_ne_zero 2 hm
  have A' : A=38*E := by
    have H := (mul_eq_zero.mp ha).resolve_right hm2
    omega
  have B' : B=E := by
    have H := (mul_eq_zero.mp hb).resolve_right hm2
    omega
  have C' : C= -E := by
    have H := (mul_eq_zero.mp hc).resolve_right hm2
    omega
  have D' : D= -30*E := by
    have H := (mul_eq_zero.mp hd).resolve_right hm2
    omega
  refine ⟨A',B',C',D',?_⟩
  rw [A',B',C',D'] at h0
  linear_combination h0

-- Actual local residues of U^n,V^n on n=4 mod48, n=2 mod7.
-- k=-F, so n=2k has residue 2 mod7 throughout this relaxed coset.
theorem mod7_index_gate (x y z w : Int) :
    (7:Int) ∣ -orbitalF (7*x) (4+7*y) (7*z) (1+7*w)-1 := by
  refine ⟨17-266*x*z-x-7*x*w+4*z+7*y*z+120*w+30*y+210*y*w,?_⟩
  unfold orbitalF
  ring

theorem mod7_row_rigidity (A B C D E G : Int)
    (h : ∀ x y z w : Int,
      readout A B C D E G (7*x) (4+7*y) (7*z) (1+7*w)=0) :
    A=38*E ∧ B=E ∧ C= -E ∧ D= -30*E ∧ G=0 := by
  apply coset_row_rigidity 7 0 4 0 1 A B C D E G (by decide)
  simpa only [zero_add] using h

-- Even if the two original weighted circles have their exact
-- radii, their real intersection with x+z+k=0 has no extra
-- affine linear row. The missing information is arithmetic.
theorem circle_section_rigidity
    (R k A B C D E G : ℝ) (hk : 0<k) (hkR : k<R)
    (h : ∀ x y z w : ℝ,
      x^2+y^2=1156*R^2 →
      z^2+w^2=17*R^2 →
      x+z+k=0 →
      A*x+B*y+C*z+D*w+E*k+G=0) :
    B=0 ∧ D=0 ∧ A=C ∧ (E-C)*k+G=0 := by
  have hR : 0<R := lt_trans hk hkR
  have hp := mul_pos (sub_pos.mpr hkR) (add_pos hR hk)
  have hu : 0<17*R^2-k^2 := by nlinarith [sq_nonneg R]
  have hv : 0<1156*R^2-k^2 := by nlinarith [sq_nonneg R]
  let s := Real.sqrt (17*R^2-k^2)
  let t := Real.sqrt (1156*R^2-k^2)
  let v := Real.sqrt (17*R^2)
  have hs : s^2=17*R^2-k^2 := Real.sq_sqrt hu.le
  have ht : t^2=1156*R^2-k^2 := Real.sq_sqrt hv.le
  have hsp : 0<s := Real.sqrt_pos.2 hu
  have h17 : 0≤17*R^2 := by positivity
  have hvs : v^2=17*R^2 := Real.sq_sqrt h17
  have h1 := h 0 (34*R) (-k) s (by ring) (by nlinarith only [hs]) (by ring)
  have h2 := h 0 (-(34*R)) (-k) s (by ring) (by nlinarith only [hs]) (by ring)
  have h3 := h 0 (34*R) (-k) (-s) (by ring) (by nlinarith only [hs]) (by ring)
  have h4 := h (-k) t 0 v (by nlinarith only [ht]) (by nlinarith only [hvs]) (by ring)
  have hb : B*R=0 := by nlinarith only [h1,h2]
  have hd : D*s=0 := by nlinarith only [h1,h3]
  have hB := (mul_eq_zero.mp hb).resolve_right (ne_of_gt hR)
  have hD := (mul_eq_zero.mp hd).resolve_right (ne_of_gt hsp)
  rw [hB,hD] at h1 h4
  have hac : (A-C)*k=0 := by nlinarith only [h1,h4]
  have hAC := sub_eq_zero.mp ((mul_eq_zero.mp hac).resolve_right (ne_of_gt hk))
  exact ⟨hB,hD,hAC,by nlinarith only [h1]⟩

-- A genuine independent row with a nonzero minor would permit
-- elimination of a coordinate without losing the common zero.
-- This arithmetic is valid over the Gaussian coefficient field too.
theorem cancel_coordinate {K : Type*} [CommRing K]
    (p q a b x y : K)
    (h1 : p*x+a*y=0) (h2 : q*x+b*y=0) :
    (p*b-q*a)*y=0 := by
  linear_combination p*h2-q*h1

#print axioms coset_row_rigidity
#print axioms mod7_index_gate
#print axioms mod7_row_rigidity
#print axioms circle_section_rigidity
#print axioms cancel_coordinate
end DOAMSecondRow
