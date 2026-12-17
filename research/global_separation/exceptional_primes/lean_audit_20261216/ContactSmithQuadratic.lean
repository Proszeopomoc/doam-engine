import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace ContactSmithQuadratic
open scoped BigOperators
set_option autoImplicit false

theorem prod_le_avg_pow {I : Type*} (s : Finset I) (z : I → ℝ)
    (hs : s.Nonempty) (hz : ∀ i ∈ s, 0 ≤ z i) :
    (∏ i ∈ s, z i) ≤ ((∑ i ∈ s, z i)/(s.card:ℝ))^s.card := by
  have hc : 0 < (s.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have h := Real.geom_mean_le_arith_mean s (fun _ => 1) z
    (by simp) (by simpa using hc) hz
  simp only [Real.rpow_one, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] at h
  have hp : 0 ≤ ∏ i ∈ s, z i := Finset.prod_nonneg hz
  have h' := Real.rpow_le_rpow (Real.rpow_nonneg hp _) h hc.le
  rw [← Real.rpow_mul hp, inv_mul_cancel₀ hc.ne', Real.rpow_one, Real.rpow_natCast] at h'
  exact h'

theorem scalar_product_bound {I : Type*} (s : Finset I) (x : ℝ)
    (c t : I → ℝ) (hs : s.Nonempty)
    (hunit : ∀ i ∈ s, c i ^ 2 + t i ^ 2 = 1)
    (hsum : ∑ i ∈ s, c i = -1) :
    (∏ i ∈ s, ((x+4*c i)^2+(4*t i)^2)) ≤
      ((x^2+16)-8*x/(s.card:ℝ))^s.card := by
  have h := prod_le_avg_pow s (fun i => (x+4*c i)^2+(4*t i)^2)
    hs (fun i _ => by positivity)
  have he : (∑ i ∈ s, ((x+4*c i)^2+(4*t i)^2)) =
      (s.card:ℝ)*(x^2+16)-8*x := by
    calc
      _ = ∑ i ∈ s, ((x^2+16)+8*x*c i) := by
        apply Finset.sum_congr rfl
        intro i hi
        nlinarith only [hunit i hi]
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hsum]
        ring
  have hc : (s.card:ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hs).ne'
  rw [he] at h
  convert h using 2
  field_simp

#print axioms prod_le_avg_pow
#print axioms scalar_product_bound
end ContactSmithQuadratic
