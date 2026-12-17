import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace ContactSmithHeight
set_option autoImplicit false

-- Homogeneous alternating geometric polynomial of degree 2m.
def oddFactor (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | m+1 => x^2 * oddFactor x m + 4^(2*m+1) * (4-x)

theorem odd_factor_identity (x : ℝ) (m : ℕ) :
    (x+4) * oddFactor x m = x^(2*m+1) + 4^(2*m+1) := by
  induction m with
  | zero => norm_num [oddFactor]
  | succ m ih =>
    have he : 2*(m+1)+1 = (2*m+1)+2 := by omega
    rw [he, pow_add x (2*m+1) 2, pow_add (4:ℝ) (2*m+1) 2]
    change (x+4)*(x^2*oddFactor x m + 4^(2*m+1)*(4-x)) =
      x^(2*m+1)*x^2 + 4^(2*m+1)*4^2
    calc
      _ = x^2*((x+4)*oddFactor x m) + 4^(2*m+1)*(16-x^2) := by ring
      _ = _ := by rw [ih]; ring

-- Uniform lower bound; no exceptional x=-4 and no division by x+4.
theorem odd_factor_lower (x : ℝ) (m : ℕ) :
    (4:ℝ)^(2*m) ≤ 2*oddFactor x m := by
  induction m with
  | zero => norm_num [oddFactor]
  | succ m ih =>
    have he : 2*(m+1) = 2*m+2 := by omega
    rw [he, pow_add]
    change (4:ℝ)^(2*m)*4^2 ≤
      2*(x^2*oddFactor x m + 4^(2*m+1)*(4-x))
    rw [pow_add]
    have h1 := mul_le_mul_of_nonneg_left ih (sq_nonneg x)
    have h2 := mul_nonneg (show 0 ≤ (4:ℝ)^(2*m) by positivity) (sq_nonneg (x-4))
    nlinarith only [h1,h2]

-- The exact scalar-square identity behind the quadratic compression.
theorem scalar_square (x c s : ℝ) (h : c^2+s^2=1) :
    (x+4*c)^2+(4*s)^2=x^2+16+8*x*c := by
  nlinarith only [h]

#print axioms odd_factor_identity
#print axioms odd_factor_lower
#print axioms scalar_square
end ContactSmithHeight
