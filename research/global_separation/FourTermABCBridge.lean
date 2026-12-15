import FourTermABCCore
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace DOAMFourABC
set_option autoImplicit false
-- Abstract analytic endgame for c=2. Height normalized by degree 2,
-- radical upper bound for grouped W includes only one cofactor.
theorem log_gap (n h r : ℝ) (hn : 65536≤n)
    (hh : n*Real.log 65/2-Real.log n≤h)
    (hr : r≤n*Real.log 5/2+Real.log n+17) :
    n/4 < h-2*r := by
  have hp : 0<n := by linarith
  have hratio : Real.log 65/2-Real.log 5≥(4:ℝ)/13 := by
    have H := Real.log_le_sub_one_of_pos (show (0:ℝ)<5/13 by norm_num)
    have J : Real.log (5/13:ℝ)=2*Real.log 5-Real.log 65 := by
      rw [Real.log_div (by norm_num) (by norm_num),
          show (65:ℝ)=5*13 by norm_num,
          Real.log_mul (by norm_num) (by norm_num)]
      ring
    rw [J] at H
    linarith
  have H := Real.log_le_sub_one_of_pos (show 0<n/64 by positivity)
  have H64 := Real.log_le_sub_one_of_pos (show (0:ℝ)<64 by norm_num)
  rw [Real.log_div (ne_of_gt hp) (by norm_num)] at H
  have hlog : Real.log n≤n/64+63 := by linarith
  nlinarith [mul_nonneg (show 0≤n by linarith) (sub_nonneg.mpr hratio)]

theorem upper_from_four_abc (n h r C : ℝ) (hn : 65536≤n)
    (hh : n*Real.log 65/2-Real.log n≤h)
    (hr : r≤n*Real.log 5/2+Real.log n+17)
    (habc : h≤2*r+4*C) : n<16*C := by
  have H := log_gap n h r hn hh hr
  linarith

theorem contradiction_budget (L n h r C : ℝ) (hL : 65536≤L) (hn : L≤n)
    (hh : n*Real.log 65/2-Real.log n≤h)
    (hr : r≤n*Real.log 5/2+Real.log n+17)
    (habc : h≤2*r+4*C) (hc : 16*C≤L) : False := by
  have H := upper_from_four_abc n h r C (hL.trans hn) hh hr habc
  linarith

#print axioms log_gap
#print axioms upper_from_four_abc
#print axioms contradiction_budget
end DOAMFourABC
