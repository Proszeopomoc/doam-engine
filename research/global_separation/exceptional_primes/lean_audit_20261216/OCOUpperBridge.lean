import Mathlib
namespace OCOUpperBridge
-- Countermodel to deriving the eta=1/8 gap from the two numerical bounds alone.
theorem numerical_obstruction (k : Nat) (hk : 0 < k) :
    ∃ c R : Nat, 0 < c ∧ 0 < R ∧ 65^(2*k) ≤ c*k^2 ∧
      R ≤ 771147*k*65^k*5^(2*k) ∧ c^7 < R^8 := by
  refine ⟨65^(2*k),65^k*5^(2*k),by positivity,by positivity,?_,?_,?_⟩
  · exact Nat.le_mul_of_pos_right _ (by positivity)
  · calc
      65^k*5^(2*k) ≤ (771147*k)*(65^k*5^(2*k)) := Nat.le_mul_of_pos_left _ (by positivity)
      _ = _ := by ring
  · have H : (65:Nat)^6 < 5^16 := by decide
    have Hk := Nat.pow_lt_pow_left H (Nat.ne_of_gt hk)
    have J := Nat.mul_lt_mul_of_pos_left Hk (show 0 < (65:Nat)^(8*k) by positivity)
    simpa only [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_add, show 2*k*7=8*k+6*k by omega, show 2*k*8=16*k by omega, show k*8=8*k by omega, show 6*k+8*k=8*k+6*k by omega] using J
#print axioms numerical_obstruction
end OCOUpperBridge
