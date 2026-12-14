import Lean

/-! Conditional numerical endgame for the explicit toric height route.
This file contains no Vojta theorem, no height existence assertion,
and no external axioms. The height bound is an explicit premise. -/
namespace DOAMToricSlopeArithmetic
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

-- b is a dyadic exponent for n: 2^b <= n < 2^(b+1).
-- The upper bound b+3 for log n plus a fixed discriminant allowance
-- is justified separately in the real-height argument.
theorem dyadic_linear_margin (b : Nat) (hb : 16 ≤ b) :
    256*(b+3) ≤ 2^b := by
  obtain ⟨k,hk⟩ : ∃ k : Nat, b=16+k := ⟨b-16,by omega⟩
  subst b
  clear hb
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 16+(k+1)=16+k+1 by omega,Nat.pow_succ]
    omega

theorem constant_budget (n C : Nat) (hn : 2^37767 ≤ n)
    (hC : C ≤ 2^37761) : 64*C ≤ n := by
  have H := Nat.mul_le_mul_left 64 hC
  have E : 64*2^37761=2^37767 := by
    have H' := (Nat.pow_add 2 6 37761).symm
    simpa only [show (2:Nat)^6=64 by decide,
      show (6:Nat)+37761=37767 by decide] using H'
  rw [E] at H
  exact Nat.le_trans H hn

theorem no_height_budget_on_tail (n b C : Nat)
    (hb : 16 ≤ b) (hbn : 2^b ≤ n)
    (hn : 2^37767 ≤ n) (hC : C ≤ 2^37761)
    (hheight : n ≤ 36*(b+3+C)) : False := by
  have H := Nat.le_trans (dyadic_linear_margin b hb) hbn
  have J := constant_budget n C hn hC
  have hp : 0<n := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0<2)) hbn
  omega

end DOAMToricSlopeArithmetic
#print axioms DOAMToricSlopeArithmetic.dyadic_linear_margin
#print axioms DOAMToricSlopeArithmetic.constant_budget
#print axioms DOAMToricSlopeArithmetic.no_height_budget_on_tail
