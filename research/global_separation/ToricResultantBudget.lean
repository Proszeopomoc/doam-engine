import Lean

/-! Arithmetic of the explicit Matveev resultant budget.
This module proves the integer comparisons ONLY. The analytic
elimination and classical logarithmic theorem are not Lean premises
of a claimed unconditional sequence theorem. -/
namespace DOAMResultantBudget
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 10000

theorem matveev_prefactor :
    (3:Nat)*30^6*3^6 < 2^42 := by decide +kernel

theorem parameter_exponents :
    42+202+7+103+310 < 670 ∧
    670+1+100=771 ∧ 775<1024 ∧ 1024<37767 := by decide

theorem integer_budget_margin (b : Nat) (hb : 1024≤b) :
    2^775*(b+4)<2^b := by
  obtain ⟨k,hk⟩ : ∃ k : Nat, b=1024+k := ⟨b-1024,by omega⟩
  subst b
  clear hb
  induction k with
  | zero =>
    have H : (1024+4:Nat)<2^249 := by decide +kernel
    have J' : (2:Nat)^775*(1024+4)<2^775*2^249 :=
      Nat.mul_lt_mul_of_pos_left H (Nat.pow_pos (by decide : 0<2))
    rw [← Nat.pow_add] at J'
    exact J'
  | succ k ih =>
    have H : 1024+(k+1)+4≤2*(1024+k+4) := by omega
    have J := Nat.mul_le_mul_left (2^775) H
    calc
      _ ≤ 2^775*(2*(1024+k+4)) := J
      _ = 2*(2^775*(1024+k+4)) := by ac_rfl
      _ < 2*2^(1024+k) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 2^(1024+(k+1)) := by
        rw [show 1024+(k+1)=1024+k+1 by omega,Nat.pow_succ,Nat.mul_comm]

theorem no_tail_with_budget (n b : Nat)
    (hb : 1024≤b) (hbn : 2^b≤n)
    (hbound : n<2^775*(b+4)) : False := by
  have H := integer_budget_margin b hb
  omega

end DOAMResultantBudget
#print axioms DOAMResultantBudget.matveev_prefactor
#print axioms DOAMResultantBudget.parameter_exponents
#print axioms DOAMResultantBudget.integer_budget_margin
#print axioms DOAMResultantBudget.no_tail_with_budget
