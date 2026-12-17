import Mathlib.Data.Nat.GCD.Basic
namespace Joint65Parity

theorem gap (m k : ℕ) (even : 2 ∣ m) (contact : 65^(k+1) ∣ m)
    (bound : m < 80*65^k) : m=0 := by
  have hc : Nat.Coprime 2 (65^(k+1)) :=
    (show Nat.Coprime 2 65 by decide).pow_right _
  have hd := hc.mul_dvd_of_dvd_of_dvd even contact
  by_contra hn
  have H := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd
  rw [pow_succ] at H
  omega

theorem representative (h k m : ℕ) (hk : 0<k)
    (even : 2 ∣ m) (bound : m < 80*65^k)
    (contact : 65^(min h (2*k)) ∣ m)
    (exactDepth : m=0 → h≤2*k) :
    2*h≤2*k ∨ (m=0 ∧ h≤2*k) := by
  by_cases le : h≤k
  · left; omega
  have hd : 65^(k+1) ∣ m :=
    dvd_trans (pow_dvd_pow 65 (show k+1≤min h (2*k) by omega)) contact
  have hz := gap m k even hd bound
  exact Or.inr ⟨hz,exactDepth hz⟩

#print axioms gap
#print axioms representative
theorem dyadic (n : ℕ) (hn : 0<n) :
    ∃ t : ℕ, 2^t ≤ n ∧ n < 2*2^t := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n=0
    · exact ⟨0, by simp [h]⟩
    obtain ⟨t,ht,hu⟩ := ih (by omega)
    by_cases hb : n+1 < 2*2^t
    · exact ⟨t, by omega, hb⟩
    exact ⟨t+1, by rw [pow_succ]; omega, by rw [pow_succ]; omega⟩

theorem dyadic_witness (n : ℕ) (hn : 0<n) (b : ℕ → ℕ)
    (hmatch : ∀ h : ℕ, h≤n → n<65^h → b h=n) :
    ∃ t : ℕ, b (2^t)=n ∧ 2^t≤n ∧ n<2*2^t := by
  have large : ∀ h : ℕ, 2*h<65^h := by
    intro h
    induction h with
    | zero => decide
    | succ h ih => rw [pow_succ]; omega
  obtain ⟨t,ht,hu⟩ := dyadic n hn
  exact ⟨t,hmatch _ ht (lt_trans hu (large _)),ht,hu⟩

#print axioms dyadic
#print axioms dyadic_witness
end Joint65Parity
