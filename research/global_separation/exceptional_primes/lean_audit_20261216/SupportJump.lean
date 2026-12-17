import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring
namespace SupportJump
theorem lift (M p m a t : ℕ) (hm : M=m*a) (hmpos : 0<m)
    (hc : Nat.Coprime p a) (hd : m*p ∣ M*t) : M*p ∣ M*t := by
  obtain ⟨k,hk⟩ := hd
  have he : a*t=p*k := by
    apply Nat.eq_of_mul_eq_mul_left hmpos
    rw [← mul_assoc, ← hm, hk, mul_assoc]
  have ht : p ∣ t := hc.dvd_of_dvd_mul_left ⟨k,he⟩
  exact Nat.mul_dvd_mul_left M ht

theorem jump (r M digit t p m a : ℕ) (hm : M=m*a) (hmpos : 0<m)
    (hc : Nat.Coprime p a) (hd : m*p ∣ M*(t-digit))
    (hge : digit≤t) :
    ∃ k : ℕ, r+M*t=(r+M*digit)+(M*p)*k := by
  obtain ⟨k,hk⟩ := lift M p m a (t-digit) hm hmpos hc hd
  refine ⟨k,?_⟩
  rw [← hk, add_assoc, ← mul_add, Nat.add_sub_of_le hge]

theorem excluded (p x r M k : ℕ) (hp : p∣M) (hr : ¬p∣r)
    (hx : x=r+M*k) : ¬p∣x := by
  intro hd
  rw [hx] at hd
  exact hr ((Nat.dvd_add_iff_left (dvd_trans hp (Nat.dvd_mul_right M k))).mpr hd)

theorem digit_minimal (M p m a t digit : ℕ) (hm : M=m*a) (hmpos : 0<m)
    (hc : Nat.Coprime p a) (ha : 0<a) (hsmall : digit<p)
    (hd : m*p ∣ M*(digit-t)) : digit≤t := by
  by_contra h
  have H := lift M p m a (digit-t) hm hmpos hc hd
  have hp : 0<M := hm.symm ▸ Nat.mul_pos hmpos ha
  have he : p ∣ digit-t := Nat.dvd_of_mul_dvd_mul_left hp H
  have := Nat.le_of_dvd (show 0<digit-t by omega) he
  omega

#print axioms digit_minimal
#print axioms lift
#print axioms jump
#print axioms excluded
end SupportJump
