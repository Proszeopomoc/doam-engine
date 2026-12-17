import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
namespace ForcedSupport

theorem divisor_test (p w n : ℕ) (hn : n=4+240*w) (hp : 4<p)
    (hc : Nat.Coprime p 240) : n%p=4 ↔ p∣w := by
  constructor
  · intro he
    have H := Nat.mod_add_div n p
    rw [he] at H
    exact hc.dvd_of_dvd_mul_left ⟨n/p,Nat.add_left_cancel (H.trans hn).symm⟩
  · rintro ⟨k,hk⟩
    rw [hn,hk,show 240*(p*k)=p*(240*k) by ring,Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hp

theorem first_obstruction (w B : ℕ) (hw : 1<w)
    (noSmall : ∀ p : ℕ, Nat.Prime p → p≤B → ¬p∣w) :
    ∃ p : ℕ, Nat.Prime p ∧ p∣w ∧ B<p ∧
      ∀ q : ℕ, Nat.Prime q → q<p → ¬q∣w := by
  have hp := Nat.minFac_prime (show w≠1 by omega)
  have hd := Nat.minFac_dvd w
  refine ⟨w.minFac,hp,hd,?_,?_⟩
  · exact lt_of_not_ge (fun h => noSmall _ hp h hd)
  · intro q hq hlt hdiv
    exact (not_le_of_gt hlt) (Nat.minFac_le_of_dvd hq.two_le hdiv)

theorem least_period (w p T : ℕ)
    (hmin : ∀ q : ℕ, Nat.Prime q → q<p → ¬q∣w)
    (hT : ∀ q : ℕ, Nat.Prime q → q∣T → q<p) : Nat.Coprime T w := by
  by_contra h
  change Nat.gcd T w ≠ 1 at h
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd h
  exact hmin q hq (hT q hq (dvd_trans hd (Nat.gcd_dvd_left T w)))
    (dvd_trans hd (Nat.gcd_dvd_right T w))

#print axioms divisor_test
#print axioms first_obstruction
#print axioms least_period
end ForcedSupport
