import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring
namespace ForcedOrbit
theorem phase (j r T M k : ℕ) (h : j=r+M*k) (hd : T∣M) :
    j%T=r%T := by
  obtain ⟨v,hv⟩ := hd
  rw [h,hv,mul_assoc,Nat.add_mul_mod_self_left]

theorem excludePrime (p T j r : ℕ) (C : ℕ → ℤ)
    (hp : j%T=r) (hz : (p:ℤ) ∣ 4+48*(j:ℤ)+C (j%T))
    (hn : ¬ (p:ℤ) ∣ 4+C r) : ¬ p∣j := by
  intro hd
  obtain ⟨k,hk⟩ := hd
  rw [hp] at hz
  apply hn
  obtain ⟨z,hz⟩ := hz
  refine ⟨z-48*(k:ℤ), ?_⟩
  have he : 4+C r = (p:ℤ)*z-48*(j:ℤ) := by omega
  rw [he,hk,Nat.cast_mul]
  ring

theorem least_gcd (T w : ℕ) (hc : Nat.Coprime T w) :
    Nat.gcd T (5*w)=Nat.gcd T 5 := by
  have H := Nat.gcd_mul_right_dvd_mul_gcd T 5 w
  rw [show Nat.gcd T w=1 from hc, mul_one] at H
  exact Nat.dvd_antisymm H (Nat.gcd_dvd_gcd_mul_right_right T 5 w)
#print axioms phase
#print axioms excludePrime
#print axioms least_gcd
end ForcedOrbit
