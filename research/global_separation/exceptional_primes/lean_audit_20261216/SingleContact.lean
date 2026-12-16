import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Prime.Basic
namespace DOAMSingleContact
set_option autoImplicit false

theorem coprime_orders (p S G : Nat) (hs : S ∣ p+1) (hg : G ∣ p-1) (hp : 1<p) (ho : G%2=1) : Nat.Coprime S G := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have h1 := Nat.dvd_trans (Nat.gcd_dvd_left S G) hs
  have h2 := Nat.dvd_trans (Nat.gcd_dvd_right S G) hg
  have h3 := Nat.dvd_sub h1 h2
  rw [show p+1-(p-1)=2 by omega] at h3
  rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp h3 with h|h
  · exact h
  · have H := Nat.gcd_dvd_right S G
    rw [h] at H
    omega

theorem first_order (p t : Int) (m : Nat) : p^2 ∣ (1+p*t)^m-1-(m:Int)*p*t := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨k*(1+p*t)+(m:Int)*t^2,?_⟩
    have he : (1+p*t)^m=1+(m:Int)*p*t+p^2*k := by omega
    rw [pow_succ,he,Nat.cast_succ]
    ring

theorem unit_lift (p t v : Int) (m : Nat) (hp : p≠0)
    (hi : p∣(m:Int)*v-1) (h : p^2∣(1+p*t)^m-1) : p∣t := by
  have h1 := first_order p t m
  have h2 := Int.dvd_sub h h1
  have h3 : p^2∣p*((m:Int)*t) := by convert h2 using 1 <;> ring
  have h4 : p∣(m:Int)*t := by
    rw [pow_two,Int.mul_dvd_mul_iff_left hp] at h3
    exact h3
  have h5 : p ∣ ((m:Int)*t)*v := by
    obtain ⟨ k,hk ⟩ := h4
    refine ⟨ k*v,?_ ⟩
    rw [hk]; ring
  have h6 : p ∣ ((m:Int)*v-1)*t := by
    obtain ⟨ k,hk ⟩ := hi
    refine ⟨ k*t,?_ ⟩
    rw [hk]; ring
  have h7 := Int.dvd_sub h5 h6
  convert h7 using 1 <;> ring

theorem combined_contact (p D v : Int) (G m : Nat) (hp : p≠0)
    (hm : Even m) (hi : p∣(m:Int)*v-1) :
    (p∣D^G+1 ∧ p^2∣D^(G*m)-1) ↔ p^2∣D^G+1 := by
  constructor
  · rintro ⟨hk,hw⟩
    obtain ⟨t,ht⟩ := hk
    have he : D^G = -(1+p*(-t)) := by
      calc
        D^G = (D^G+1)-1 := by ring
        _ = -(1+p*(-t)) := by rw [ht]; ring
    have hh : p^2∣(1+p*(-t))^m-1 := by
      rw [pow_mul,he,hm.neg_pow] at hw
      exact hw
    obtain ⟨c,hc⟩ := unit_lift p (-t) v m hp hi hh
    refine ⟨-c,?_⟩
    rw [ht,show t=-(p*c) by omega]
    ring
  · intro h
    obtain ⟨t,ht⟩ := h
    constructor
    · refine ⟨p*t,?_⟩
      rw [ht]; ring
    · have he : D^G = -(1+p*(-p*t)) := by
        calc
          D^G = (D^G+1)-1 := by ring
          _ = -(1+p*(-p*t)) := by rw [ht]; ring
      rw [pow_mul,he,hm.neg_pow]
      have h1 := first_order p (-p*t) m
      have h2 : p^2∣(m:Int)*p*(-p*t) := by
        refine ⟨-(m:Int)*t,?_⟩; ring
      have h3 := Int.dvd_add h1 h2
      convert h3 using 1 <;> ring

#print axioms coprime_orders
#print axioms first_order
#print axioms unit_lift
#print axioms combined_contact
end DOAMSingleContact
