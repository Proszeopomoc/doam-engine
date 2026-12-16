import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
namespace DOAMGeneralDrift
set_option autoImplicit false
open scoped BigOperators

theorem power_return {R : Type*} [CommRing R] (x : R) (p T h d r : Nat)
    (hp : (p:R) ∣ x^T-1) : (p^(h+1):R) ∣ x^(r+T*p^h*d)-x^r := by
  have H := dvd_sub_pow_of_dvd_sub (R:=R) (p:=p) (a:=x^T) (b:=1) hp h
  simp only [one_pow] at H
  have H' : (p^(h+1):R) ∣ ((x^T)^(p^h))^d-1 := by
    induction d with
    | zero => simp
    | succ d ih =>
      have E : ((x^T)^(p^h))^(d+1)-1 = (((x^T)^(p^h))^d-1)*((x^T)^(p^h)) + (((x^T)^(p^h))-1) := by
        rw [pow_succ]
        ring
      rw [E]
      exact dvd_add (dvd_mul_of_dvd_left ih _) H
  have E : x^(r+T*p^h*d)-x^r = x^r*(((x^T)^(p^h))^d-1) := by
    rw [pow_add x r (T*p^h*d),pow_mul x (T*p^h) d,pow_mul x T (p^h)]
    ring
  rw [E]
  exact dvd_mul_of_dvd_right H' _

theorem additive_readout {R : Type*} [CommRing R] (l : R →+ Int) (q : Nat) (x : R)
    (h : (q:R) ∣ x) : (q:Int) ∣ l x := by
  obtain ⟨y,hy⟩ := h
  refine ⟨l y,?_⟩
  rw [hy,← nsmul_eq_mul,map_nsmul,nsmul_eq_mul]

def F {R : Type*} [CommRing R] (l : R →+ Int) (x : R) (a b : Int) (j : Nat) : Int := a+b*j+l (x^j)

theorem drift_return {R : Type*} [CommRing R] (l : R →+ Int) (x : R) (a b : Int)
    (p T h d r : Nat) (hp : (p:R) ∣ x^T-1) :
    (p:Int)^(h+1) ∣ F l x a b (r+T*p^h*d)-F l x a b r-b*(T*p^h*d:Nat) := by
  have H := additive_readout l (p^(h+1)) _ (by simpa only [Nat.cast_pow] using power_return x p T h d r hp)
  rw [map_sub] at H
  push_cast at H
  convert H using 1 <;> unfold F <;> push_cast <;> ring

theorem coefficient_sum (p h t : Nat) (s : Finset Int) (c : Int → Int)
    (hb : ∀ a ∈ s, (p:Int) ∣ a-1) :
    (p:Int)^(h+1) ∣ ∑ a ∈ s, c a*(a^(p^h*t)-1) := by
  apply Finset.dvd_sum
  intro a ha
  have H := power_return a p 1 h t 0 (by simpa using hb a ha)
  simp only [zero_add,one_mul,pow_zero] at H
  exact dvd_mul_of_dvd_right H _

theorem separator (p h t : Nat) (s : Finset Int) (c : Int → Int)
    (hp : p≠0) (ht : ¬ (p:Int) ∣ (t:Int))
    (hb : ∀ a ∈ s, (p:Int) ∣ a-1) :
    (p^h*t:Int)+∑ a ∈ s,c a*(a^(p^h*t)-1) ≠ 0 := by
  intro hz
  have H := coefficient_sum p h t s c hb
  have H' : (p:Int)^(h+1) ∣ (p^h*t:Int) := by
    have E : (p^h*t:Int) = -(∑ a ∈ s,c a*(a^(p^h*t)-1)) := by omega
    rw [E]
    exact dvd_neg.mpr H
  rw [pow_succ] at H'
  have Hpow : (p:Int)^h≠0 := pow_ne_zero _ (by exact_mod_cast hp)
  apply ht
  exact (Int.mul_dvd_mul_iff_left Hpow).mp H'

#print axioms power_return
#print axioms additive_readout
#print axioms drift_return
#print axioms coefficient_sum
#print axioms separator
end DOAMGeneralDrift
namespace DOAMGeneralDrift
set_option autoImplicit false
open scoped BigOperators

theorem separator_all (p n : Nat) (s : Finset Int) (c : Int → Int)
    (hp : 1<p) (hn : 0<n) (hb : ∀ a ∈ s, (p:Int) ∣ a-1) :
    (n:Int)+∑ a ∈ s,c a*(a^n-1) ≠ 0 := by
  obtain ⟨h,t,ht,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p (by omega)
  have ht' : ¬ (p:Int) ∣ (t:Int) := by exact_mod_cast ht
  rw [he]
  push_cast
  exact separator p h t s c (by omega) ht' hb

#print axioms separator_all
end DOAMGeneralDrift
