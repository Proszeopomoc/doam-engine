import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

namespace ContactOrderJointCaps
set_option autoImplicit false

-- A forced prime power in one period residue also divides the index.
theorem forced_power (Q T r j : ℕ) (hQ : Q∣T)
    (hr : Q∣r) (hj : j%T=r) : Q∣j := by
  rw [← Nat.mod_add_div j T, hj]
  exact Nat.dvd_add hr (dvd_trans hQ (Nat.dvd_mul_right T (j/T)))

-- A period with only smaller prime divisors is coprime to the high component
-- at its least prime.
theorem least_high_coprime (T high p : ℕ)
    (hT : ∀ q : ℕ, Nat.Prime q → q∣T → q<p)
    (hH : ∀ q : ℕ, Nat.Prime q → q∣high → p≤q) :
    Nat.Coprime T high := by
  by_contra h
  change Nat.gcd T high ≠ 1 at h
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd h
  exact (not_lt_of_ge (hH q hq (dvd_trans hd (Nat.gcd_dvd_right T high))))
    (hT q hq (dvd_trans hd (Nat.gcd_dvd_left T high)))

theorem gcd_low_only (T low high : ℕ) (hc : Nat.Coprime T high) :
    Nat.gcd T (low*high)=Nat.gcd T low := by
  have H := Nat.gcd_mul_right_dvd_mul_gcd T low high
  rw [show Nat.gcd T high=1 from hc, mul_one] at H
  exact Nat.dvd_antisymm H (Nat.gcd_dvd_gcd_mul_right_right T low high)

theorem least_high_gcd (T low high L : ℕ)
    (hc : Nat.Coprime T high) (hl : low∣L) :
    Nat.gcd T (low*high)∣Nat.gcd T L := by
  rw [gcd_low_only T low high hc]
  exact Nat.gcd_dvd_gcd_of_dvd_right T hl

theorem least_high_order_multiple (T low high L : ℕ)
    (hc : Nat.Coprime T high) (hl : low∣L) :
    T/Nat.gcd T L ∣ T/Nat.gcd T (low*high) := by
  exact Nat.div_dvd_div_left (Nat.gcd_dvd_left T L)
    (least_high_gcd T low high L hc hl)

theorem high_component_bound (low high a b : ℕ)
    (hprod : 2^(a+b)<low*high) (hlo : low≤2^a) : 2^b<high := by
  by_contra h
  have hh : high≤2^b := Nat.le_of_not_gt h
  have H := Nat.mul_le_mul hlo hh
  rw [← pow_add] at H
  exact (not_lt_of_ge H) hprod

theorem archived_param_lower (j n : ℕ) (hn : n=4+48*j)
    (hlo : 2^37767≤n) : 2^37761<j := by
  have hpow : (2:ℕ)^37767=2^37761*64 := by
    calc
      (2:ℕ)^37767 = 2^(37761+6) := rfl
      _ = 2^37761*2^6 := pow_add 2 37761 6
      _ = 2^37761*64 := by rw [show (2:ℕ)^6=64 by decide]
  have hp : 0 < (2:ℕ)^37761 := Nat.pow_pos (by decide)
  rw [hpow,hn] at hlo
  omega

theorem stronger_high_component (low high j n : ℕ)
    (hl : low<2^21528) (hj : j=low*high) (hn : n=4+48*j)
    (hlo : 2^37767≤n) : 2^16233<high := by
  have H := archived_param_lower j n hn hlo
  rw [hj] at H
  have H' : 2^(21528+16233)<low*high := by
    rw [show 21528+16233=37761 by decide]
    exact H
  exact high_component_bound low high 21528 16233 H' (le_of_lt hl)

#print axioms forced_power
#print axioms least_high_coprime
#print axioms gcd_low_only
#print axioms least_high_gcd
#print axioms least_high_order_multiple
#print axioms high_component_bound
#print axioms archived_param_lower
#print axioms stronger_high_component
end ContactOrderJointCaps
