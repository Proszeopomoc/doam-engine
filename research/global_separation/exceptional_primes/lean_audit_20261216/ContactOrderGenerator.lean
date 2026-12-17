import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

namespace ContactOrderGenerator
set_option autoImplicit false

-- Imaginary components of U*V and U*conj(V).
theorem angular_sum_difference {R : Type*} [CommRing R] (a b c d : R) :
    (a*d+b*c)+(-a*d+b*c)=2*(b*c) ∧
    (a*d+b*c)-(-a*d+b*c)=2*(a*d) := by
  constructor <;> ring

-- In residue characteristic different from 2, and with nonzero norms,
-- the two product-imaginary constraints are exactly the two branches.
theorem angular_two_branches {K : Type*} [Field K]
    (a b c d : K) (h2 : (2:K) ≠ 0)
    (hu : a ≠ 0 ∨ b ≠ 0) (hv : c ≠ 0 ∨ d ≠ 0) :
    (a*d+b*c=0 ∧ -a*d+b*c=0) ↔
      ((b=0 ∧ d=0) ∨ (a=0 ∧ c=0)) := by
  constructor
  · intro h
    obtain ⟨h1,h2'⟩ := h
    have H := angular_sum_difference a b c d
    have hs : (2:K)*(b*c)=0 := by rw [← H.1, h1, h2']; simp
    have ht : (2:K)*(a*d)=0 := by rw [← H.2, h1, h2']; simp
    have hbc : b*c=0 := (mul_eq_zero.mp hs).resolve_left h2
    have had : a*d=0 := (mul_eq_zero.mp ht).resolve_left h2
    rcases mul_eq_zero.mp hbc with hb | hc
    · have ha : a≠0 := hu.resolve_right (by simp [hb])
      exact Or.inl ⟨hb,(mul_eq_zero.mp had).resolve_left ha⟩
    · have hd : d≠0 := hv.resolve_left (by simp [hc])
      exact Or.inr ⟨(mul_eq_zero.mp had).resolve_right hd,hc⟩
  · rintro (⟨hb,hd⟩ | ⟨ha,hc⟩)
    · simp [hb,hd]
    · simp [ha,hc]

-- Every proper divisor of d is contained in a maximal proper divisor d/q.
-- Division-free form, convenient for an integer certificate.
theorem proper_factor_cover (s d : ℕ) (h : s ∣ d) (hne : s ≠ d) :
    ∃ q e : ℕ, Nat.Prime q ∧ d=q*e ∧ s∣e := by
  obtain ⟨k,hk⟩ := h
  have hk1 : k≠1 := by
    intro h1
    apply hne
    rw [hk,h1,mul_one]
  obtain ⟨q,hq,hqk⟩ := Nat.exists_prime_and_dvd hk1
  obtain ⟨v,hv⟩ := hqk
  refine ⟨q,s*v,hq,?_,⟨v,rfl⟩⟩
  rw [hk,hv]
  ring

-- Once all possible prime powers divide a certified envelope J,
-- the archived index lower bound can contradict it.
theorem envelope_exclusion (j J n L : ℕ)
    (hJ : 0<J) (hd : j∣J) (hn : n=4+48*j)
    (hlo : L≤n) (hhi : 4+48*J<L) : False := by
  have hj : j≤J := Nat.le_of_dvd hJ hd
  omega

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

theorem concrete_high_component (low high j n : ℕ)
    (hl : low < 2^23952) (hj : j=low*high) (hn : n=4+48*j)
    (hlo : 2^37767≤n) : 2^13809<high := by
  have H := archived_param_lower j n hn hlo
  rw [hj] at H
  have H' : 2^(23952+13809)<low*high := by
    rw [show 23952+13809=37761 by decide]
    exact H
  exact high_component_bound low high 23952 13809 H' (le_of_lt hl)

#print axioms high_component_bound
#print axioms archived_param_lower
#print axioms concrete_high_component
#print axioms angular_sum_difference
#print axioms angular_two_branches
#print axioms proper_factor_cover
#print axioms envelope_exclusion
end ContactOrderGenerator
