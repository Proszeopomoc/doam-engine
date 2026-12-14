import HardABCBridge

/-! Exact arithmetic test of a weak orbital separation criterion.
This is not an unconditional upper bound. The sole unproved orbital
inequality is a visible hypothesis of orbital_upper_from_gap. -/

namespace DOAMOrbitalUpper
open GlobalSeparation

def orbitalX (k : Nat) : Int :=
  (mul (den (gp U (2*k))) (gp V (2*k))).re

-- At a zero the moving real-axis target is exactly -k.
theorem zero_target (k : Nat) (hz : hard (2*k)=0) :
    orbitalX k = -(k:Int) := by
  have H := hard_even k
  rw [hz] at H
  unfold orbitalX
  omega

-- A weak exponential angular gap with base 8 already suffices.
-- Prove the exact margin by induction, not a real-log approximation.
set_option exponentiation.threshold 2048 in
theorem angular_margin (k : Nat) (hk : 1024≤k) :
    2*k*64^k < (65:Nat)^k := by
  obtain ⟨j,hj⟩ : ∃ j : Nat, k=1024+j := ⟨k-1024,by omega⟩
  subst k
  clear hk
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    rw [show 1024+(j+1)=(1024+j)+1 by omega,Nat.pow_succ,Nat.pow_succ]
    have hlin : 2*(1024+j+1)*64 ≤ 2*(1024+j)*65 := by omega
    calc
      _ = (2*(1024+j+1)*64)*64^(1024+j) := by grind
      _ ≤ (2*(1024+j)*65)*64^(1024+j) := Nat.mul_le_mul_right _ hlin
      _ = (2*(1024+j)*64^(1024+j))*65 := by grind
      _ < 65^(1024+j)*65 := Nat.mul_lt_mul_of_pos_right ih (by decide)

-- The proposed estimate is strictly weaker than polynomial separation.
-- It is written as an integer inequality with cleared denominators.
def OrbitalGap (K : Nat) : Prop :=
  ∀ k : Nat, K≤k → 65^k ≤ 2*64^k*(orbitalX k).natAbs

theorem orbital_upper_from_gap (K : Nat) (gap : OrbitalGap K)
    (n : Nat) (hn : 2*max K 1024≤n) :
    hard n ≠ 0 := by
  intro hz
  have he := zero_even n hz
  let k := n/2
  have hnk : n=2*k := by omega
  have hk : K≤k := by omega
  have hk' : 1024≤k := by omega
  have hz' : hard (2*k)=0 := by rwa [← hnk]
  have hx := zero_target k hz'
  have hg := gap k hk
  rw [hx,Int.natAbs_neg,Int.natAbs_natCast] at hg
  have H := angular_margin k hk'
  have E : 2*64^k*k=2*k*64^k := by grind
  rw [E] at hg
  omega

-- The old discrete nonvanishing is available but gives only a unit
-- lower bound on the integer numerator, not the required exponential gap.
theorem orbital_numerator_nonzero (k : Nat) (hk : 4≤k) :
    orbitalX k ≠ 0 := by
  unfold orbitalX
  exact dominant_no_cancel (2*k) (by omega)

end DOAMOrbitalUpper
#print axioms DOAMOrbitalUpper.zero_target
#print axioms DOAMOrbitalUpper.angular_margin
#print axioms DOAMOrbitalUpper.orbital_upper_from_gap
#print axioms DOAMOrbitalUpper.orbital_numerator_nonzero
