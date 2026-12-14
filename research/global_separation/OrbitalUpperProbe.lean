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


namespace DOAMOrbitalUpper
open GlobalSeparation

-- The two axes group the four terms into conjugate pairs.
-- Reversing U or V independently conjugates its numerator.
def orient (reverse : Bool) (a : G) : G :=
  if reverse then conj a else a

def axisPair (swap : Bool) (a b : G) : G :=
  if swap then mul a (conj (den (conj b))) else mul (den a) b

def directedPair (k : Nat) (swap reverseU reverseV : Bool) : G :=
  axisPair swap (orient reverseU (gp U (2*k)))
    (orient reverseV (gp V (2*k)))

theorem reflection_norm (a : G) : norm (conj a) = norm a := by
  simp [norm,conj]
  grind

-- This is the exact numerator of the inverse, not a new zero.
theorem inverse_product (a : G) :
    mul a (conj a) = ⟨norm a,0⟩ := by
  apply geq <;> simp [mul,conj,norm] <;> grind

-- Swapping the two split axes preserves the FULL real readout only
-- when the conjugate partner is retained.
theorem full_axis_decomposition (k : Nat) (swap : Bool) :
    add (add ⟨2*(k:Int),0⟩ (directedPair k swap false false))
      (conj (directedPair k swap false false)) = ⟨hard (2*k),0⟩ := by
  rw [hard_even]
  cases swap <;> apply geq <;>
    simp [directedPair,orient,axisPair,add,conj,den,mul] <;> grind

-- All eight choices of split axis and directions retain the annulus.
theorem directed_pair_bounds (k : Nat) (swap reverseU reverseV : Bool) :
    841*(65:Int)^(2*k) ≤ norm (directedPair k swap reverseU reverseV) ∧
    norm (directedPair k swap reverseU reverseV) ≤ 1521*(65:Int)^(2*k) := by
  let a := orient reverseU (gp U (2*k))
  let b := orient reverseV (gp V (2*k))
  have ha : norm a=(5:Int)^(2*k) := by
    dsimp [a]
    cases reverseU <;> simp only [orient, Bool.false_eq_true, if_false, if_true, reflection_norm, norm_gp] <;> rw [show norm U = (5:Int) by decide]
  have hb : norm b=(13:Int)^(2*k) := by
    dsimp [b]
    cases reverseV <;> simp only [orient, Bool.false_eq_true, if_false, if_true, reflection_norm, norm_gp] <;> rw [show norm V = (13:Int) by decide]
  have ha0 : 0≤norm a := by
    rw [ha]
    exact Int.pow_nonneg (by decide)
  have hb0 : 0≤norm b := by
    rw [hb]
    exact Int.pow_nonneg (by decide)
  have hp : (5:Int)^(2*k)*(13:Int)^(2*k)=(65:Int)^(2*k) := by
    rw [← Int.mul_pow]
    rfl
  change 841*(65:Int)^(2*k) ≤ norm (axisPair swap a b) ∧
    norm (axisPair swap a b) ≤ 1521*(65:Int)^(2*k)
  cases swap
  · change 841*(65:Int)^(2*k) ≤ norm (mul (den a) b) ∧
      norm (mul (den a) b) ≤ 1521*(65:Int)^(2*k)
    rw [norm_mul]
    have L := Int.mul_le_mul_of_nonneg_right (norm_den_lower a) hb0
    have H := Int.mul_le_mul_of_nonneg_right (norm_den_upper a) hb0
    rw [ha,hb] at L H
    rw [hb]
    grind
  · change 841*(65:Int)^(2*k) ≤ norm (mul a (conj (den (conj b)))) ∧
      norm (mul a (conj (den (conj b)))) ≤ 1521*(65:Int)^(2*k)
    rw [norm_mul,reflection_norm]
    have L := Int.mul_le_mul_of_nonneg_left (norm_den_lower (conj b)) ha0
    have H := Int.mul_le_mul_of_nonneg_left (norm_den_upper (conj b)) ha0
    rw [reflection_norm,ha,hb] at L H
    rw [ha]
    grind

-- A norm-preserving rotation/reflection of a single pair cannot reach
-- the zero target at the SAME positive index or at its negative.
-- In the negative direction the pair is a numerator with denominator
-- 65^(2*k); hence the scaled target is +2*k*65^(2*k).
-- This does not exclude cancellation BETWEEN the two pairs.
theorem no_same_index_isometric_transfer (k : Nat) (hk : 1024≤k)
    (swap reverseU reverseV : Bool) (z : G)
    (hz : norm z=norm (directedPair k swap reverseU reverseV)) :
    z ≠ ⟨-2*(k:Int),0⟩ ∧ z ≠ ⟨2*(k:Int)*(65:Int)^(2*k),0⟩ := by
  let R : Int := (65:Int)^(2*k)
  have hR : 0<R := by dsimp [R]; exact Int.pow_pos (by decide)
  obtain ⟨lo,hi⟩ := directed_pair_bounds k swap reverseU reverseV
  rw [← hz] at lo hi
  change 841*R≤norm z at lo
  change norm z≤1521*R at hi
  have Hnat : k*k ≤ 65^(2*k) := by
    rw [show 2*k=k+k by omega,Nat.pow_add]
    exact Nat.mul_le_mul (Nat.le_of_lt (nat_lt_pow65 k))
      (Nat.le_of_lt (nat_lt_pow65 k))
  have Hi : (k:Int)*(k:Int)≤R := by
    have H : ((k*k:Nat):Int)≤((65^(2*k):Nat):Int) := by omega
    push_cast at H
    exact H
  have Hf := Int.mul_le_mul_of_nonneg_left Hi (by decide : 0≤(4:Int))
  have Hf' := Int.mul_lt_mul_of_pos_right (by decide : (4:Int)<841) hR
  have F : 4*(k:Int)*(k:Int)<841*R := by grind
  have hkI : (1024:Int)≤(k:Int) := by omega
  have K := Int.mul_nonneg (show 0≤(k:Int)-1024 by omega)
    (show 0≤(k:Int)+1024 by omega)
  have hc : (1521:Int)<4*(k:Int)*(k:Int) := by grind
  have G := Int.mul_lt_mul_of_pos_right hc hR
  have J := Int.mul_nonneg (show 0≤R-1 by omega) (show 0≤R by omega)
  have Jr : R≤R*R := by grind
  have G' := Int.mul_le_mul_of_nonneg_left Jr
    (show 0≤4*(k:Int)*(k:Int) by omega)
  have B : 1521*R < (2*(k:Int)*R)*(2*(k:Int)*R) := by grind
  constructor
  · intro e
    rw [e] at lo
    simp [norm] at lo
    grind
  · intro e
    rw [e] at hi
    change (2*(k:Int)*R)*(2*(k:Int)*R)+0*0≤1521*R at hi
    omega

end DOAMOrbitalUpper
#print axioms DOAMOrbitalUpper.reflection_norm
#print axioms DOAMOrbitalUpper.inverse_product
#print axioms DOAMOrbitalUpper.full_axis_decomposition
#print axioms DOAMOrbitalUpper.directed_pair_bounds
#print axioms DOAMOrbitalUpper.no_same_index_isometric_transfer
