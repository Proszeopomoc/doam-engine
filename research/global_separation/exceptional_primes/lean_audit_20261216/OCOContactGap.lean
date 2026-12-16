import GaloisTraceCandidate
namespace DOAMGalois
open GlobalSeparation
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
set_option exponentiation.threshold 2048

-- A strict exponential gap for the scalar readout, with explicit cutoff.
theorem oco_scalar_margin (k : Nat) (hk : 128 ≤ k) :
    (160*(k:ℤ)*(65:ℤ)^k)^4 < (13:ℤ)^(7*k) := by
  have step (m : Nat) (hm : 128 ≤ m) :
      (65:ℤ)^4*((m:ℤ)+1)^4 < (13:ℤ)^7*(m:ℤ)^4 := by
    have hmz : (128:ℤ) ≤ (m:ℤ) := by exact_mod_cast hm
    have E : (3*((m:ℤ)+1))^4 ≤ (4*(m:ℤ))^4 := by
      exact pow_le_pow_left₀ (by positivity) (by omega) 4
    rw [mul_pow,mul_pow] at E
    have L := mul_le_mul_of_nonneg_left E (show (0:ℤ) ≤ 65^4 by norm_num)
    have R := mul_lt_mul_of_pos_right (show (4:ℤ)^4*65^4 < 3^4*13^7 by norm_num) (show 0<(m:ℤ)^4 by positivity)
    nlinarith only [L,R]
  obtain ⟨r,hr⟩ : ∃ r : Nat, k=128+r := ⟨k-128,by omega⟩
  subst k
  clear hk
  induction r with
  | zero => norm_num
  | succ r ih =>
    have H := step (128+r) (by omega)
    rw [show 128+(r+1)=128+r+1 by omega, pow_succ, Nat.mul_add, pow_add]
    push_cast
    have A := mul_lt_mul_of_pos_right H (show 0<(160*(65:ℤ)^(128+r))^4 by positivity)
    have B := mul_lt_mul_of_pos_right ih (show (0:ℤ)<13^7 by norm_num)
    calc
      (160*((128:ℤ)+(r:ℤ)+1)*(65^(128+r)*65))^4 = (65^4*((128:ℤ)+(r:ℤ)+1)^4)*(160*65^(128+r))^4 := by ring
      _ < (13^7*((128:ℤ)+(r:ℤ))^4)*(160*65^(128+r))^4 := by simpa using A
      _ = (160*((128:ℤ)+(r:ℤ))*65^(128+r))^4*13^7 := by ring
      _ < 13^(7*(128+r))*13^7 := by exact_mod_cast B
      _ = 13^(7*(128+r)+7) := by rw [pow_add]

-- Use the actual W norm bound to bound the integer scalar product.
theorem oco_scalar_abs (k : Nat) :
    |2*(k:ℤ)*hard (2*k)| ≤ 160*(k:ℤ)*(65:ℤ)^k := by
  let R : ℤ := (65:ℤ)^k
  let x : ℤ := (contactW13 k).re
  let y : ℤ := (contactW13 k).im
  have hR : 0<R := by dsimp [R]; positivity
  have H := (contact13_W_bounds k).2
  rw [show (65:ℤ)^(2*k)=R*R by dsimp [R]; rw [show 2*k=k+k by omega,pow_add]] at H
  change x*x+y*y≤1521*(R*R) at H
  have hxhi : x≤39*R := by
    by_contra h
    have P := mul_pos (show 0<x-39*R by omega) (show 0<x+39*R by omega)
    nlinarith only [P,H,GlobalSeparation.sq_nonneg y]
  have hxlo : -39*R≤x := by
    by_contra h
    have P := mul_pos (show 0< -x-39*R by omega) (show 0< -x+39*R by omega)
    nlinarith only [P,H,GlobalSeparation.sq_nonneg y]
  have hkr : (k:ℤ)≤R := by
    dsimp [R]
    exact_mod_cast (Nat.le_of_lt (nat_lt_pow65 k))
  have hk0 : 0≤(k:ℤ) := by positivity
  have hread := hard_even k
  change hard (2*k)=2*(k:ℤ)+2*x at hread
  have hlow : -(80*R)≤hard (2*k) := by linarith
  have hhigh : hard (2*k)≤80*R := by linarith
  rw [abs_le]
  constructor
  · have L := mul_le_mul_of_nonneg_left hlow (show 0≤2*(k:ℤ) by positivity)
    dsimp [R] at L
    nlinarith only [L]
  · have U' := mul_le_mul_of_nonneg_left hhigh (show 0≤2*(k:ℤ) by positivity)
    dsimp [R] at U'
    nlinarith only [U']

-- A gap on the nonzero branch of the actual recurrence.
theorem oco_contact_gap_nonzero (k : Nat) (hk : 128 ≤ k) (hz : hard (2*k) ≠ 0) :
    4 * padicValInt 13 (GlobalSeparation.norm (contactS13 k)) < 7*k := by
  let N := GlobalSeparation.norm (contactS13 k)
  let P := 2*(k:ℤ)*hard (2*k)
  let W := GlobalSeparation.norm (contactW13 k)
  let v := padicValInt 13 N
  have hv : v < 2*k := (contact13_finite_norm_iff k (by omega)).mpr hz
  have hNW : N=P+W := contact13_norm_identity k
  have hW : (13:ℤ)^(2*k) ∣ W := by
    dsimp [W]; rw [contact13_W_norm]; exact dvd_mul_left _ _
  have hd : (13:ℤ)^v ∣ N := padicValInt_dvd (p:=13) N
  have hdW : (13:ℤ)^v ∣ W := (pow_dvd_pow (13:ℤ) (by omega : v≤2*k)).trans hW
  have hP : (13:ℤ)^v ∣ P := by
    have H := dvd_sub hd hdW
    rwa [hNW,add_sub_cancel_right] at H
  obtain ⟨t,ht⟩ := hP
  have hp : P ≠ 0 := by dsimp [P]; exact mul_ne_zero (by positivity) hz
  have ht0 : t ≠ 0 := by intro h; apply hp; simp [ht,h]
  have ht1 : (1:ℤ) ≤ |t| := by have H := abs_pos.mpr ht0; omega
  have hpow : (13:ℤ)^v ≤ |P| := by
    rw [ht,abs_mul,abs_of_nonneg (show (0:ℤ)≤13^v by positivity)]
    exact le_mul_of_one_le_right (by positivity) ht1
  have hU : |P| ≤ 160*(k:ℤ)*65^k := oco_scalar_abs k
  have h4 := pow_le_pow_left₀ (show (0:ℤ)≤13^v by positivity) (hpow.trans hU) 4
  rw [← pow_mul] at h4
  have hlt : (13:ℤ)^(v*4) < 13^(7*k) := lt_of_le_of_lt h4 (oco_scalar_margin k hk)
  change 4*v < 7*k
  by_contra h
  have he : 7*k ≤ v*4 := by omega
  have H : (13:ℤ)^(7*k) ≤ 13^(v*4) := by gcongr <;> norm_num
  exact (not_lt_of_ge H) hlt

-- Full dichotomy on the remaining index gate, using the checked exact depth.
theorem oco_gap_dichotomy (j : Nat) (hj : 6 ≤ j) (hexact : hard (4+48*j)=0 → padicValInt 13 (GlobalSeparation.norm (contactS13 (2+24*j)))=4+48*j) :
    let v := padicValInt 13 (GlobalSeparation.norm (contactS13 (2+24*j)))
    8*v < 7*(4+48*j) ∨ v=4+48*j := by
  dsimp
  by_cases hz : hard (4+48*j)=0
  · exact Or.inr (hexact hz)
  · have H := oco_contact_gap_nonzero (2+24*j) (by omega) (by simpa only [show 2*(2+24*j)=4+48*j by omega] using hz)
    exact Or.inl (by omega)
#print axioms oco_gap_dichotomy
#print axioms oco_contact_gap_nonzero
#print axioms oco_scalar_margin
#print axioms oco_scalar_abs
end DOAMGalois
