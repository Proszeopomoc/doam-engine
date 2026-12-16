import GaloisTraceCandidate
namespace DOAMGalois
open GlobalSeparation
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

theorem oco_exact_zero_depth (j : Nat) (hz : hard (4+48*j)=0) :
    padicValInt 13 (GlobalSeparation.norm (contactS13 (2+24*j))) = 4+48*j := by
  have hj := hard_zero_parameter_mod25 j hz
  have hn : 4+48*j=4+240*(j/5) := by omega
  let q := GlobalSeparation.norm (den (gp U (4+48*j)))
  have hq : q%325=133 := by
    dsimp [q]
    rw [hn]
    exact (match_cross_cofactors (j/5)).1
  have hq13 : ¬ (13:ℤ) ∣ q := by
    rintro ⟨a,ha⟩
    omega
  have hq0 : q ≠ 0 := by omega
  have hv : padicValInt 13 q=0 := by
    by_contra h
    apply hq13
    have H := (padicValInt_dvd_iff (p:=13) 1 q).mpr (Or.inr (by omega))
    simpa using H
  have hp (m : Nat) : padicValInt 13 ((13:ℤ)^m)=m := by
    induction m with
    | zero => simp [padicValInt]
    | succ m ih =>
      rw [pow_succ, padicValInt.mul (by positivity) (by norm_num), ih]
      have H : padicValInt 13 (13:ℤ)=1 := by exact padicValInt_self (p:=13)
      rw [H]
  have he : 2*(2+24*j)=4+48*j := by omega
  rw [contact13_norm_identity, he, hz, mul_zero, zero_add, contact13_W_norm, he]
  change padicValInt 13 (q*(13:ℤ)^(4+48*j))=4+48*j
  rw [padicValInt.mul hq0 (by positivity),hv,hp,zero_add]
#print axioms oco_exact_zero_depth
end DOAMGalois

namespace DOAMGalois
open GlobalSeparation
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

theorem oco_depth_dichotomy (j : Nat) (hj : 1 ≤ j) :
    let v := padicValInt 13 (GlobalSeparation.norm (contactS13 (2+24*j)))
    v ≤ 4+48*j ∧ (v = 4+48*j ↔ hard (4+48*j)=0) := by
  have hk : 26 ≤ 2+24*j := by omega
  have he : 2*(2+24*j)=4+48*j := by omega
  have H := contact13_finite_norm_iff (2+24*j) hk
  rw [he] at H
  dsimp
  by_cases hz : hard (4+48*j)=0
  · have E := oco_exact_zero_depth j hz
    simp [E,hz]
  · have E := H.mpr hz
    constructor
    · omega
    · simp [ne_of_lt E,hz]

-- The exact valuation on the nonzero branch is that of the original scalar
-- product, not of an independent orbital integer.
theorem oco_depth_nonzero_branch (k : Nat) (hk : 26 ≤ k) (hz : hard (2*k) ≠ 0) :
    padicValInt 13 (GlobalSeparation.norm (contactS13 k)) =
      padicValInt 13 (2*(k:ℤ)*hard (2*k)) := by
  let N := GlobalSeparation.norm (contactS13 k)
  let P := 2*(k:ℤ)*hard (2*k)
  let W := GlobalSeparation.norm (contactW13 k)
  let v := padicValInt 13 N
  let w := padicValInt 13 P
  have hn : N ≠ 0 := contact13_norm_ne_zero k hk
  have hp : P ≠ 0 := by dsimp [P]; exact mul_ne_zero (by positivity) hz
  have hv : v < 2*k := (contact13_finite_norm_iff k hk).mpr hz
  have hNW : N = P+W := contact13_norm_identity k
  have hW : (13:ℤ)^(2*k) ∣ W := by
    dsimp [W]; rw [contact13_W_norm]; exact dvd_mul_left _ _
  have hsmall (e : Nat) (he : e ≤ 2*k) : (13:ℤ)^e ∣ W := by
    have H : (13:ℤ)^e ∣ (13:ℤ)^(2*k) := pow_dvd_pow 13 he
    exact H.trans hW
  have hPv : (13:ℤ)^v ∣ P := by
    have Hd : (13:ℤ)^v ∣ N := padicValInt_dvd (p:=13) N
    have H := dvd_sub Hd (hsmall v (by omega))
    rwa [hNW,add_sub_cancel_right] at H
  have hvw : v ≤ w := ((padicValInt_dvd_iff (p:=13) v P).mp hPv).resolve_left hp
  change v=w
  by_contra h
  have hlt : v+1 ≤ w := by omega
  have hPnext := (padicValInt_dvd_iff (p:=13) (v+1) P).mpr (Or.inr hlt)
  have hNnext : (13:ℤ)^(v+1) ∣ N := by rw [hNW]; exact dvd_add hPnext (hsmall (v+1) (by omega))
  have H := ((padicValInt_dvd_iff (p:=13) (v+1) N).mp hNnext).resolve_left hn
  change v+1 ≤ v at H
  omega

#print axioms oco_depth_dichotomy
#print axioms oco_depth_nonzero_branch
end DOAMGalois