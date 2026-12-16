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
