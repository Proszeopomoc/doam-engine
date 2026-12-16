import OCO13Tower
import Mathlib.NumberTheory.Padics.RingHoms
namespace DOAMHard13ContactGap
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

noncomputable def branchAt (h : Nat) : Int := Classical.choose (branch13 h)
theorem branchAt_spec (h : Nat) : (13:Int)^(h+1) ∣ (branchAt h)^2+1 ∧ (13:Int) ∣ branchAt h-5 := Classical.choose_spec (branch13 h)
noncomputable def rootAt (h : Nat) : Nat := Classical.choose (oco13_root_exists (branchAt h) (branchAt_spec h).2 h)
theorem rootAt_spec (h : Nat) : rootAt h<13^h ∧ (13:Int)^h ∣ F (branchAt h) (rootAt h) := Classical.choose_spec (oco13_root_exists (branchAt h) (branchAt_spec h).2 h)

theorem rootAt_compatible (h k : Nat) (hh : h≤k) : rootAt k % 13^h=rootAt h := by
  exact oco13_tower_compatible (branchAt h) (branchAt k) h k (rootAt h) (rootAt k) hh
    (branchAt_spec h).2 (branchAt_spec k).2
    ((pow_dvd_pow (13:Int) (by omega : h≤h+1)).trans (branchAt_spec h).1)
    ((pow_dvd_pow (13:Int) (by omega : k≤k+1)).trans (branchAt_spec k).1)
    (rootAt_spec h).1 (rootAt_spec h).2 (rootAt_spec k).2

theorem rootAt_step (h : Nat) : (13:Int)^h ∣ (rootAt (h+1):Int)-(rootAt h:Int) := by
  have H := Nat.mod_add_div (rootAt (h+1)) (13^h)
  rw [rootAt_compatible h (h+1) (by omega)] at H
  refine ⟨(rootAt (h+1)/13^h:Nat),?_⟩
  have E : (rootAt (h+1):Int)=(rootAt h:Int)+(13:Int)^h*((rootAt (h+1)/13^h:Nat):Int) := by exact_mod_cast H.symm
  omega

noncomputable def tau13 : PadicInt 13 := PadicInt.ofIntSeq (fun h => (rootAt h:Int)) (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub _ 13 rootAt_step)
noncomputable def gamma13 : PadicInt 13 := 4+48*tau13

theorem tau13_residue (h : Nat) : tau13.toZModPow h=(rootAt h:ZMod (13^h)) := by
  unfold tau13
  simpa using PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub (fun h => (rootAt h:Int)) 13 rootAt_step h

theorem gamma13_residue (h : Nat) : gamma13.toZModPow h=(4+48*(rootAt h:ZMod (13^h))) := by
  simp only [gamma13,map_add,map_mul,tau13_residue,map_ofNat]

theorem actual_zero_contact_residue (j h : Nat) (hh : h≤n j) (hz : zeroAt j) :
    gamma13.toZModPow h=(n j:ZMod (13^h)) := by
  have H := projected_zero j h hh (branchAt h) ((pow_dvd_pow (13:Int) (by omega : h≤h+1)).trans (branchAt_spec h).1) (branchAt_spec h).2 hz
  have E := oco13_root_unique (branchAt h) (branchAt_spec h).2 h (j%13^h) (rootAt h) (Nat.mod_lt _ (by positivity)) (rootAt_spec h).1 (oco13_root_reduce _ (branchAt_spec h).2 h j H) (rootAt_spec h).2
  rw [gamma13_residue,← E]
  simp [n]

#print axioms rootAt_compatible
#print axioms rootAt_step
#print axioms tau13_residue
#print axioms gamma13_residue
#print axioms actual_zero_contact_residue
end DOAMHard13ContactGap
