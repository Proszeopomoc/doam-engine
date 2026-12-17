import Growth
namespace Reach
open GlobalSeparation ZeroPhase OrbitFormula Growth
def w : Nat := 5216569554744556540178807062951
def n := 4+240*w
def P : Nat := 1003349
theorem witness :
 P ∣ w ∧ (∀ i : Fin 1003347, w%(i.val+2)≠0) ∧
 Nat.gcd w Batch.M=1 ∧ Nat.gcd w NextOrbit.N=1 ∧
 n%seed=3260746021623101524 ∧ n%749=394 ∧
 n%1003348=638176 ∧ n%P=4 ∧ F P n=4 ∧
 F P 638176=4 ∧ n%250837=136502 := by native_decide
theorem minimal (d : Nat) (lo : 1<d) (hi : d<P) : ¬d ∣ w := by
 unfold P at hi
 have h := witness.2.1 ⟨d-2,by omega⟩
 change w%(d-2+2)≠0 at h
 rw [Nat.sub_add_cancel lo] at h
 exact fun hd => h (Nat.mod_eq_zero_of_dvd hd)
theorem required (m : Nat) (hz : hard m=0) :
 m%250837=89202 ∧ m%P=245265 := by
 have hs := base_phase m hz
 have hn := NextOrbit.phase m hz
 have h4 : m%4=0 := (Nat.mod_mod_of_dvd m (show 4 ∣ L 0 by native_decide)).symm.trans (by rw [hs] <;> native_decide)
 have h12 : m%12=4 := (Nat.mod_mod_of_dvd m (show 12 ∣ L 0 by native_decide)).symm.trans (by rw [hs] <;> native_decide)
 have h31 : m%31=14 := (Nat.mod_mod_of_dvd m (show 31 ∣ NextOrbit.N by native_decide)).symm.trans (by rw [hn] <;> native_decide)
 have h292656 : m%292656=243028 := (Nat.mod_mod_of_dvd m (show 292656 ∣ L 0 by native_decide)).symm.trans (by rw [hs] <;> native_decide)
 have h372 := merge m _ _ _ _ 372 76 h12 h31 (by native_decide) (by native_decide) (by native_decide) (by native_decide)
 have h373 := predict m 373 _ _ 20 hz h372 (by decide) (by native_decide) (by native_decide) (by native_decide)
 have h1492 := merge m _ _ _ _ 1492 20 h4 h373 (by native_decide) (by native_decide) (by native_decide) (by native_decide)
 have h1493 := predict m 1493 _ _ 807 hz h1492 (by decide) (by native_decide) (by native_decide) (by native_decide)
 have h436935408 := merge m _ _ _ _ 436935408 417863140 h292656 h1493 (by native_decide) (by native_decide) (by native_decide) (by native_decide)
 have h20903 := predict m 20903 _ _ 7590 hz h436935408 (by decide) (by native_decide) (by native_decide) (by native_decide)
 have h250836 := merge m _ _ _ _ 250836 49396 h12 h20903 (by native_decide) (by native_decide) (by native_decide) (by native_decide)
 have h250837 := predict m 250837 _ _ 89202 hz h250836 (by decide) (by native_decide) (by native_decide) (by native_decide)
 have h1003348 := merge m _ _ _ _ 1003348 590876 h4 h250837 (by native_decide) (by native_decide) (by native_decide) (by native_decide)
 have h1003349 := predict m 1003349 _ _ 245265 hz h1003348 (by decide) (by native_decide) (by native_decide) (by native_decide)
 exact ⟨h250837,h1003349⟩
theorem excluded (v : Nat) (hz : hard (4+240*v)=0) : ¬P ∣ v := by
 rintro ⟨j,h⟩
 have H := (required _ hz).2
 unfold P at *
 rw [h,show 240*(1003349*j)=1003349*(240*j) by omega,Nat.add_mul_mod_self_left] at H
 contradiction
theorem not_zero : hard n ≠ 0 := fun h => excluded w h witness.1
theorem local_hit : hard n % (P:Int)=0 := by
 rw [← DOAMFinitePrefix.mhard_correct]
 have e : (n:Int)%(P:Int)=4 := by native_decide
 have t : (4+68*(fastG P ⟨8,1⟩ n).re+2*(mul ⟨4,1⟩ (fastG P ⟨-4,7⟩ n)).re)%(P:Int)=0 := by native_decide
 simp only [fastG_correct,← DOAMFinitePrefix.mgp_correct] at t
 unfold DOAMFinitePrefix.mhard
 rw [Int.add_assoc,Int.add_emod,e]
 rw [Int.add_assoc,Int.add_emod,show (4:Int)%(P:Int)=4 by decide] at t
 exact t
#print axioms local_hit
#print axioms minimal
#print axioms excluded
end Reach