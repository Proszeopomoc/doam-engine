import NextNumbers
namespace NextOrbit
open GlobalSeparation ZeroPhase OrbitFormula
set_option maxHeartbeats 6000000
def L : Nat := 440083465014267360
theorem obstruction (k : Nat) : ¬ 192 ∣ L*(2*k+1) := by
 unfold L
 omega
theorem witness : fastG 193 ⟨8,1⟩ 96 = ⟨192,0⟩ ∧
 fastG 193 ⟨8,1⟩ 192 = ⟨1,0⟩ := by native_decide
theorem no_return (k : Nat) :
 DOAMFinitePrefix.mgp 193 ⟨8,1⟩ (L*(2*k+1)) ≠ ⟨1,0⟩ := by
 have h := witness
 simp only [fastG_correct,← DOAMFinitePrefix.mgp_correct] at h
 rw [reduce 193 _ 192 _ h.2 (by decide),show L*(2*k+1)%192=96 by unfold L; omega,h.1]
 decide
theorem counts : (Batch.factors++ps).Nodup ∧ ps.length=409 ∧
 (ps.filter (fun p => p>1000000)).length=287 ∧ 193 ∈ ps ∧ ps.prod=N := by native_decide
theorem phase (n : Nat) (hz : hard n=0) : n%N=Z := by
 have h240 := (zero_phase n hz).1
 have h65 := base65 n hz (base48 n hz)
 have h13 : n%13=6 := (Nat.mod_mod_of_dvd n (show 13 ∣ 65 by decide)).symm.trans (by rw [h65])
 have h8 : n%8=4 := (Nat.mod_mod_of_dvd n (show 8 ∣ 240 by decide)).symm.trans (by rw [h240])
 have h16 : n%16=4 := (Nat.mod_mod_of_dvd n (show 16 ∣ 240 by decide)).symm.trans (by rw [h240])
 have h24 : n%24=4 := (Nat.mod_mod_of_dvd n (show 24 ∣ 240 by decide)).symm.trans (by rw [h240])
 have h120 : n%120=4 := (Nat.mod_mod_of_dvd n (show 120 ∣ 240 by decide)).symm.trans (by rw [h240])
 have h32 := predict n 32 16 4 20 hz h16 (by decide) (by native_decide) (by native_decide) (by native_decide)
 have h9 := predict n 9 24 4 1 hz h24 (by decide) (by native_decide) (by native_decide) (by native_decide)
 have h11 := predict n 11 120 4 7 hz h120 (by decide) (by native_decide) (by native_decide) (by native_decide)
 have h17 := predict n 17 16 4 2 hz h16 (by decide) (by native_decide) (by native_decide) (by native_decide)
 have h480 := merge n 240 32 _ _ 480 244 h240 h32 (by decide) (by decide) (by decide) (by decide)
 have h1440 := merge n 480 9 _ _ 1440 244 h480 h9 (by decide) (by decide) (by decide) (by decide)
 have h18720 := merge n 1440 13 _ _ 18720 14644 h1440 h13 (by decide) (by decide) (by decide) (by decide)
 have h205920 := merge n 18720 11 _ _ 205920 183124 h18720 h11 (by decide) (by decide) (by decide) (by decide)
 have h3500640 := merge n 205920 17 _ _ 3500640 3271924 h205920 h17 (by decide) (by decide) (by decide) (by decide)

 obtain ⟨ha,hb⟩ := direct n hz
 have H := merge n _ _ _ _ 438829728480 221495766004 h3500640 ha (by native_decide) (by native_decide) (by native_decide) (by native_decide)
 have K := merge n _ _ _ _ 440083465014267360 180161766523230004 H hb (by native_decide) (by native_decide) (by native_decide) (by native_decide)

 have h7 : n%7=2 := (Nat.mod_mod_of_dvd n (show 7 ∣ 3*Batch.M by native_decide)).symm.trans (by rw [Batch.residue n hz]; native_decide)
 have h64 := predict n 64 32 20 20 hz h32 (by decide) (by native_decide) (by native_decide) (by native_decide)
 have U := merge n _ _ _ _ 3080584255099871520 180161766523230004 K h7 (by native_decide) (by native_decide) (by native_decide) (by native_decide)
 have V := merge n _ _ _ _ 6161168510199743040 3260746021623101524 U h64 (by native_decide) (by native_decide) (by native_decide) (by native_decide)
 exact predict n N _ _ Z hz V (by native_decide) (by native_decide) (by native_decide) (by native_decide)
theorem exclude (w : Nat) (hz : hard (4+240*w)=0) : Nat.gcd ps.prod w=1 := by
 rw [counts.2.2.2.2]
 have h := phase _ hz
 have e := Nat.mod_add_div (4+240*w) N
 rw [h] at e
 have hy : 4≤Z := by native_decide
 let g := Nat.gcd N w
 have a : g ∣ N := Nat.gcd_dvd_left N w
 have b : g ∣ 240*w := Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right N w) _
 have c : g ∣ Z-4 := by
   rw [show Z-4=240*w-N*((4+240*w)/N) by omega]
   exact Nat.dvd_sub b (Nat.dvd_mul_right_of_dvd a _)
 have t := Nat.dvd_gcd a c
 rw [show Nat.gcd N (Z-4)=1 by native_decide] at t
 exact Nat.eq_one_of_dvd_one t
theorem together (w : Nat) (hz : hard (4+240*w)=0) :
 Nat.gcd Batch.factors.prod w=1 ∧ Nat.gcd ps.prod w=1 :=
 ⟨Batch.exclude w hz,exclude w hz⟩
#print axioms no_return
#print axioms together
end NextOrbit