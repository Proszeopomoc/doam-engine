import NextOrbit
namespace Growth
open GlobalSeparation ZeroPhase OrbitFormula
def seed : Nat := 6161168510199743040
def L : Nat → Nat
 | 0 => seed
 | k+1 => L k * (k+1)

theorem positive (k : Nat) : 0 < L k := by
 induction k with
 | zero => decide
 | succ k ih => exact Nat.mul_pos ih (Nat.succ_pos _)
theorem cover (d k : Nat) (hd : 0<d) (hk : d≤k) : 2*d ∣ L k := by
 induction k with
 | zero => omega
 | succ k ih =>
   by_cases e : d=k+1
   · subst d
     have even : 2 ∣ L k := by
       clear ih hk hd
       induction k with
       | zero => decide
       | succ j hj => exact Nat.dvd_mul_right_of_dvd hj _
     exact Nat.mul_dvd_mul even (Nat.dvd_refl _)
   · exact Nat.dvd_mul_right_of_dvd (ih (by omega)) _
theorem both (p : Nat) (hp : 5≤p) (odd : p%2=1) :
 (p-1) ∣ L (p-1) ∧ (p-1)*(p+1) ∣ L (p-1) := by
 have h := cover ((p+1)/2) (p-2) (by omega) (by omega)
 rw [show 2*((p+1)/2)=p+1 by omega] at h
 have step : L (p-1)=L (p-2)*(p-1) := by
   have e : p-1=p-2+1 := by omega
   rw [e,L]
 rw [step]
 exact ⟨Nat.dvd_mul_left _ _,by rw [Nat.mul_comm (p-1)]; exact Nat.mul_dvd_mul h (Nat.dvd_refl _)⟩

theorem base_phase (n : Nat) (hz : hard n=0) :
 n%L 0=3260746021623101524 := by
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

 exact V
theorem test (n : Nat) (hz : hard n=0) (k p t : Nat)
 (hp : (1:Int)%(p:Int)=1) (ht : t ∣ L k)
 (ha : fastG p ⟨8,1⟩ t=⟨1,0⟩) (hb : fastG p ⟨-4,7⟩ t=⟨1,0⟩) :
 ((n%p:Nat):Int) = F p (n%L k%t) := by
 rw [Nat.mod_mod_of_dvd n ht]
 simp only [F,fastG_correct,← DOAMFinitePrefix.mgp_correct] at ha hb ⊢
 have H := force n hz p t (n%t) (offset p (n%t)) hp rfl ha hb rfl
 rw [Int.natCast_emod]
 apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
 rw [Int.sub_neg]
 exact H
def block : Nat → Nat
 | 0 => 1
 | k+1 => block k * (k+1)
theorem factor (k : Nat) : L k = seed * block k := by
 induction k with
 | zero => simp [L,block]
 | succ k ih => rw [L,block,ih,Nat.mul_assoc]
theorem update (m w q : Nat) (h : Nat.gcd m w=1) :
 Nat.gcd (m*q) w = Nat.gcd q w := by
 apply Nat.dvd_antisymm
 · have hd := Nat.gcd_dvd_gcd_of_dvd_right (m*q) (Nat.dvd_mul_right w q)
   rw [Nat.gcd_mul_right,h,Nat.one_mul] at hd
   exact Nat.dvd_gcd hd (Nat.gcd_dvd_right _ _)
 · exact Nat.gcd_dvd_gcd_of_dvd_left w (Nat.dvd_mul_left _ _)
theorem first_break (w : Nat) (hz : hard (4+240*w)=0) :
 ∃ k, Nat.gcd (block k) w=1 ∧ Nat.gcd (k+1) w≠1 := by
 have h7 := (zero_phase _ hz).2.1
 have hw : w>1 := by omega
 have bad : Nat.gcd (block w) w ≠ 1 := by
   cases w with
   | zero => omega
   | succ j => rw [block,Nat.gcd_mul_left_left]; omega
 have aux (b : Nat) (h : Nat.gcd (block b) w ≠ 1) :
     ∃ k, Nat.gcd (block k) w=1 ∧ Nat.gcd (k+1) w≠1 := by
   induction b with
   | zero => simp [block] at h
   | succ j ih =>
     by_cases e : Nat.gcd (block j) w=1
     · rw [block,update _ _ _ e] at h
       exact ⟨j,e,h⟩
     · exact ih e
 exact aux w bad
theorem divides_block (d k : Nat) (hd : 0<d) (hk : d≤k) : d ∣ block k := by
 induction k with
 | zero => omega
 | succ k ih =>
   by_cases e : d=k+1
   · subst d; rw [block]; exact Nat.dvd_mul_left _ _
   · exact Nat.dvd_mul_right_of_dvd (ih (by omega)) _
theorem least (w : Nat) (hz : hard (4+240*w)=0) :
 ∃ p, 1<p ∧ p ∣ w ∧ ∀ d, 1<d → d<p → ¬ d ∣ w := by
 obtain ⟨k,h,b⟩ := first_break w hz
 have small (d : Nat) (lo : 1<d) (hi : d<k+1) (dw : d ∣ w) : False := by
   have t := Nat.dvd_gcd (divides_block d k (by omega) (by omega)) dw
   rw [h] at t
   have := Nat.eq_one_of_dvd_one t
   omega
 have pos := Nat.gcd_pos_of_pos_left w (Nat.succ_pos k)
 have gt : 1 < Nat.gcd (k+1) w := Nat.lt_of_le_of_ne pos (Ne.symm b)
 have le := Nat.le_of_dvd (Nat.succ_pos k) (Nat.gcd_dvd_left (k+1) w)
 have dw := Nat.gcd_dvd_right (k+1) w
 have e : Nat.gcd (k+1) w=k+1 := by
   by_cases r : Nat.gcd (k+1) w<k+1
   · exact False.elim (small (Nat.gcd (k+1) w) gt r dw)
   omega
 rw [e] at dw
 rw [e] at gt
 exact ⟨k+1,gt,dw,small⟩
#print axioms both
#print axioms update
#print axioms least
end Growth