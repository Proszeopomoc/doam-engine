import OrbitFormula
import BatchNumbers
namespace Batch
open GlobalSeparation ZeroPhase OrbitFormula
set_option maxHeartbeats 3000000
theorem counts : factors.Nodup ∧ (factors.filter (fun p => p > 1000000)).length=159 := by native_decide
theorem data : factors.length=276 ∧ factors.prod=M ∧ Nat.gcd (3*M) (Y-4)=3 := by native_decide
theorem residue (n : Nat) (hz : hard n=0) : n%(3*M)=Y := by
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
 have Z := predict n M _ _ R hz K (by native_decide) (by native_decide) (by native_decide) (by native_decide)
 exact merge n _ _ _ _ (3*M) Y Z h9 (by native_decide) (by native_decide) (by native_decide) (by native_decide)
theorem cancel (m w y : Nat) (h : (4+240*w)%(3*m)=y)
 (hy : 4≤y) (hc : Nat.gcd (3*m) (y-4)=3) : Nat.gcd m w=1 := by
 let g := Nat.gcd m w
 have a : 3*g ∣ 3*m := Nat.mul_dvd_mul_left 3 (Nat.gcd_dvd_left m w)
 have b : 3*g ∣ 240*w := Nat.mul_dvd_mul (by decide : 3 ∣ 240) (Nat.gcd_dvd_right m w)
 have e := Nat.mod_add_div (4+240*w) (3*m)
 rw [h] at e
 have c : 3*g ∣ y-4 := by
   rw [show y-4=240*w-3*m*((4+240*w)/(3*m)) by omega]
   exact Nat.dvd_sub b (Nat.dvd_mul_right_of_dvd a _)
 have t := Nat.dvd_gcd a c
 rw [hc] at t
 have l := Nat.le_of_dvd (by decide : 0<3) t
 have pos := Nat.pos_of_dvd_of_pos t (by decide)
 change g=1
 omega
theorem exclude (w : Nat) (hz : hard (4+240*w)=0) : Nat.gcd factors.prod w=1 := by
 rw [data.2.1]
 exact cancel M w Y (residue _ hz) (by native_decide) data.2.2
#print axioms exclude
end Batch