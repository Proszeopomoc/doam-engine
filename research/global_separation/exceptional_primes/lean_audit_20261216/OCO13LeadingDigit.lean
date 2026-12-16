import OCO13ExactAnalytic
namespace DOAMHard13ContactGap
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

-- Determine the nonunit correction, including its leading digit.
theorem e13_leading_digit (I : Int) (j : Nat) (hi : (13:Int) ∣ I-5) (hr : (13:Int)^2 ∣ I^2+1) :
    (13:Int)^(n j+1) ∣ E13 I j-6*13^(n j) := by
  obtain ⟨r,rr⟩ := hi
  have hB : 3+2*I=13*(1+2*r) := by omega
  obtain ⟨a,ha⟩ := hr
  have hI : I=5+13*r := by omega
  have he : 2+10*r=13*(a-r^2) := by
    rw [hI] at ha
    norm_num at ha
    apply mul_left_cancel₀ (show (13:Int)≠0 by decide)
    linear_combination ha
  have hq : (13:Int) ∣ (1+2*r)-11 := by
    refine ⟨(r-5)/13*2,?_⟩
    omega
  have hqZ := (ZMod.intCast_eq_intCast_iff_dvd_sub 11 (1+2*r) 13).2 hq
  have hqZ' : (1+2*(r:ZMod 13))=11 := by simpa using hqZ.symm
  have HI := (ZMod.intCast_eq_intCast_iff_dvd_sub 5 I 13).2 ⟨r,rr⟩
  have hIZ : (I:ZMod 13)=5 := by simpa using HI.symm
  have HC : ((C13 I j:Int):ZMod 13)=2 := by
    unfold C13 n
    push_cast
    rw [hIZ,pow_add,pow_add,pow_mul,pow_mul]
    have h1 : ((2:ZMod 13)-5)^48=1 := by decide
    have h2 : ((2:ZMod 13)+5)^48=1 := by decide
    simp only [h1,h2,one_pow,mul_one]
    decide
  have HT : (((1+2*r)^(n j)*C13 I j:Int):ZMod 13)=6 := by
    push_cast
    rw [hqZ',HC]
    unfold n
    rw [pow_add,pow_mul,show (11:ZMod 13)^48=1 by decide,one_pow,mul_one]
    decide
  have D := (ZMod.intCast_eq_intCast_iff_dvd_sub 6 ((1+2*r)^(n j)*C13 I j) 13).1 (by simpa using HT.symm)
  obtain ⟨b,hb⟩ := D
  refine ⟨b,?_⟩
  unfold E13
  rw [hB,mul_pow,pow_succ]
  linear_combination (13:Int)^(n j)*hb

-- At a zero the next digit of the j-coordinate is exactly 5.
theorem rootAt_next_digit (j : Nat) (hz : zeroAt j) :
    rootAt (n j+1)=(j+5*13^(n j))%13^(n j+1) := by
  let h := n j+1
  let I := branchAt h
  let l := j+5*13^(n j)
  have hn : 2≤h := by dsimp [h]; unfold n; omega
  have hI := branchAt_spec h
  have HF := projected_full j h I ((pow_dvd_pow (13:Int) (by omega : h≤h+1)).trans hI.1) hz
  have HE := e13_leading_digit I j hI.2 ((pow_dvd_pow (13:Int) (by omega : 2≤h+1)).trans hI.1)
  have Hle : j≤l := by dsimp [l]; omega
  have he : l-j=5*13^(n j) := by dsimp [l]; omega
  have H := oco13_difference I hI.2 j l (n j) Hle (by rw [he]; exact dvd_mul_left _ _)
  change (13:Int)^h ∣ F I l-F I j-48*((l-j:Nat):Int) at H
  change (13:Int)^h ∣ E13 I j-6*13^(n j) at HE
  obtain ⟨a,ha⟩ := HF
  obtain ⟨b,hb⟩ := HE
  obtain ⟨c,hc⟩ := H
  have Hpow : (13:Int)^h=13^(n j)*13 := by dsimp [h]; rw [pow_succ]
  have Hsub : ((l-j:Nat):Int)=5*13^(n j) := by exact_mod_cast he
  have Hroot : (13:Int)^h ∣ F I l := by
    refine ⟨a-b+c+18,?_⟩
    linear_combination ha-hb+hc+48*Hsub-18*Hpow
  have Hred := oco13_root_reduce I hI.2 h l Hroot
  exact oco13_root_unique I hI.2 h (rootAt h) (l%13^h) (rootAt_spec h).1 (Nat.mod_lt _ (by positivity)) (rootAt_spec h).2 Hred

theorem gamma13_next_digit (j : Nat) (hz : zeroAt j) :
    gamma13.toZModPow (n j+1) = ((n j+6*13^(n j):Nat):ZMod (13^(n j+1))) := by
  rw [gamma13_residue,rootAt_next_digit j hz]
  simp only [ZMod.natCast_mod, Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have H : ((13:ZMod (13^(n j+1)))^(n j))*13=0 := by
    rw [←pow_succ]
    exact_mod_cast (ZMod.natCast_self (13^(n j+1)))
  have E : ((n j:Nat):ZMod (13^(n j+1)))=4+48*(j:ZMod (13^(n j+1))) := by
    conv_lhs => unfold n
    push_cast
    rfl
  rw [E]
  linear_combination 18*H

#print axioms gamma13_next_digit
#print axioms e13_leading_digit
#print axioms rootAt_next_digit
end DOAMHard13ContactGap
