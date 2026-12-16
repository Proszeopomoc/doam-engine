import OCO13PadicRoot
namespace DOAMHard13ContactGap
open DOAMJacobianDyadic DOAMJointGrid DOAMSingleOrbit
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

def C13 (I : Int) (j : Nat) : Int := 34*(2-I)^(n j)+(4-I)*(2+I)^(n j)
def E13 (I : Int) (j : Nat) : Int := (3+2*I)^(n j)*C13 I j

theorem projected_full (j h : Nat) (I : Int)
    (hr : (13:Int)^h ∣ I^2+1)
    (hz : zeroAt j) : (13:Int)^h ∣ F I j + E13 I j := by
  let m : Nat := 13^h
  have hroot : (I:ZMod m)^2+1=0 := root_cast I h hr
  have hroot' : (-(I:ZMod m))^2+1=0 := by rw [neg_sq]; exact hroot
  let a : ZMod m := ((u j).1:Int)
  let b : ZMod m := ((u j).2:Int)
  let c : ZMod m := ((v j).1:Int)
  let d : ZMod m := ((v j).2:Int)
  have ha := gp_cast m 2 (-1) (n j)
  push_cast at ha
  have hc := gp_cast m 3 2 (n j)
  push_cast at hc
  have h1 := root_eval (2:ZMod m) (-1) (I:ZMod m) hroot (n j)
  rw [← ha] at h1
  have h2 := root_eval (2:ZMod m) (-1) (-(I:ZMod m)) hroot' (n j)
  rw [← ha] at h2
  have h3 := root_eval (3:ZMod m) 2 (I:ZMod m) hroot (n j)
  rw [← hc] at h3
  have h4 := root_eval (3:ZMod m) 2 (-(I:ZMod m)) hroot' (n j)
  rw [← hc] at h4
  have h1' : a+(I:ZMod m)*b=(2-(I:ZMod m))^(n j) := by
    simpa [a,b,u,n,sub_eq_add_neg] using h1
  have h2' : a-(I:ZMod m)*b=(2+(I:ZMod m))^(n j) := by
    simpa [a,b,u,n,sub_eq_add_neg] using h2
  have h3' : c+(I:ZMod m)*d=(3+2*(I:ZMod m))^(n j) := by
    simpa [c,d,v,n,mul_comm] using h3
  have h4' : c-(I:ZMod m)*d=(3-2*(I:ZMod m))^(n j) := by
    simpa [c,d,v,n,sub_eq_add_neg,mul_comm] using h4
  have hs : 2*(PX a b c d+QX a b c d)+(n j:ZMod m)=0 := by
    have H : 2*(PX (u j).1 (u j).2 (v j).1 (v j).2+
      QX (u j).1 (u j).2 (v j).1 (v j).2)+(n j:Int)=0 := by
      change 2*((orbit j).x+(orbit j).z)+(n j:Int)=0
      unfold zeroAt at hz
      rw [hz]
      unfold n
      push_cast
      ring
    have H' := congrArg (fun z : Int => (z:ZMod m)) H
    simpa only [PX,QX,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,
      Int.cast_natCast,a,b,c,d,Int.cast_zero] using H'
  have H := split_read (I:ZMod m) a b c d hroot
  rw [h1',h2',h3',h4'] at H
  have HF : ((F I j+E13 I j:Int):ZMod m)=0 := by
    unfold F A B E13 C13
    push_cast
    simp only [mul_pow]
    linear_combination hs-H
  have D := (ZMod.intCast_eq_intCast_iff_dvd_sub 0 (F I j+E13 I j) m).1 (by simpa using HF.symm)
  simpa [m] using D
-- The discarded coefficient is a unit at the selected prime.
theorem c13_unit (I : Int) (j : Nat) (hi : (13:Int) ∣ I-5) : ¬ (13:Int) ∣ C13 I j := by
  have HI := (ZMod.intCast_eq_intCast_iff_dvd_sub 5 I 13).2 hi
  have hI : (I:ZMod 13)=5 := by simpa using HI.symm
  have H : ((C13 I j:Int):ZMod 13)=2 := by
    unfold C13 n
    push_cast
    rw [hI,pow_add,pow_add,pow_mul,pow_mul]
    have h1 : ((2:ZMod 13)-5)^48=1 := by decide
    have h2 : ((2:ZMod 13)+5)^48=1 := by decide
    simp only [h1,h2,one_pow,mul_one]
    decide
  intro hd
  have T := (ZMod.intCast_zmod_eq_zero_iff_dvd (C13 I j) 13).2 (by exact_mod_cast hd)
  rw [H] at T
  exact (by decide : (2:ZMod 13)≠0) T

theorem e13_exact (I : Int) (j : Nat) (hi : (13:Int) ∣ I-5) (hr : (13:Int)^2 ∣ I^2+1) : ¬ (13:Int)^(n j+1) ∣ E13 I j := by
  obtain ⟨r,rr⟩ := hi
  have hB : 3+2*I=13*(1+2*r) := by omega
  obtain ⟨a,ha⟩ := hr
  have hI : I=5+13*r := by omega
  have he : 2+10*r=13*(a-r^2) := by
    rw [hI] at ha
    norm_num at ha
    apply mul_left_cancel₀ (show (13:Int)≠0 by decide)
    linear_combination ha
  have hq : ¬ (13:Int) ∣ 1+2*r := by
    rintro ⟨b,hb⟩
    omega
  have hC := c13_unit I j ⟨r,rr⟩
  have hprod : ¬ (13:Int) ∣ (1+2*r)^(n j)*C13 I j := by
    intro H
    have hp : Prime (13:Int) := by norm_num <;> decide
    rcases hp.dvd_mul.mp H with H|H
    · exact hq (hp.dvd_of_dvd_pow H)
    · exact hC H
  intro hd
  obtain ⟨b,hb⟩ := hd
  unfold E13 at hb
  rw [hB,mul_pow,pow_succ] at hb
  have E : (13:Int)^(n j)*((1+2*r)^(n j)*C13 I j)=(13:Int)^(n j)*(13*b) := by linear_combination hb
  have T := mul_left_cancel₀ (show (13:Int)^(n j)≠0 by positivity) E
  exact hprod ⟨b,T⟩

theorem exact_unit_contact (j : Nat) (hz : zeroAt j) : ¬ (13:Int)^(n j+1) ∣ F (branchAt (n j+1)) j := by
  let h := n j+1
  let I := branchAt h
  have hI := branchAt_spec h
  have hn : 2≤h := by dsimp [h]; unfold n; omega
  have H := projected_full j h I ((pow_dvd_pow (13:Int) (by omega : h≤h+1)).trans hI.1) hz
  intro hd
  change (13:Int)^h ∣ F I j at hd
  have E := dvd_sub H hd
  have T := e13_exact I j hI.2 ((pow_dvd_pow (13:Int) (by omega : 2≤h+1)).trans hI.1)
  exact T (by simpa only [add_sub_cancel_left] using E)

-- A match of the PadicInt residue forces a zero of the finite unit readout.
theorem gamma_match_implies_unit (j h : Nat) (H : gamma13.toZModPow h=(n j:ZMod (13^h))) :
    (13:Int)^h ∣ F (branchAt h) j := by
  rw [gamma13_residue] at H
  unfold n at H
  push_cast at H
  have E : ((48*((j:Int)-(rootAt h:Int)):Int):ZMod (13^h))=0 := by
    push_cast
    linear_combination -H
  have Hd : (13:Int)^h ∣ 48*((j:Int)-(rootAt h:Int)) := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp E
  have hc : IsCoprime (13:Int) 48 := ⟨-11,3,by decide⟩
  have hc' : IsCoprime ((13:Int)^h) 48 := (cp_pow_right 48 13 hc.symm h).symm
  have D := hc'.dvd_of_dvd_mul_left Hd
  have HE := (ZMod.intCast_eq_intCast_iff_dvd_sub (rootAt h:Int) (j:Int) (13^h)).2 (by exact_mod_cast D)
  have E' : (rootAt h:ZMod (13^h))=(j:ZMod (13^h)) := by simpa using HE
  have V := congrArg ZMod.val E'
  simp only [ZMod.val_natCast,Nat.mod_eq_of_lt (rootAt_spec h).1] at V
  have Hle : j%13^h≤j := Nat.mod_le _ _
  have he : j-j%13^h=13^h*(j/13^h) := by have H := Nat.mod_add_div j (13^h); omega
  have hd : (13:Nat)^h ∣ j-j%13^h := by rw [he]; exact dvd_mul_right _ _
  have T := (oco13_isometry (branchAt h) (branchAt_spec h).2 (j%13^h) j h Hle).mpr hd
  rw [← V] at T
  have U := dvd_add T (rootAt_spec h).2
  simpa only [sub_add_cancel] using U

theorem actual_zero_exact_next (j : Nat) (hz : zeroAt j) :
    gamma13.toZModPow (n j+1) ≠ (n j:ZMod (13^(n j+1))) := by
  intro H
  exact exact_unit_contact j hz (gamma_match_implies_unit j (n j+1) H)

theorem actual_zero_exact_norm (j : Nat) (hz : zeroAt j) :
    ‖(n j : PadicInt 13)-gamma13‖ = (13:ℝ)^(-(n j:Int)) := by
  let x : PadicInt 13 := (n j : PadicInt 13)-gamma13
  have Hle : ‖x‖ ≤ ((13:Nat):ℝ)^(-(n j:Int)) := by
    rw [PadicInt.norm_le_pow_iff_mem_span_pow (p:=13), ← PadicInt.ker_toZModPow, RingHom.mem_ker]
    dsimp [x]
    rw [map_sub,map_natCast,actual_zero_contact_residue j (n j) (by omega) hz,sub_self]
  have Hnot : ¬ ‖x‖ ≤ ((13:Nat):ℝ)^(-((n j+1:Nat):Int)) := by
    intro H
    rw [PadicInt.norm_le_pow_iff_mem_span_pow (p:=13), ← PadicInt.ker_toZModPow, RingHom.mem_ker] at H
    dsimp [x] at H
    rw [map_sub,map_natCast,sub_eq_zero] at H
    exact actual_zero_exact_next j hz H.symm
  have E : -((n j+1:Nat):Int)+1=-(n j:Int) := by omega
  have Hge : ((13:Nat):ℝ)^(-(n j:Int)) ≤ ‖x‖ := by
    by_contra! h
    apply Hnot
    apply (PadicInt.norm_le_pow_iff_norm_lt_pow_add_one (p:=13) x (-((n j+1:Nat):Int))).mpr
    rwa [E]
  exact le_antisymm Hle Hge

#print axioms actual_zero_exact_norm
#print axioms gamma_match_implies_unit
#print axioms actual_zero_exact_next
#print axioms projected_full
#print axioms c13_unit
#print axioms e13_exact
#print axioms exact_unit_contact
end DOAMHard13ContactGap