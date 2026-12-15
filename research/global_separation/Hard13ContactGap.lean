import SingleOrbitDecoder
import Mathlib.NumberTheory.Basic

namespace DOAMHard13ContactGap
open DOAMJacobianDyadic DOAMJointGrid DOAMSingleOrbit
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def n (j : Nat) : Nat := 4+48*j
def zeroAt (j : Nat) : Prop :=
  (orbit j).x+(orbit j).z= -(2+24*(j:Int))

def A (I : Int) : Int := (2+I)*(3-2*I)
def B (I : Int) : Int := (2-I)*(3-2*I)
def F (I : Int) (j : Nat) : Int :=
  (n j:Int)+34*(A I)^(n j)+(4+I)*(B I)^(n j)

-- The actual branch over 13, with no external oracle.
theorem branch13 (e : Nat) : ∃ I : Int,
    (13:Int)^(e+1) ∣ I^2+1 ∧ (13:Int) ∣ I-5 := by
  induction e with
  | zero => exact ⟨5,by decide,by decide⟩
  | succ e ih =>
    obtain ⟨I,⟨t,ht⟩,⟨a,ha⟩⟩ := ih
    let M : Int := 13^(e+1)
    let L : Int := 13^e
    have hm : M=13*L := by dsimp [M,L]; rw [pow_succ]; ring
    let K := I-t*4*M
    refine ⟨K,⟨t*(-3-8*a)+16*t*t*L,?_⟩,⟨a-t*4*L,?_⟩⟩
    · change K^2+1=13^(e+1+1)*_
      rw [show (13:Int)^(e+1+1)=M*13 by rfl]
      dsimp [K]
      have hI : I^2+1=M*t := ht
      calc
        _ = M*t*(1-8*I)+16*t*t*M*M := by linear_combination hI
        _ = _ := by linear_combination -8*M*t*ha + 16*t*t*M*hm
    · dsimp [K]
      linear_combination ha-4*t*hm

theorem root_cast (I : Int) (h : Nat)
    (hr : (13:Int)^h ∣ I^2+1) :
    (I:ZMod (13^h))^2+1=0 := by
  have H := (ZMod.intCast_eq_intCast_iff_dvd_sub 0 (I^2+1) (13^h)).2
    (by push_cast; simpa using hr)
  push_cast at H
  exact H.symm

theorem split_read {R : Type*} [CommRing R] (I a b c d : R)
    (hr : I^2+1=0) :
    2*(PX a b c d+QX a b c d)=
      34*(a+I*b)*(c+I*d)+34*(a-I*b)*(c-I*d)+
      (4+I)*(a+I*b)*(c-I*d)+(4-I)*(a-I*b)*(c+I*d) := by
  unfold PX QX
  linear_combination 2*(a*d-b*c-30*b*d)*hr

theorem projected_zero (j h : Nat) (hle : h≤n j) (I : Int)
    (hr : (13:Int)^h ∣ I^2+1) (hi : (13:Int) ∣ I-5)
    (hz : zeroAt j) : (13:Int)^h ∣ F I j := by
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
  obtain ⟨r,rr⟩ := hi
  have hB : 3+2*I=13*(1+2*r) := by omega
  have hdvd : (13:Int)^h ∣ (3+2*I)^(n j) := by
    apply dvd_trans (pow_dvd_pow (13:Int) hle)
    rw [hB,mul_pow]
    exact dvd_mul_right _ _
  have Hv : (3+2*(I:ZMod m))^(n j)=0 := by
    have H := (ZMod.intCast_eq_intCast_iff_dvd_sub 0 ((3+2*I)^(n j)) m).2
      (by dsimp [m]; push_cast; simpa using hdvd)
    push_cast at H
    exact H.symm
  have hv : c+(I:ZMod m)*d=0 := h3'.trans Hv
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
  rw [hv] at H
  simp only [mul_zero,zero_add,add_zero] at H
  rw [h1',h2',h4'] at H
  have HF : ((F I j:Int):ZMod m)=0 := by
    unfold F A B
    push_cast
    simp only [mul_pow]
    linear_combination hs-H
  have D := (ZMod.intCast_eq_intCast_iff_dvd_sub 0 (F I j) m).1 (by simpa using HF.symm)
  simpa [m] using D

theorem phase48 (I : Int) (hi : (13:Int) ∣ I-5) :
    (13:Int) ∣ (A I)^48-1 ∧ (13:Int) ∣ (B I)^48-1 := by
  have H := (ZMod.intCast_eq_intCast_iff_dvd_sub 5 I 13).2 hi
  have hI : (I:ZMod 13)=5 := by simpa using H.symm
  constructor
  · apply (ZMod.intCast_eq_intCast_iff_dvd_sub 1 ((A I)^48) 13).1
    unfold A
    push_cast
    rw [hI]
    decide
  · apply (ZMod.intCast_eq_intCast_iff_dvd_sub 1 ((B I)^48) 13).1
    unfold B
    push_cast
    rw [hI]
    decide

theorem power_gap (a : Int) (j l e : Nat) (hle : j≤l)
    (ha : (13:Int) ∣ a^48-1) (hd : (13:Nat)^e ∣ l-j) :
    (13:Int)^(e+1) ∣ a^(n l)-a^(n j) := by
  have H := dvd_sub_pow_of_dvd_sub (p:=13) (a:=a^48) (b:=1) ha e
  simp only [Nat.cast_ofNat,one_pow] at H
  obtain ⟨r,rr⟩ := hd
  let m : Nat := 13^(e+1)
  have H' := (ZMod.intCast_eq_intCast_iff_dvd_sub 1 ((a^48)^(13^e)) m).2
    (by dsimp [m]; push_cast; exact H)
  have hpow : (((a:ZMod m)^48)^(13^e))=1 := by
    simpa using H'.symm
  have hnl : n l=n j+48*(l-j) := by unfold n; omega
  have hc : ((a:ZMod m)^(n l))=(a:ZMod m)^(n j) := by
    rw [hnl,pow_add,pow_mul,rr,pow_mul,hpow,one_pow,mul_one]
  have E := (ZMod.intCast_eq_intCast_iff_dvd_sub (a^(n j)) (a^(n l)) m).1
    (by push_cast; exact hc.symm)
  simpa [m] using E

theorem contact_gap13 (j l : Nat) (hjl : j<l)
    (hj : zeroAt j) (hl : zeroAt l) :
    (13:Nat)^(n j) ∣ l-j := by
  have hn : n j=(3+48*j)+1 := by unfold n; omega
  obtain ⟨I,hr,hi⟩ := branch13 (3+48*j)
  rw [← hn] at hr
  have h1 := projected_zero j (n j) (by omega) I hr hi hj
  have h2 := projected_zero l (n j) (by unfold n; omega) I hr hi hl
  obtain ⟨ha,hb⟩ := phase48 I hi
  have step : ∀ e : Nat, e≤n j → (13:Nat)^e ∣ l-j := by
    intro e
    induction e with
    | zero => simp
    | succ e ih =>
      intro he
      have hd := ih (by omega)
      have H := dvd_trans (pow_dvd_pow (13:Int) he) (dvd_sub h2 h1)
      have H1 := power_gap (A I) j l e (by omega) ha hd
      have H2 := power_gap (B I) j l e (by omega) hb hd
      obtain ⟨x,hx⟩ := H
      obtain ⟨y,hy⟩ := H1
      obtain ⟨z,hz⟩ := H2
      have Hn : ((n l:Int)-(n j:Int))=48*((l-j:Nat):Int) := by
        unfold n
        push_cast
        rw [Int.ofNat_sub (by omega : j≤l)]
        ring
      have H3 : (13:Int)^(e+1) ∣ 48*((l-j:Nat):Int) := by
        refine ⟨x-34*y-(4+I)*z,?_⟩
        unfold F at hx
        linear_combination hx-34*hy-(4+I)*hz-Hn
      have hcp : IsCoprime (13:Int) 48 := ⟨-11,3,by decide⟩
      have hcp' : IsCoprime ((13:Int)^(e+1)) 48 :=
        (cp_pow_right 48 13 hcp.symm (e+1)).symm
      have E := hcp'.dvd_of_dvd_mul_left H3
      exact_mod_cast E
  exact step (n j) (by omega)

theorem index_gap13 (j l : Nat) (hjl : j<l)
    (hj : zeroAt j) (hl : zeroAt l) :
    n l ≥ n j+48*13^(n j) := by
  obtain ⟨q,hq⟩ := contact_gap13 j l hjl hj hl
  have hqpos : 1≤q := by
    by_contra H
    have : q=0 := by omega
    rw [this,mul_zero] at hq
    omega
  have H := Nat.mul_le_mul_left (13^(n j)) hqpos
  simp only [mul_one] at H
  rw [← hq] at H
  unfold n at *
  omega

#print axioms branch13
#print axioms root_cast
#print axioms split_read
#print axioms projected_zero
#print axioms phase48
#print axioms power_gap
#print axioms contact_gap13
#print axioms index_gap13

end DOAMHard13ContactGap

namespace DOAMHard13ContactGap

theorem pow2_gap (j l : Nat) (hjl : j<l)
    (hj : zeroAt j) (hl : zeroAt l) :
    (2:Nat)^(n j)<n l := by
  have H := index_gap13 j l hjl hj hl
  have hp : (2:Nat)^(n j)≤13^(n j) := Nat.pow_le_pow_left (by decide) _
  have hn : 0<n j := by unfold n; omega
  omega

-- Numeric composition of the two already archived bounds, not a
-- new assumption about the existence of any zero.
theorem no_four_zeros (j1 j2 j3 j4 m : Nat)
    (h12 : j1<j2) (h23 : j2<j3) (h34 : j3<j4)
    (hz1 : zeroAt j1) (hz2 : zeroAt j2)
    (hz3 : zeroAt j3) (hz4 : zeroAt j4)
    (hlo : m+2≤n j1)
    (hhi : n j4<(2:Nat)^(2^(3*2^m))) : False := by
  have H2 : 3*(2:Nat)^m<n j2 := calc
    _ < (2:Nat)^(m+2) := by
      rw [pow_add]
      simp only [show (2:Nat)^2=4 by decide]
      have hpos : 0<(2:Nat)^m := Nat.pow_pos (by decide)
      omega
    _ ≤ (2:Nat)^(n j1) := Nat.pow_le_pow_right (by decide) hlo
    _ < _ := pow2_gap j1 j2 h12 hz1 hz2
  have H3 : (2:Nat)^(3*2^m)<n j3 :=
    lt_trans (Nat.pow_lt_pow_right (by decide) H2) (pow2_gap j2 j3 h23 hz2 hz3)
  have H4 : (2:Nat)^(2^(3*2^m))<n j4 :=
    lt_trans (Nat.pow_lt_pow_right (by decide) H3) (pow2_gap j3 j4 h34 hz3 hz4)
  exact (not_lt_of_ge (le_of_lt H4)) hhi

#print axioms pow2_gap
#print axioms no_four_zeros

end DOAMHard13ContactGap
