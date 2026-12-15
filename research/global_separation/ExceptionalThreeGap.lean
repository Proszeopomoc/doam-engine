import JacobianDyadic

namespace DOAMExceptionalThree
open DOAMJacobianDyadic
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def cmul {R : Type*} [CommRing R] (x y : R × R) : R × R :=
  (x.1*y.1-x.2*y.2,x.2*y.1+x.1*y.2)

theorem gp_add_local {R : Type*} [CommRing R] (a b : R) (n m : Nat) :
    gp a b (n+m)=cmul (gp a b n) (gp a b m) := by
  induction m with
  | zero => simp [gp,cmul]
  | succ m ih =>
    rw [show n+(m+1)=n+m+1 by omega]
    simp only [gp,ih,cmul]
    apply Prod.ext <;> dsimp <;> ring

def fast {R : Type*} [CommRing R] (a b : R) (n : Nat) : R × R :=
  if n=0 then (1,0) else
    let x := fast a b (n/2)
    let y := cmul x x
    if n%2=0 then y else cmul y (a,b)
termination_by n
decreasing_by omega

theorem fast_correct {R : Type*} [CommRing R] (a b : R) (n : Nat) :
    fast a b n=gp a b n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [fast]
    by_cases hz : n=0
    · subst n
      simp [gp]
    · rw [if_neg hz]
      dsimp only
      rw [ih (n/2) (by omega),← gp_add_local]
      by_cases he : n%2=0
      · rw [if_pos he,show n/2+n/2=n by omega]
      · rw [if_neg he]
        have h1 : gp a b 1=(a,b) := by simp [gp]
        rw [← h1,← gp_add_local,show n/2+n/2+1=n by omega]

def value (n : Nat) : Int :=
  (n:Int)+68*(gp (8:Int) 1 n).1+
    2*(4*(gp (-4:Int) 7 n).1-(gp (-4:Int) 7 n).2)

def readout (q j : Nat) : ZMod q :=
  ((4+48*j:Nat):ZMod q)+68*(fast (8:ZMod q) 1 (4+48*j)).1+
    2*(4*(fast (-4:ZMod q) 7 (4+48*j)).1-(fast (-4:ZMod q) 7 (4+48*j)).2)

theorem readout_correct (q j : Nat) :
    readout q j=((value (4+48*j):Int):ZMod q) := by
  unfold readout value
  rw [fast_correct,fast_correct]
  have A := gp_cast q 8 1 (4+48*j)
  have B := gp_cast q (-4) 7 (4+48*j)
  push_cast at A B
  have a := congrArg Prod.fst A
  have b := congrArg Prod.fst B
  have c := congrArg Prod.snd B
  change ((gp (8:Int) 1 (4+48*j)).1:ZMod q)=(gp (8:ZMod q) 1 (4+48*j)).1 at a
  change ((gp (-4:Int) 7 (4+48*j)).1:ZMod q)=(gp (-4:ZMod q) 7 (4+48*j)).1 at b
  change ((gp (-4:Int) 7 (4+48*j)).2:ZMod q)=(gp (-4:ZMod q) 7 (4+48*j)).2 at c
  push_cast
  rw [a,b,c]

def M : Nat := 4189632501425225859959350576913141841735788384900
def K : Nat := 322279423186555835381488505916395526287368337300
def J (mask : Nat) : Nat :=
  [896144497009667513543496630818471195115931792835,
   830756445427863189822058710456657613989992381535,
   3650654846364612331578298241614178573357374754335,
   3585266794782808007856860321252364992231435343035,
   3288681636893825727070862547903781409966651674535,
   3223293585312021403349424627541967828840712263235,
   1853559484823544685146313581786346946472306251135,
   1788171433241740361424875661424533365346366839835][mask]?.getD 0

def ok (mask : Nat) : Bool :=
  let j := J mask
  decide (j%1300=435 ∧ j%7=2 ∧ j%17=12 ∧
    (if mask/4%2=1 then j%263^2=0 ∧ j%263^3≠0 else j%263≠0) ∧
    (if mask/2%2=1 then j%3659^2=0 ∧ j%3659^3≠0 else j%3659≠0) ∧
    (if mask%2=1 then j%5387^2=0 ∧ j%5387^3≠0 else j%5387≠0) ∧
    readout (263^3) j=0 ∧ readout (3659^3) j=0 ∧ readout (5387^3) j=0)

theorem pattern0 : ok 0=true := by decide +kernel
theorem pattern1 : ok 1=true := by decide +kernel
theorem pattern2 : ok 2=true := by decide +kernel
theorem pattern3 : ok 3=true := by decide +kernel
theorem pattern4 : ok 4=true := by decide +kernel
theorem pattern5 : ok 5=true := by decide +kernel
theorem pattern6 : ok 6=true := by decide +kernel
theorem pattern7 : ok 7=true := by decide +kernel

theorem modulus_data : M=13*K ∧ K%13≠0 ∧
    26213875127 ∣ M ∧ 27327554763254255 ∣ M ∧
    189026903914836671 ∣ M ∧ 1300 ∣ M ∧ 7 ∣ M ∧ 17 ∣ M := by decide

theorem gap_keeps_class (j e : Nat) :
    (j+M*13^e)%M=j%M ∧ 13^(e+1) ∣ M*13^e := by
  constructor
  · rw [Nat.add_mod]
    simp
  · refine ⟨K,?_⟩
    rw [modulus_data.1,pow_succ]
    ring

#print axioms fast_correct
#print axioms readout_correct
#print axioms pattern0
#print axioms pattern1
#print axioms pattern2
#print axioms pattern3
#print axioms pattern4
#print axioms pattern5
#print axioms pattern6
#print axioms pattern7
#print axioms modulus_data
#print axioms gap_keeps_class

end DOAMExceptionalThree

namespace DOAMExceptionalThree
open DOAMJacobianDyadic
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem period263 :
    fast (8:ZMod (263^3)) 1 (48*M)=(1,0) ∧
    fast (-4:ZMod (263^3)) 7 (48*M)=(1,0) ∧ (M:ZMod (263^3))=0 := by decide +kernel

theorem period3659 :
    fast (8:ZMod (3659^3)) 1 (48*M)=(1,0) ∧
    fast (-4:ZMod (3659^3)) 7 (48*M)=(1,0) ∧ (M:ZMod (3659^3))=0 := by decide +kernel

theorem period5387 :
    fast (8:ZMod (5387^3)) 1 (48*M)=(1,0) ∧
    fast (-4:ZMod (5387^3)) 7 (48*M)=(1,0) ∧ (M:ZMod (5387^3))=0 := by decide +kernel

theorem period_step (q j : Nat)
    (ha : fast (8:ZMod q) 1 (48*M)=(1,0))
    (hb : fast (-4:ZMod q) 7 (48*M)=(1,0))
    (hm : (M:ZMod q)=0) : readout q (j+M)=readout q j := by
  rw [fast_correct] at ha hb
  unfold readout
  rw [show 4+48*(j+M)=4+48*j+48*M by ring]
  simp only [fast_correct]
  rw [gp_add_local (8:ZMod q) 1 (4+48*j) (48*M), gp_add_local (-4:ZMod q) 7 (4+48*j) (48*M)]
  rw [ha,hb]
  simp [cmul,hm]

theorem period_many (q j r : Nat)
    (ha : fast (8:ZMod q) 1 (48*M)=(1,0))
    (hb : fast (-4:ZMod q) 7 (48*M)=(1,0))
    (hm : (M:ZMod q)=0) : readout q (j+M*r)=readout q j := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show j+M*(r+1)=(j+M*r)+M by ring]
    rw [period_step q (j+M*r) ha hb hm,ih]

theorem all_three_preserved (j e : Nat) :
    readout (263^3) (j+M*13^e)=readout (263^3) j ∧
    readout (3659^3) (j+M*13^e)=readout (3659^3) j ∧
    readout (5387^3) (j+M*13^e)=readout (5387^3) j :=
  ⟨period_many _ _ _ period263.1 period263.2.1 period263.2.2,
   period_many _ _ _ period3659.1 period3659.2.1 period3659.2.2,
   period_many _ _ _ period5387.1 period5387.2.1 period5387.2.2⟩

#print axioms period263
#print axioms period3659
#print axioms period5387
#print axioms period_step
#print axioms period_many
#print axioms all_three_preserved

end DOAMExceptionalThree
