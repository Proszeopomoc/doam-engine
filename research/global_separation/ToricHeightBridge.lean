import ArchiveCRTCore

/-! A five-term nondegeneracy certificate for the exact hard sequence.
No Vojta or height bound is assumed in this module. -/
namespace DOAMToricHeight
open GlobalSeparation
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

theorem scalar_phase13 (x : Int) (j : Nat)
    (seed : (13:Int) ∣ x^(4+48)-x^4) :
    (13:Int) ∣ x^(4+48*j)-x^4 := by
  obtain ⟨t,ht⟩ := seed
  rw [Int.pow_add] at ht
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨a*x^48+t,?_⟩
    rw [show 4+48*(j+1)=(4+48*j)+48 by omega,Int.pow_add]
    grind

theorem project_phase13 (I x r : Int) (z : G) (j : Nat)
    (hi : (13:Int) ∣ I*I+1)
    (h : DOAMJointAxis.ph I z=x)
    (seed : (13:Int) ∣ x^(4+48)-x^4)
    (base : (13:Int) ∣ x^4-r) :
    (13:Int) ∣ DOAMJointAxis.ph I (gp z (4+48*j))-r := by
  obtain ⟨a,ha⟩ := DOAMJointAxis.proj_power I 13 hi z (4+48*j)
  rw [h] at ha
  obtain ⟨b,hb⟩ := scalar_phase13 x j seed
  obtain ⟨c,hc⟩ := base
  exact ⟨a+b+c,by omega⟩

-- The mask selects among n, 34 A^n, 34 conj(A)^n,
-- (4+i) B^n, and (4-i) conj(B)^n, in that order.
def masked (n : Nat) (a b c d e : Int) : G :=
  let X := gp ⟨8,1⟩ n
  let Y := gp ⟨-4,7⟩ n
  ⟨a*(n:Int)+34*(b+c)*X.re+(d+e)*(4*Y.re-Y.im),
    34*(b-c)*X.im+(d-e)*(Y.re+4*Y.im)⟩

theorem masked_full (n : Nat) : masked n 1 1 1 1 1=⟨hard n,0⟩ := by
  apply geq <;> simp [masked,hard,mul] <;> grind

theorem masked_projection13 (j : Nat) (a b c d e : Int)
    (hz : masked (4+48*j) a b c d e=⟨0,0⟩) :
    (13:Int) ∣ a*((4+48*j:Nat):Int)+11*c+9*d ∧
    (13:Int) ∣ a*((4+48*j:Nat):Int)+11*b+9*e := by
  let n := 4+48*j
  let X := gp ⟨8,1⟩ n
  let Y := gp ⟨-4,7⟩ n
  obtain ⟨x,hx⟩ := project_phase13 5 13 0 ⟨8,1⟩ j
    (by decide) (by decide) (by decide +kernel) (by decide)
  obtain ⟨y,hy⟩ := project_phase13 (-5) 3 3 ⟨8,1⟩ j
    (by decide) (by decide) (by decide +kernel) (by decide)
  obtain ⟨z,hz1⟩ := project_phase13 5 31 1 ⟨-4,7⟩ j
    (by decide) (by decide) (by decide +kernel) (by decide)
  obtain ⟨w,hw⟩ := project_phase13 (-5) (-39) 0 ⟨-4,7⟩ j
    (by decide) (by decide) (by decide +kernel) (by decide)
  have hx' : DOAMJointAxis.ph 5 X=13*x := by
    change DOAMJointAxis.ph 5 X-0=13*x at hx
    omega
  have hy' : DOAMJointAxis.ph (-5) X=3+13*y := by
    change DOAMJointAxis.ph (-5) X-3=13*y at hy
    omega
  have hz' : DOAMJointAxis.ph 5 Y=1+13*z := by
    change DOAMJointAxis.ph 5 Y-1=13*z at hz1
    omega
  have hw' : DOAMJointAxis.ph (-5) Y=13*w := by
    change DOAMJointAxis.ph (-5) Y-0=13*w at hw
    omega
  have H := congrArg (DOAMJointAxis.ph 5) hz
  have J := congrArg (DOAMJointAxis.ph (-5)) hz
  have H1 : DOAMJointAxis.ph 5 (masked n a b c d e)=
      a*(n:Int)+34*b*DOAMJointAxis.ph 5 X+
      34*c*DOAMJointAxis.ph (-5) X+9*d*DOAMJointAxis.ph 5 Y-
      e*DOAMJointAxis.ph (-5) Y-26*(d+e)*Y.im := by
    simp [masked,DOAMJointAxis.ph,X,Y]
    grind
  have H2 : DOAMJointAxis.ph (-5) (masked n a b c d e)=
      a*(n:Int)+34*b*DOAMJointAxis.ph (-5) X+
      34*c*DOAMJointAxis.ph 5 X-d*DOAMJointAxis.ph (-5) Y+
      9*e*DOAMJointAxis.ph 5 Y-26*(d+e)*Y.im := by
    simp [masked,DOAMJointAxis.ph,X,Y]
    grind
  change DOAMJointAxis.ph 5 (masked n a b c d e)=0 at H
  change DOAMJointAxis.ph (-5) (masked n a b c d e)=0 at J
  rw [H1,hx',hy',hz',hw'] at H
  rw [H2,hx',hy',hz',hw'] at J
  constructor
  · exact ⟨-(34*b*x+34*c*y+7*c+9*d*z-e*w-2*(d+e)*Y.im),by grind⟩
  · exact ⟨-(34*b*y+7*b+34*c*x-d*w+9*e*z-2*(d+e)*Y.im),by grind⟩

theorem hard_gate13_from_full (j : Nat)
    (hz : hard (4+48*j)=0) : ((4+48*j:Nat):Int)%13=6 := by
  have H := masked_full (4+48*j)
  rw [hz] at H
  obtain ⟨⟨q,hq⟩,_⟩ := masked_projection13 j 1 1 1 1 1 H
  omega

theorem no_proper_vanishing_subsum (j : Nat) (a b c d e : Int)
    (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1) (hc : c=0 ∨ c=1)
    (hd : d=0 ∨ d=1) (he : e=0 ∨ e=1)
    (hz : hard (4+48*j)=0)
    (hm : masked (4+48*j) a b c d e=⟨0,0⟩) :
    (a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0) ∨
    (a=1 ∧ b=1 ∧ c=1 ∧ d=1 ∧ e=1) := by
  have hn := hard_gate13_from_full j hz
  obtain ⟨⟨q,hq⟩,⟨r,hr⟩⟩ := masked_projection13 j a b c d e hm
  rcases ha with h|h
  · rw [h,Int.zero_mul,Int.zero_add] at hq hr
    omega
  · rw [h,Int.one_mul] at hq hr
    omega

end DOAMToricHeight
#print axioms DOAMToricHeight.scalar_phase13
#print axioms DOAMToricHeight.project_phase13
#print axioms DOAMToricHeight.masked_full
#print axioms DOAMToricHeight.masked_projection13
#print axioms DOAMToricHeight.hard_gate13_from_full
#print axioms DOAMToricHeight.no_proper_vanishing_subsum
