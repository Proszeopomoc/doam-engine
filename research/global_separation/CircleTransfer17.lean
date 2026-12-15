import CircleContactPoint
import Mathlib.RingTheory.Coprime.Basic

/-! The transfer of the prime above 17 preserves lengths but changes
the second center. The rotation required to restore the center
cannot preserve Gaussian integrality on the original gate. -/
namespace DOAMTransfer17
open DOAMCircleContact
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def residueAll : Nat → ZMod 15470 × ZMod 15470
  | 0 => (1,0)
  | n+1 =>
    let p := residueAll n
    (2*p.1+p.2,2*p.2-p.1)

theorem castAll (n : Nat) :
    (((uCoord n).1:ZMod 15470),((uCoord n).2:ZMod 15470))=residueAll n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h1 := congrArg Prod.fst ih
    have h2 := congrArg Prod.snd ih
    change ((uCoord n).1 : ZMod 15470) = (residueAll n).1 at h1
    change ((uCoord n).2 : ZMod 15470) = (residueAll n).2 at h2
    simp only [uCoord,residueAll,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,h1,h2]

theorem periodAll (n : Nat) : residueAll (4+n+48)=residueAll (4+n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show 4+(n+1)+48=4+n+48+1 by omega]
    change (2*(residueAll (4+n+48)).1+(residueAll (4+n+48)).2,
      2*(residueAll (4+n+48)).2-(residueAll (4+n+48)).1) =
      (2*(residueAll (4+n)).1+(residueAll (4+n)).2,
      2*(residueAll (4+n)).2-(residueAll (4+n)).1)
    rw [ih]

theorem gateAll (j : Nat) : residueAll (4+48*j)=((-7:ZMod 15470),(-24:ZMod 15470)) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 4+48*(j+1)=4+48*j+48 by omega,periodAll,ih]

theorem gateCoordinates (j : Nat) :
    (∃ x : Int, (uCoord (4+48*j)).1= -7+15470*x) ∧
    (∃ y : Int, (uCoord (4+48*j)).2= -24+15470*y) := by
  have H := castAll (4+48*j)
  rw [gateAll] at H
  have h1 : (((uCoord (4+48*j)).1:Int):ZMod 15470)= -7 := congrArg Prod.fst H
  have h2 : (((uCoord (4+48*j)).2:Int):ZMod 15470)= -24 := congrArg Prod.snd H
  have E1 : (15470:Int) ∣ (uCoord (4+48*j)).1-(-7) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub (-7) _ 15470).mp (by simpa using h1.symm)
  have E2 : (15470:Int) ∣ (uCoord (4+48*j)).2-(-24) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub (-24) _ 15470).mp (by simpa using h2.symm)
  obtain ⟨x,hx⟩ := E1
  obtain ⟨y,hy⟩ := E2
  exact ⟨⟨x,by omega⟩,⟨y,by omega⟩⟩

theorem coprimePowers (q b : Int) (h : IsCoprime q b) (n : Nat) :
    IsCoprime q (b^n) := by
  induction n with
  | zero => exact ⟨0,1,by ring⟩
  | succ n ih => rw [pow_succ]; exact ih.mul_right h

theorem normCoprime (a b : Int) (n : Nat)
    (ha : ∃ x : Int, a= -15+15470*x)
    (hb : ∃ y : Int, b= -182+15470*y) :
    IsCoprime (a^2+b^2) (1156*65^n) := by
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  let z : Int := -30*x-364*y+15470*(x^2+y^2)
  let q : Int := (-15+15470*x)^2+(-182+15470*y)^2
  have hq : q=33349+15470*z := by dsimp [q,z]; ring
  have h34 : IsCoprime q 34 := by
    refine ⟨-7,6866+3185*z,?_⟩
    rw [hq]; ring
  have h65 : IsCoprime q 65 := by
    refine ⟨-16,8209+3808*z,?_⟩
    rw [hq]; ring
  simpa only [show (34:Int)*34=1156 by decide] using
    (h34.mul_right h34).mul_right (coprimePowers q 65 h65 n)

-- If rotation H/conj(H) sends a vector of coprime norm to an
-- integral vector, both rotation coordinates must be integral.
theorem rotation_integral (a b p r x y : Int)
    (hc : IsCoprime (a^2+b^2) (p^2+r^2))
    (hx : (a^2+b^2)*x=(a^2-b^2)*p-2*a*b*r)
    (hy : (a^2+b^2)*y=(a^2-b^2)*r+2*a*b*p) :
    (a^2+b^2) ∣ (a^2-b^2) ∧ (a^2+b^2) ∣ 2*a*b := by
  constructor
  · apply hc.dvd_of_dvd_mul_left
    refine ⟨x*p+y*r,?_⟩
    linear_combination -p*hx-r*hy
  · apply hc.dvd_of_dvd_mul_left
    refine ⟨y*p-x*r,?_⟩
    linear_combination -p*hy+r*hx

theorem no_unit_rotation (a b : Int)
    (ha : ∃ x : Int, a= -15+15470*x)
    (hb : ∃ y : Int, b= -182+15470*y)
    (h1 : (a^2+b^2) ∣ (a^2-b^2))
    (h2 : (a^2+b^2) ∣ 2*a*b) : False := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  obtain ⟨r,hr⟩ := h1
  obtain ⟨t,ht⟩ := h2
  have hn : a^2+b^2 ≠ 0 := by
    intro hz
    have h0 : a=0 := by nlinarith [sq_nonneg b]
    omega
  have H : (a^2+b^2)^2*(r^2+t^2-1)=0 := by
    calc
      _ = ((a^2+b^2)*r)^2+((a^2+b^2)*t)^2-(a^2+b^2)^2 := by ring
      _ = 0 := by rw [← hr,← ht]; ring
  have hrt : r^2+t^2=1 := by
    have h := (mul_eq_zero.mp H).resolve_left (pow_ne_zero 2 hn)
    omega
  have hlow : -1≤r := by nlinarith [sq_nonneg t, mul_self_nonneg (r+1)]
  have hhigh : r≤1 := by nlinarith [sq_nonneg t, mul_self_nonneg (r-1)]
  have h5 := congrArg (fun z : Int => (z:ZMod 5)) hr
  have h7 := congrArg (fun z : Int => (z:ZMod 7)) hr
  rw [hu,hv] at h5 h7
  push_cast at h5 h7
  rw [show (15470:ZMod 5)=0 by decide] at h5
  rw [show (15470:ZMod 7)=0 by decide] at h7
  simp only [zero_mul,add_zero] at h5 h7
  have hc : r= -1 ∨ r=0 ∨ r=1 := by omega
  rcases hc with h|h|h
  · rw [h] at h7
    revert h7
    decide
  · rw [h] at h5
    revert h5
    decide
  · rw [h] at h5
    revert h5
    decide

theorem no_integral_transfer (j : Nat) (p r x y : Int)
    (hn : p^2+r^2=1156*65^(4+48*j))
    (hx : let a := 9*(uCoord (4+48*j)).1-2*(uCoord (4+48*j)).2
          let b := 2*(uCoord (4+48*j)).1+7*(uCoord (4+48*j)).2
          (a^2+b^2)*x=(a^2-b^2)*p-2*a*b*r)
    (hy : let a := 9*(uCoord (4+48*j)).1-2*(uCoord (4+48*j)).2
          let b := 2*(uCoord (4+48*j)).1+7*(uCoord (4+48*j)).2
          (a^2+b^2)*y=(a^2-b^2)*r+2*a*b*p) : False := by
  let A := (uCoord (4+48*j)).1
  let B := (uCoord (4+48*j)).2
  let a := 9*A-2*B
  let b := 2*A+7*B
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := gateCoordinates j
  change A= -7+15470*u at hu
  change B= -24+15470*v at hv
  have ha : ∃ t : Int, a= -15+15470*t := by
    refine ⟨9*u-2*v,?_⟩
    dsimp [a]; rw [hu,hv]; ring
  have hb : ∃ t : Int, b= -182+15470*t := by
    refine ⟨2*u+7*v,?_⟩
    dsimp [b]; rw [hu,hv]; ring
  have hc := normCoprime a b (4+48*j) ha hb
  rw [← hn] at hc
  obtain ⟨h1,h2⟩ := rotation_integral a b p r x y hc hx hy
  exact no_unit_rotation a b ha hb h1 h2

#print axioms castAll
#print axioms periodAll
#print axioms gateAll
#print axioms gateCoordinates
#print axioms coprimePowers
#print axioms normCoprime
#print axioms rotation_integral
#print axioms no_unit_rotation
#print axioms no_integral_transfer

-- Algebraic link of the transfer to the second point (over Q(i),
-- divide by the nonzero conjugate center and conjugate H).
theorem transfer_center {K : Type*} [CommRing K]
    (u ub v c cb : K) (h : c*cb=17) :
    cb*v*(2*c*u+ub)=34*u*v+cb*ub*v := by
  linear_combination (2*u*v)*h

theorem transfer_reflection {K : Type*} [CommRing K]
    (u ub v vb c cb : K) (h : c*cb=17) :
    (c*vb*(2*cb*ub+u))*(2*cb^2*ub*v)*(2*c*u+ub)=
    (cb*v*(2*c*u+ub))*(34*ub*vb)*(2*cb*ub+u) := by
  linear_combination (2*cb*ub*v*vb*(2*cb*ub+u)*(2*c*u+ub))*h

theorem transfer_norm (a b d e : Int) :
    (30*(a*d+b*e)+16*(a*e-b*d))^2+
    (30*(a*e-b*d)-16*(a*d+b*e))^2=
    1156*(a^2+b^2)*(d^2+e^2) := by ring

#print axioms transfer_center
#print axioms transfer_reflection
#print axioms transfer_norm

end DOAMTransfer17
