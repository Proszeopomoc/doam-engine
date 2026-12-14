import ToricStripEscape

/-! Rational coordinates for the same two Gaussian orbits.
No external height theorem or Vojta axiom. -/
namespace DOAMRationalTorus
open GlobalSeparation DOAMGaussianUpper DOAMToricCut DOAMStripEscape
set_option autoImplicit false
set_option maxHeartbeats 10000000

def F (a b : G) : Int :=
  38*a.re*b.re-a.im*b.re+a.re*b.im-30*a.im*b.im

def quad (a b : G) : Int :=
  (a.re*b.re)^2+(a.im*b.re)^2+(a.re*b.im)^2+(a.im*b.im)^2

theorem real_bezout (z : G) (h : Bez z (conj z)) :
    ∃ r s : Int, r*z.re+s*z.im=1 := by
  obtain ⟨r,s,h⟩ := h
  have H := congrArg G.re h
  refine ⟨r.re+s.re,s.im-r.im,?_⟩
  simp [mul,add,conj,one] at H
  grind

theorem axes_primitive (n : Nat) :
    (∃ r s : Int, r*(gp U n).re+s*(gp U n).im=1) ∧
    (∃ r s : Int, r*(gp V n).re+s*(gp V n).im=1) := by
  have hU : Bez U (conj U) := ⟨⟨1,1⟩,⟨-1,0⟩,by decide⟩
  have hV : Bez V (conj V) := ⟨⟨-5,2⟩,⟨4,4⟩,by decide⟩
  constructor
  · apply real_bezout
    rw [← gp_conj_g]
    exact bez_both_powers _ _ hU n n
  · apply real_bezout
    rw [← gp_conj_g]
    exact bez_both_powers _ _ hV n n

theorem segre_primitive (n : Nat) :
    ∃ r s t u : Int,
      r*((gp U n).re*(gp V n).re)+
      s*((gp U n).im*(gp V n).re)+
      t*((gp U n).re*(gp V n).im)+
      u*((gp U n).im*(gp V n).im)=1 := by
  obtain ⟨⟨a,b,ha⟩,⟨c,d,hc⟩⟩ := axes_primitive n
  refine ⟨a*c,b*c,a*d,b*d,?_⟩
  calc
    _ = (a*(gp U n).re+b*(gp U n).im)*(c*(gp V n).re+d*(gp V n).im) := by grind
    _ = 1 := by rw [ha,hc]; decide

theorem real_quad_identity (a b : G) : quad a b=norm a*norm b := by
  simp [quad,norm,Int.pow_succ]
  grind

theorem orbit_quad (n : Nat) : quad (gp U n) (gp V n)=65^n := by
  rw [real_quad_identity,norm_gp,norm_gp,show norm U=5 by decide,show norm V=13 by decide,← Int.mul_pow]
  rfl

theorem real_readout (k : Nat) :
    hard (2*k)=2*(k:Int)+2*F (gp U (2*k)) (gp V (2*k)) := by
  rw [hard_even]
  simp [F,den,mul,add,conj]
  grind

theorem rational_cubic_at_zero (k : Nat) (hz : hard (2*k)=0) :
    quad (gp U (2*k)) (gp V (2*k))*F (gp U (2*k)) (gp V (2*k)) =
    -(k:Int)*65^(2*k) := by
  have H := real_readout k
  rw [hz] at H
  have J : F (gp U (2*k)) (gp V (2*k))=-(k:Int) := by omega
  rw [orbit_quad,J,Int.mul_comm]

theorem real_coordinate_nonzero (z : G) (h : ∃ r s : Int, r*z.re+s*z.im=1)
    (hn : 1<norm z) : z.re≠0 := by
  intro hr
  obtain ⟨r,s,H⟩ := h
  rw [hr,Int.mul_zero,Int.zero_add] at H
  have A := congrArg Int.natAbs H
  rw [Int.natAbs_mul] at A
  change s.natAbs*z.im.natAbs=1 at A
  have B : z.im.natAbs=1 := by
    have hd : z.im.natAbs ∣ 1 :=
      ⟨s.natAbs,by simpa only [Nat.mul_comm] using A.symm⟩
    have hl := Nat.le_of_dvd (by decide : 0<(1:Nat)) hd
    have hp : z.im.natAbs≠0 := by
      intro h0
      rw [h0,Nat.mul_zero] at A
      omega
    omega
  have C : z.im.natAbs*z.im.natAbs=1 := by rw [B]
  have J : z.im*z.im=1 := by
    have H' := congrArg (fun x : Nat => (x:Int)) C
    simpa only [Int.natAbs_mul_self',Int.ofNat_one,Int.natCast_mul] using H'
  simp [norm,hr,J] at hn

theorem affine_chart (n : Nat) (hn : 0<n) :
    (gp U n).re≠0 ∧ (gp V n).re≠0 := by
  have H := axes_primitive n
  constructor
  · apply real_coordinate_nonzero _ H.1
    rw [norm_gp,show norm U=5 by decide]
    cases n with
    | zero => omega
    | succ k =>
      rw [Int.pow_succ]
      have hp : 0<(5:Int)^k := Int.pow_pos (by decide)
      omega
  · apply real_coordinate_nonzero _ H.2
    rw [norm_gp,show norm V=13 by decide]
    cases n with
    | zero => omega
    | succ k =>
      rw [Int.pow_succ]
      have hp : 0<(13:Int)^k := Int.pow_pos (by decide)
      omega

end DOAMRationalTorus
#print axioms DOAMRationalTorus.real_bezout
#print axioms DOAMRationalTorus.axes_primitive
#print axioms DOAMRationalTorus.segre_primitive
#print axioms DOAMRationalTorus.real_quad_identity
#print axioms DOAMRationalTorus.orbit_quad
#print axioms DOAMRationalTorus.real_readout
#print axioms DOAMRationalTorus.rational_cubic_at_zero
#print axioms DOAMRationalTorus.real_coordinate_nonzero
#print axioms DOAMRationalTorus.affine_chart
