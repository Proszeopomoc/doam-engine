import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring
namespace DOAMCyclicReduction
open Polynomial
set_option autoImplicit false
noncomputable section

variable {R Q : Type*} [CommRing R] [CommRing Q]

theorem reduced_coeff_divisible (f : R →+* Q) (p : Nat) (D q : Polynomial R)
    (hq : q.Monic) (hker : ∀ a : R, f a=0 ↔ (p:R)∣a)
    (hfix : (AdjoinRoot.mk (q.map f) (D.map f))^p=AdjoinRoot.mk (q.map f) (D.map f))
    (n : Nat) : (p:R)∣((D^p-D) %ₘ q).coeff n := by
  have hz : AdjoinRoot.mk (q.map f) ((D^p-D).map f)=0 := by
    rw [Polynomial.map_sub,Polynomial.map_pow,map_sub,map_pow,hfix,sub_self]
  have hd := (AdjoinRoot.mk_eq_zero (f:=q.map f)).mp hz
  have he : (((D^p-D) %ₘ q).map f)=0 := by
    rw [map_modByMonic f hq]
    exact (modByMonic_eq_zero_iff_dvd (hq.map f)).mpr hd
  apply (hker _).mp
  simpa only [coeff_map,coeff_zero] using congrArg (fun P : Polynomial Q => P.coeff n) he

theorem remainder_eval (D q : Polynomial R) (z : R) (hq : q.Monic) (hz : q.eval z=0) :
    (D %ₘ q).eval z=D.eval z := by
  have he := congrArg (fun P : Polynomial R => P.eval z) (modByMonic_add_div D q)
  simpa [eval_add,eval_mul,hz] using he

theorem divided_defect_eval (p : Nat) (D W q : Polynomial R) (z : R)
    (hq : q.Monic) (hz : q.eval z=0)
    (hW : (D^p-D) %ₘ q = C (p:R)*W) :
    (D.eval z)^p-D.eval z=(p:R)*W.eval z := by
  have h := remainder_eval (D^p-D) q z hq hz
  rw [hW,eval_mul,eval_C,eval_sub,eval_pow] at h
  exact h.symm

#print axioms reduced_coeff_divisible
#print axioms remainder_eval
#print axioms divided_defect_eval
end
end DOAMCyclicReduction
