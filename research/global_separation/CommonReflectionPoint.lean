import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace DOAMCommonPoint
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
abbrev R := ZMod 7
def gp (a b : R) : Nat → R × R
  | 0 => (1,0)
  | n+1 => let p := gp a b n; (a*p.1-b*p.2,b*p.1+a*p.2)
theorem period (a b : R) (h : gp a b 48=(1,0)) (n : Nat) :
    gp a b (n+48)=gp a b n := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [show n+1+48=n+48+1 by omega]
    change (a*(gp a b (n+48)).1-b*(gp a b (n+48)).2,b*(gp a b (n+48)).1+a*(gp a b (n+48)).2) = (a*(gp a b n).1-b*(gp a b n).2,b*(gp a b n).1+a*(gp a b n).2)
    rw [ih]
theorem gate (a b : R) (h : gp a b 48=(1,0)) (j : Nat) :
    gp a b (4+48*j)=gp a b 4 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show 4+48*(j+1)=4+48*j+48 by omega,period a b h,ih]
theorem actual_residues (j : Nat) :
    gp 8 1 (4+48*j)=(3,0) ∧ gp (-4) 7 (4+48*j)=(4,0) := by
  constructor
  · rw [gate 8 1 (by decide)]; decide
  · rw [gate (-4) 7 (by decide)]; decide
def numY (x y s t : Int) := 2*s*t*x-(s^2-t^2)*y
def den (s t : Int) := s^2+t^2

-- The two reflected points cannot coincide after clearing denominators.
-- Hypotheses are the actual weighted orbital residues on the gate.
theorem distinct_reflections (x y z w : Int)
    (hx : (x:R)=4) (hy : (y:R)=0)
    (hz : (z:R)=2) (hw : (w:R)=4) :
    den (x+z) (y+w)*numY x y (x+z) (y-w) ≠
    den (x+z) (y-w)*numY x y (x+z) (y+w) := by
  intro h
  have H := congrArg (fun t : Int => (t:R)) h
  simp only [den,numY,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,hx,hy,hz,hw] at H
  revert H
  decide

theorem difference_identity (x y s w : Int) :
    den s (y+w)*numY x y s (y-w) -
    den s (y-w)*numY x y s (y+w) =
    4*s*w*(-s^2*x-2*s*y^2-w^2*x+x*y^2) := by
  unfold den numY
  ring

#print axioms period
#print axioms gate
#print axioms actual_residues
#print axioms distinct_reflections
#print axioms difference_identity
end DOAMCommonPoint
