import ZeroPhase
import PhaseAudit
namespace PhaseBridge
open GlobalSeparation DOAMFinitePrefix ZeroPhase
set_option maxHeartbeats 2000000
def a : G := ⟨8,1⟩
def b : G := ⟨-4,7⟩
def state (p : Nat) (z : G) (k : Nat) := mgp p z (4+240*k)
def advance (p : Nat) (x s : G) := modG p (mul x s)
def value (p : Nat) (x y : G) : Int := (4+68*x.re+2*(mul ⟨4,1⟩ y).re)%(p:Int)
def good (p d i : Nat) (x y : G) : Bool :=
 value p x y != 0 || Nat.gcd i d != 1 ||
 (4+240*i)% (Nat.gcd d 749) != 157684 % (Nat.gcd d 749)
def run (p d : Nat) (s t : G) (k : Nat) (x y : G) : Nat → Bool
 | 0 => decide (x=state p a 0) && decide (y=state p b 0)
 | r+1 => if good p d k x y then
    run p d s t (k+1) (advance p x s) (advance p y t) r else false
def audit (p : Nat) : Bool :=
 let d := PhaseAudit.width p
 decide (4<p ∧ 0<d ∧ d<p) &&
 run p d (mgp p a 240) (mgp p b 240) 0 (state p a 0) (state p b 0) d
theorem tested : PhaseAudit.primes.all audit = true := by native_decide
#print axioms tested
end PhaseBridge