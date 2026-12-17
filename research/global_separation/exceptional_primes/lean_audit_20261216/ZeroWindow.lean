import BinaryDeadline
import ZeroPhase

namespace BinaryOrbit
open GlobalSeparation

def zeroWindow (k : Nat) : Prop :=
  ∀ j, k ≤ j → j ≤ deadline k → digit j = digit k

theorem exists_zero_iff_window :
    (∃ n, hard n = 0) ↔ ∃ k, zeroWindow k := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨k, hk⟩ := (iff_stop n).mp hn
    exact ⟨k, fun j hj _ => (hk j hj).trans (hk k (Nat.le_refl k)).symm⟩
  · rintro ⟨k, hk⟩
    exact ⟨digit k, (finite_test k).mp hk⟩

theorem window_phase (k : Nat) (h : zeroWindow k) :
    digit k % 240 = 4 ∧ digit k % 7 = 2 ∧ digit k % 107 = 73 :=
  ZeroPhase.zero_phase _ ((finite_test k).mp h)

theorem exclude_window_eight : ¬ zeroWindow 8 := by
  intro h
  have eq := (window_phase 8 h).1
  rw [pause.2.2.2.2.2] at eq
  omega

end BinaryOrbit