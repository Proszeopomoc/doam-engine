import BinaryJump
import ZeroWindow

namespace BinaryOrbit
open GlobalSeparation

def admissible (n : Nat) : Prop :=
  n % 240 = 4 ∧ n % 7 = 2 ∧ n % 107 = 73

-- A change cannot connect two admissible candidates.
theorem jump_leaves_phase (k : Nat) (change : digit (k+1) ≠ digit k)
    (h : admissible (digit k)) : ¬ admissible (digit (k+1)) := by
  intro h'
  have a := h.1
  have b := h'.1
  rw [jump k change] at b
  have c := odd_factor k
  omega

theorem global_iff_cofinal_misses :
    (∀ n, hard n ≠ 0) ↔ ∀ K, ∃ j ≥ K, ¬ admissible (digit j) := by
  constructor
  · intro hn K
    obtain ⟨k, hk, hc⟩ := global_iff.mp hn K
    by_cases h : admissible (digit k)
    · exact ⟨k+1, by omega, jump_leaves_phase k hc h⟩
    · exact ⟨k, hk, h⟩
  · intro hm n hz
    obtain ⟨K, hK⟩ := (iff_stop n).mp hz
    obtain ⟨j, hj, miss⟩ := hm K
    apply miss
    rw [hK j hj]
    exact ZeroPhase.zero_phase n hz

-- Only a jump landing in the full phase can be the last one.
theorem global_iff_admissible_arrivals :
    (∀ n, hard n ≠ 0) ↔
      ∀ k, digit (k+1) ≠ digit k → admissible (digit (k+1)) →
        ¬ zeroWindow (k+1) := by
  constructor
  · intro hn k _ _ hw
    exact hn _ ((finite_test _).mp hw)
  · intro h n hz
    have phase := ZeroPhase.zero_phase n hz
    have eq : digit n = n := by
      rw [← exact_digits n hz n, Nat.mod_eq_of_lt (by have := large n; omega)]
    have mod3 : digit n % 3 = 1 := by rw [eq]; have := phase.1; omega
    obtain ⟨k, ha, he⟩ := origin n mod3
    have en := he.trans eq
    apply h k ha.1 (en.symm ▸ phase)
    exact (finite_test _).mpr (en.symm ▸ hz)

end BinaryOrbit