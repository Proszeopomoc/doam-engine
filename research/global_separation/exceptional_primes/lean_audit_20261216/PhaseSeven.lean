import Std
namespace PhaseSeven
-- The finite phase scan and the trace reduction are external hypotheses.
theorem incompatible (n : Nat) (seed : n % 7 = 2)
    (hit : n % 1000356 = 488176) : False := by
  omega

theorem restrict_index (w : Nat) (seed : (4 + 240*w) % 7 = 2) :
    w % 7 = 6 := by
  omega
end PhaseSeven
