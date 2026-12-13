import Lean

namespace DOAM

-- Finite-tail induction: no algebraic assumptions are hidden in this lemma.
theorem finite_tail (P : Nat → Prop) (s L : Nat) (hL : 0 < L)
    (periodic : ∀ n, s ≤ n → (P (n + L) ↔ P n))
    (window : ∀ n, s ≤ n → n < s + L → P n)
    (n : Nat) (hn : s ≤ n) : P n := by
  by_cases h : n < s + L
  · exact window n hn h
  · have hs : s ≤ n - L := by omega
    have he : n - L + L = n := by omega
    have ih := finite_tail P s L hL periodic window (n - L) hs
    have hh := (periodic (n - L) hs).2 ih
    simpa only [he] using hh
termination_by n
decreasing_by omega

-- Arithmetic conclusion: a divisor of the correction, but not of the index,
-- separates the value from zero, for any integer-valued correction.
theorem local_separator (n c d : Int)
    (hc : d ∣ c) (hn : ¬ d ∣ n) : n + c ≠ 0 := by
  intro hz
  obtain ⟨k, hk⟩ := hc
  apply hn
  refine ⟨-k, ?_⟩
  grind

-- Generic certificate composition. The caller must separately establish
-- the periodic gate and the local lifting hypothesis for its sequence.
theorem no_zero_from_gate (u : Nat → Int) (G : Nat → Prop)
    (s L : Nat) (hL : 0 < L)
    (prefixNZ : ∀ n, n < s → u n ≠ 0)
    (periodic : ∀ n, s ≤ n → (G (n + L) ↔ G n))
    (window : ∀ n, s ≤ n → n < s + L → G n)
    (separator : ∀ n, s ≤ n → G n → u n ≠ 0)
    (n : Nat) : u n ≠ 0 := by
  by_cases h : n < s
  · exact prefixNZ n h
  · have hs : s ≤ n := by omega
    exact separator n hs (finite_tail G s L hL periodic window n hs)

end DOAM
#print axioms DOAM.finite_tail
#print axioms DOAM.local_separator
#print axioms DOAM.no_zero_from_gate
