import BinaryOrbit
namespace HardCutoff
open BinaryOrbit GlobalSeparation ZeroPhase
theorem single (k : Nat) :
 (∃ n, n < D k ∧ hard n = 0) ↔ digit k < D k ∧ hard (digit k)=0 := by
 constructor
 · rintro ⟨n,lt,hz⟩
   have e := exact_digits n hz k
   rw [Nat.mod_eq_of_lt lt] at e
   exact e ▸ (show n < D k ∧ hard n=0 from ⟨lt,hz⟩)
 · exact fun h => ⟨digit k,h⟩
theorem reject (k : Nat) (miss : digit k % 240 ≠ 4 ∨ digit k % 7 ≠ 2 ∨ digit k % 107 ≠ 73) :
 ∀ n, hard n=0 → D k ≤ n := by
 intro n hz
 apply Nat.le_of_not_gt
 intro lt
 obtain ⟨a,b,c⟩ := zero_phase _ ((single k).mp ⟨n,lt,hz⟩).2
 simp [a,b,c] at miss
theorem close_if (k : Nat) (bound : ∀ n, hard n=0 → n<D k)
 (miss : digit k % 240 ≠ 4 ∨ digit k % 7 ≠ 2 ∨ digit k % 107 ≠ 73) :
 ∀ n, hard n ≠ 0 := by
 intro n hz
 exact Nat.not_lt_of_ge (reject k miss n hz) (bound n hz)
theorem example256 : ∀ n, hard n=0 → 2^256 ≤ n := by
 rw [show (2:Nat)^256=D 254 by native_decide]
 exact reject 254 (by native_decide)
#print axioms single
#print axioms close_if
#print axioms example256
end HardCutoff