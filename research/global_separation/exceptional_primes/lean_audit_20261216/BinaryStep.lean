import BinaryOrbit
namespace BinaryOrbit
open GlobalSeparation OrbitFormula
-- Route 1 (active): rule out eventual constancy. Route 2: HardCutoff.lean.
theorem bounded (k : Nat) : digit k < D k := by
 cases k with
 | zero => decide
 | succ k =>
   have h := large (k+1)
   have b : F (D (k+1)) (digit k) < (D (k+1):Int) :=
     Int.emod_lt_of_pos _ (by omega)
   rw [digit]
   omega

theorem pause_iff (k : Nat) :
 digit (k+1)=digit k ↔ hard (digit k) % (D (k+1):Int)=0 := by
 have b := bounded k
 have h : digit k < D (k+1) := by rw [D]; omega
 have pos : 0 < (D (k+1):Int) := by omega
 have lo : 0 ≤ F (D (k+1)) (digit k) := Int.emod_nonneg _ (by omega)
 have hi : F (D (k+1)) (digit k) < (D (k+1):Int) := Int.emod_lt_of_pos _ pos
 rw [← formula,Int.mul_neg_one,← Int.sub_eq_add_neg,
     ← Int.emod_eq_emod_iff_emod_sub_eq_zero,
     Int.emod_eq_of_lt (by omega : 0 ≤ (digit k:Int)) (by omega),
     Int.emod_eq_of_lt lo hi,digit]
 omega

theorem plateau (k t : Nat) :
 (∀ j, k ≤ j → j ≤ k+t → digit j=digit k) ↔
 (t=0 ∨ (D (k+t):Int) ∣ hard (digit k)) := by
 induction t with
 | zero =>
   simp
   intro j a b
   rw [Nat.le_antisymm b a]
 | succ t ih =>
   rw [Nat.add_succ]
   constructor
   · intro h
     have e := (h (k+t+1) (by omega) (by omega)).trans (h (k+t) (by omega) (by omega)).symm
     have z := (pause_iff _).mp e
     rw [h (k+t) (by omega) (by omega)] at z
     exact Or.inr (Int.dvd_iff_emod_eq_zero.mpr z)
   · rintro (e|hd)
     · contradiction
     have d : (D (k+t):Int) ∣ (D (k+t+1):Int) := by
       rw [D,Int.natCast_add]
       exact Int.dvd_add (Int.dvd_refl _) (Int.dvd_refl _)
     have prev := ih.mpr (Or.inr (Int.dvd_trans d hd))
     intro j hj he
     by_cases eq : j=k+t+1
     · subst j
       have p := prev (k+t) (by omega) (by omega)
       rw [← p] at hd
       exact ((pause_iff _).mpr (Int.dvd_iff_emod_eq_zero.mp hd)).trans p
     exact prev j hj (by omega)
theorem twenty : hard 20 % 1024 = 512 := by decide +kernel
theorem no_zero_iff_changes :
 (∀ n, hard n ≠ 0) ↔ ∀ K, ∃ k ≥ K, ¬ (D (k+1):Int) ∣ hard (digit k) := by
 rw [global_iff]
 simp only [Ne, pause_iff,Int.dvd_iff_emod_eq_zero]
#print axioms twenty
#print axioms no_zero_iff_changes
#print axioms pause_iff
#print axioms plateau
end BinaryOrbit