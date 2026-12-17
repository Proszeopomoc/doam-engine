import JointGrowth
namespace Joint42
open GlobalSeparation OrbitFormula BinaryOrbit
theorem small (k : Nat) : r k < M k := by
 cases k with
 | zero => decide
 | succ k =>
   have h := pos (k+1)
   have b : F (M (k+1)) (r k)<(M (k+1):Int) := Int.emod_lt_of_pos _ (by omega)
   rw [r]; omega
theorem same (k : Nat) : r (k+1)=r k ↔ (M (k+1):Int) ∣ hard (r k) := by
 have b := small k
 have s : M (k+1)=42*M k := rfl
 have l : 0 ≤ F (M (k+1)) (r k) := Int.emod_nonneg _ (by omega)
 have u : F (M (k+1)) (r k)<(M (k+1):Int) := Int.emod_lt_of_pos _ (by omega)
 rw [Int.dvd_iff_emod_eq_zero,← formula,Int.mul_neg_one,← Int.sub_eq_add_neg,
 ← Int.emod_eq_emod_iff_emod_sub_eq_zero,Int.emod_eq_of_lt (by omega : 0≤(r k:Int)) (by omega),
 Int.emod_eq_of_lt l u,r]
 omega
theorem interval (k t : Nat) :
 (∀ j, k≤j → j≤k+t → r j=r k) ↔ t=0 ∨ (M (k+t):Int) ∣ hard (r k) := by
 induction t with
 | zero => simp; intro j a b; rw [Nat.le_antisymm b a]
 | succ t ih =>
   rw [Nat.add_succ]
   constructor
   · intro h
     have e := (h (k+t+1) (by omega) (by omega)).trans (h (k+t) (by omega) (by omega)).symm
     have z := (same _).mp e
     rw [h (k+t) (by omega) (by omega)] at z
     exact Or.inr z
   · rintro (e|hd)
     · contradiction
     have d : (M (k+t):Int) ∣ (M (k+t+1):Int) := by
       rw [show M (k+t+1)=42*M (k+t) by rfl,Int.natCast_mul]
       exact Int.dvd_mul_left _ _
     have prev := ih.mpr (Or.inr (Int.dvd_trans d hd))
     intro j lo hi
     by_cases eq : j=k+t+1
     · subst j
       have p := prev (k+t) (by omega) (by omega)
       rw [← p] at hd
       exact ((same _).mpr hd).trans p
     exact prev j lo (by omega)
#print axioms interval
end Joint42