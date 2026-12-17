import BinaryDeadline
namespace BinaryOrbit
open GlobalSeparation DOAMFinitePrefix ZeroPhase OrbitFormula
theorem raw (m n : Nat) (hm : 0<m) :
 F m n = ((n:Int)-hard n)%(m:Int) := by
 have e := formula m n
 rw [Int.mul_neg_one,← Int.sub_eq_add_neg] at e
 have h : F m n < (m:Int) := Int.emod_lt_of_pos _ (by omega)
 have l : 0 ≤ F m n := Int.emod_nonneg _ (by omega)
 symm
 rw [Int.sub_emod,← e,← Int.sub_emod,show (n:Int)-(n-F m n)=F m n by omega]
 exact Int.emod_eq_of_lt l h

theorem phase (k n : Nat) :
 F (D (k+1)) n = F (D (k+1)) (n%D k) := by
 have h := large (k+1)
 have hp : (1:Int)%(D (k+1):Int)=1 := Int.emod_eq_of_lt (by decide) (by omega)
 have a := ret ⟨8,1⟩ ⟨464,252,by decide⟩ k
 have b := ret ⟨-4,7⟩ ⟨-256,462,by decide⟩ k
 simp only [F,fastG_correct,← mgp_correct] at a b ⊢
 rw [reduce _ _ _ n a hp,reduce _ _ _ n b hp]
theorem cast_digit (k : Nat) :
 (digit (k+1):Int)=F (D (k+1)) (digit k) := by
 have l := large (k+1)
 rw [digit]
 exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

theorem coherent (k : Nat) : digit (k+1)%D k=digit k := by
 induction k with
 | zero => decide +kernel
 | succ k ih =>
   have h := large (k+1)
   have g := large (k+2)
   have dv : (D (k+1):Int) ∣ (D (k+2):Int) := by
     rw [D,Int.natCast_add]; exact Int.dvd_add (Int.dvd_refl _) (Int.dvd_refl _)
   apply Int.ofNat_inj.mp
   rw [Int.natCast_emod,cast_digit (k+1),raw (D (k+2)) (digit (k+1)) (by omega),
     Int.emod_emod_of_dvd _ dv,← raw (D (k+1)) (digit (k+1)) (by omega),phase k,ih,cast_digit k]

theorem jump (k : Nat) (ne : digit (k+1)≠digit k) :
 digit (k+1)=digit k+D k := by
 have h := coherent k
 have b := bounded (k+1)
 rw [D] at b
 by_cases e : digit (k+1)<D k
 · rw [Nat.mod_eq_of_lt e] at h; contradiction
 rw [Nat.mod_eq_sub_mod (by omega : D k ≤ digit (k+1)),
     Nat.mod_eq_of_lt (by omega : digit (k+1)-D k<D k)] at h
 omega

theorem odd_factor (k : Nat) : D k % 3 ≠ 0 := by
 induction k with
 | zero => decide
 | succ k ih => rw [D]; omega

theorem after_match (k : Nat) (ne : digit (k+1)≠digit k)
 (h : digit k % 3 = 1) :
 ∃ j, k+1 ≤ j ∧ j < deadline (k+1) ∧ digit (j+1) ≠ digit j := by
 apply forced_change
 have := odd_factor k
 rw [jump k ne]
 omega
def Arrival (k : Nat) : Prop :=
 digit (k+1)≠digit k ∧ digit (k+1)%3=1

theorem origin (j : Nat) (h : digit j%3=1) :
 ∃ k, Arrival k ∧ digit (k+1)=digit j := by
 induction j with
 | zero => contradiction
 | succ j ih =>
   by_cases e : digit (j+1)=digit j
   · rw [e] at h ⊢
     exact ih h
   · exact ⟨j,⟨e,h⟩,rfl⟩

theorem arrival_iff :
 (∀ n, hard n≠0) ↔
 ∀ k, Arrival k → ∃ j, k+1 ≤ j ∧ j < deadline (k+1) ∧ digit (j+1)≠digit j := by
 constructor
 · intro h k _
   apply Classical.byContradiction
   intro hn
   apply h (digit (k+1))
   apply (finite_test _).mp
   intro j lo hi
   induction j with
   | zero => omega
   | succ j ih =>
     by_cases e : k+1=j+1
     · rw [e]
     have eq : digit (j+1)=digit j := Classical.byContradiction
       (fun ne => hn ⟨j,by omega,by omega,ne⟩)
     exact eq.trans (ih (by omega) (by omega))
 · intro h n hz
   have hn := kernel48 n hz
   have v : digit n=n := by
     rw [← exact_digits n hz n,Nat.mod_eq_of_lt (by have := large n; omega)]
   obtain ⟨k,ak,e⟩ := origin n (by rw [v]; omega)
   obtain ⟨j,lo,hi,ne⟩ := h k ak
   have fixed := (finite_test (k+1)).mpr (by rw [e,v]; exact hz)
   exact ne ((fixed (j+1) (by omega) (by omega)).trans (fixed j lo (by omega)).symm)

theorem example_arrival : Arrival 7 ∧ digit 8=532 ∧ digit 9=1556 := by
 unfold Arrival
 native_decide
#print axioms jump
#print axioms after_match
#print axioms arrival_iff
end BinaryOrbit