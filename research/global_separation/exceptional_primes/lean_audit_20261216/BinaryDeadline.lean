import BinaryStep
namespace BinaryOrbit
open GlobalSeparation
set_option maxHeartbeats 3000000
def size : Nat → Nat
 | 0 => 1
 | n+1 => 16*size n
theorem envelope (n : Nat) :
 n+1 ≤ size n ∧
 (gp ⟨8,1⟩ n).re.natAbs ≤ size n ∧
 (gp ⟨8,1⟩ n).im.natAbs ≤ size n ∧
 (gp ⟨-4,7⟩ n).re.natAbs ≤ size n ∧
 (gp ⟨-4,7⟩ n).im.natAbs ≤ size n := by
 induction n with
 | zero => decide
 | succ n ih =>
   simp only [gp,mul,size]
   omega
theorem magnitude (n : Nat) : (hard n).natAbs < 80*size n := by
 have h := envelope n
 simp only [hard,mul]
 omega
theorem capacity (n : Nat) : D (4*n+5)=128*size n := by
 induction n with
 | zero => decide
 | succ n ih =>
   rw [show 4*(n+1)+5=4*n+5+1+1+1+1 by omega,D,D,D,D,ih,size]
   omega
theorem monoD (i j : Nat) (h : i≤j) : D i ≤ D j := by
 induction j with
 | zero => rw [show i=0 by omega]; exact Nat.le_refl _
 | succ j ih =>
   by_cases e : i=j+1
   · rw [e]; exact Nat.le_refl _
   have := ih (by omega)
   rw [D]
   omega

def deadline (k : Nat) := max (k+1) (4*digit k+5)
theorem finite_test (k : Nat) :
 (∀ j, k≤j → j≤deadline k → digit j=digit k) ↔ hard (digit k)=0 := by
 have lt : k < deadline k := by unfold deadline; omega
 have h := plateau k (deadline k-k)
 rw [show k+(deadline k-k)=deadline k by omega] at h
 rw [h]
 constructor
 · rintro (e|dv)
   · omega
   have d : D (deadline k) ∣ (hard (digit k)).natAbs :=
     Int.natAbs_dvd_natAbs.mpr dv
   have m := magnitude (digit k)
   have b := monoD (4*digit k+5) (deadline k) (by unfold deadline; omega)
   rw [capacity] at b
   by_cases z : (hard (digit k)).natAbs=0
   · omega
   have := Nat.le_of_dvd (by omega : 0<(hard (digit k)).natAbs) d
   omega
 · intro e
   rw [e]
   exact Or.inr (Int.dvd_zero _)
theorem forced_change (k : Nat) (miss : digit k % 48 ≠ 4) :
 ∃ j, k ≤ j ∧ j < deadline k ∧ digit (j+1) ≠ digit j := by
 apply Classical.byContradiction
 intro hn
 apply miss
 apply kernel48
 apply (finite_test k).mp
 intro j lo hi
 induction j with
 | zero => rw [show k=0 by omega]
 | succ j ih =>
   by_cases e : k=j+1
   · rw [e]
   have eq : digit (j+1)=digit j := Classical.byContradiction
     (fun ne => hn ⟨j,by omega,by omega,ne⟩)
   exact eq.trans (ih (by omega) (by omega))

theorem forever (k : Nat) :
 (∀ j, k≤j → j≤deadline k → digit j=digit k) ↔
 (∀ j, k≤j → digit j=digit k) := by
 constructor
 · intro h j lo
   have e := exact_digits _ ((finite_test k).mp h) j
   have lt := Nat.lt_of_lt_of_le (bounded k) (monoD k j lo)
   rw [Nat.mod_eq_of_lt lt] at e
   exact e.symm
 · exact fun h j lo _ => h j lo
theorem example20 : deadline 3=85 ∧ digit 3%48≠4 := by native_decide
theorem limitation : digit 8%48=4 ∧ digit 9≠digit 8 := by native_decide
#print axioms forced_change
#print axioms forever
#print axioms finite_test
end BinaryOrbit