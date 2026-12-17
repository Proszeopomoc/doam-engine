import TernaryOrbit
namespace TernaryOrbit
open GlobalSeparation DOAMFinitePrefix ZeroPhase OrbitFormula BinaryOrbit
set_option maxHeartbeats 4000000
def norm (a : G) := a.re*a.re+a.im*a.im
theorem growth (m : Nat) : (m:Int)+1 ≤ norm (gp ⟨8,1⟩ m) := by
 induction m with
 | zero => decide
 | succ m ih =>
   have h : norm (gp ⟨8,1⟩ (m+1))=65*norm (gp ⟨8,1⟩ m) := by
     rw [gp]; simp only [norm,mul]; grind
   rw [h]; omega

theorem dominates (k : Nat) : D k ≤ T k := by
 induction k with
 | zero => decide
 | succ k ih => rw [grow,D]; omega

theorem vanish (x : Int) (h : ∀ j, (T j:Int) ∣ x) : x=0 := by
 have b := dominates x.natAbs
 have l := large x.natAbs
 have d : T x.natAbs ∣ x.natAbs := Int.natAbs_dvd_natAbs.mpr (h x.natAbs)
 by_cases e : x.natAbs=0
 · omega
 have := Nat.le_of_dvd (by omega : 0<x.natAbs) d
 omega

theorem no_common_return (m : Nat) (hm : 0<m) :
 ¬ ∀ j, fastG (T j) ⟨8,1⟩ m=⟨1,0⟩ := by
 intro h
 let z := gp ⟨8,1⟩ m
 have a : z.re-1=0 := by
   apply vanish
   intro j
   have e := h j
   rw [fastG_correct] at e
   have f : z.re%(T j:Int)=1 := congrArg G.re e
   have p := positive j
   apply Int.dvd_iff_emod_eq_zero.mpr
   apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
   rw [f,Int.emod_eq_of_lt (by decide : (0:Int)≤1) (by omega : (1:Int)<T j)]
 have b : z.im=0 := by
   apply vanish
   intro j
   have e := h j
   rw [fastG_correct] at e
   exact Int.dvd_iff_emod_eq_zero.mpr (congrArg G.im e)
 have g : (m:Int)+1 ≤ norm z := growth m
 rw [norm,b,show z.re=1 by omega] at g
 omega
def level (n : Nat) := 4*n+5
theorem ample (n : Nat) :
 n<T (level n) ∧ (hard n).natAbs<T (level n) := by
 have b := dominates (4*n+5)
 rw [capacity] at b
 have e := (envelope n).1
 have m := magnitude n
 unfold level
 omega

theorem two_levels (n : Nat) :
 hard n=0 ↔ r (level n)=n ∧ r (level n+1)=n := by
 have a := ample n
 have up := grow (level n)
 constructor
 · intro h
   rw [← forced n h,← forced n h, Nat.mod_eq_of_lt a.1,
     Nat.mod_eq_of_lt (by omega : n<T (level n+1))]
   exact ⟨rfl,rfl⟩
 · rintro ⟨u,v⟩
   rw [r,u] at v
   have lo : 0 ≤ F (T (level n+1)) n := Int.emod_nonneg _ (by omega)
   have eq : F (T (level n+1)) n = (n:Int) := by omega
   have e := formula (T (level n+1)) n
   rw [eq,Int.mul_neg_one,Int.add_right_neg,Int.zero_emod] at e
   have d : T (level n+1) ∣ (hard n).natAbs :=
     Int.natAbs_dvd_natAbs.mpr (Int.dvd_iff_emod_eq_zero.mpr e.symm)
   by_cases z : (hard n).natAbs=0
   · omega
   have := Nat.le_of_dvd (by omega : 0<(hard n).natAbs) d
   omega

theorem binary_pair (k : Nat) :
 (∀ j, k≤j → j≤deadline k → digit j=digit k) ↔
 r (level (digit k))=digit k ∧ r (level (digit k)+1)=digit k :=
 (finite_test k).trans (two_levels _)
theorem coherent3 (j : Nat) : r (j+1)%T j=r j := by
 induction j with
 | zero => decide +kernel
 | succ j ih =>
   have cast (i : Nat) : (r (i+1):Int)=F (T (i+1)) (r i) := by
     have l := positive (i+1)
     rw [r]
     exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
   have h := positive (j+1)
   have g := positive (j+2)
   have dv : (T (j+1):Int) ∣ (T (j+2):Int) := by
     rw [grow (j+1),Int.natCast_mul]
     exact Int.dvd_mul_left _ _
   have hp : (1:Int)%(T (j+1):Int)=1 := Int.emod_eq_of_lt (by decide) (by omega)
   have a := ret3 ⟨8,1⟩ ⟨405088,623784,by decide⟩ j
   have b := ret3 ⟨-4,7⟩ ⟨-394592,-630476,by decide⟩ j
   apply Int.ofNat_inj.mp
   rw [Int.natCast_emod,cast (j+1),raw (T (j+2)) _ (by omega),
     Int.emod_emod_of_dvd _ dv,← raw (T (j+1)) _ (by omega),cast j]
   simp only [F,fastG_correct,← mgp_correct] at a b ⊢
   rw [reduce _ _ _ (r (j+1)) a hp,reduce _ _ _ (r (j+1)) b hp,ih]
theorem one_level (n : Nat) : hard n=0 ↔ r (level n+1)=n := by
 rw [two_levels]
 refine ⟨fun h => h.2, fun e => ⟨?_,e⟩⟩
 rw [← coherent3,e,Nat.mod_eq_of_lt (ample n).1]
#print axioms one_level
#print axioms two_levels
#print axioms binary_pair
#print axioms no_common_return
end TernaryOrbit