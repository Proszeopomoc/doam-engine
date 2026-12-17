import TernaryOrbit
namespace Joint42
open GlobalSeparation DOAMFinitePrefix ZeroPhase OrbitFormula BinaryOrbit
set_option maxHeartbeats 5000000
def M : Nat → Nat
 | 0 => 48
 | j+1 => 42*M j
def r : Nat → Nat
 | 0 => 4
 | j+1 => (F (M (j+1)) (r j)).toNat
theorem pos (j : Nat) : 48≤M j := by
 induction j with
 | zero => decide
 | succ j ih => rw [M]; omega
def Base (a : G) := ∃ u v : Int,
 (gp a 48).re=1+2016*u ∧ (gp a 48).im=2016*v
theorem A : Base ⟨8,1⟩ :=
 ⟨15262943264723841347143643601711161127632,-4958999772723819925570234958227866318324,by decide +kernel⟩
theorem B : Base ⟨-4,7⟩ :=
 ⟨15683189622299855609441457252310873962512,-3403921138780962203815277813902985063914,by decide +kernel⟩
theorem expand (a : G) (m : Nat) (u v : Int)
 (h : (gp a m).re=1+42*(m:Int)*u) (g : (gp a m).im=42*(m:Int)*v) (k : Nat) :
 ∃ s t : Int, (gp a (k*m)).re=1+42*m*(k:Int)*u+42*42*m*s ∧
 (gp a (k*m)).im=42*m*(k:Int)*v+42*42*m*t := by
 induction k with
 | zero => exact ⟨0,0,by simp [gp]⟩
 | succ k ih =>
   obtain ⟨s,t,hs,ht⟩ := ih
   refine ⟨s+m*((k*u+42*s)*u-(k*v+42*t)*v),
     t+m*((k*u+42*s)*v+(k*v+42*t)*u),?_⟩
   rw [Nat.succ_mul,gp_add]
   simp only [mul,hs,ht,h,g,Int.natCast_succ]
   constructor <;> grind
theorem lift42 (a : G) (base : Base a) (j : Nat) :
 ∃ u v : Int, (gp a (M j)).re=1+42*(M j:Int)*u ∧ (gp a (M j)).im=42*(M j:Int)*v := by
 induction j with
 | zero => exact base
 | succ j ih =>
   obtain ⟨u,v,h,g⟩ := ih
   obtain ⟨s,t,hs,ht⟩ := expand a _ u v h g 42
   refine ⟨u+s,v+t,?_⟩
   rw [M,Int.natCast_mul,hs,ht]
   constructor <;> grind
theorem ret (a : G) (base : Base a) (j : Nat) :
 fastG (M (j+1)) a (M j)=⟨1,0⟩ := by
 obtain ⟨u,v,hu,hv⟩ := lift42 a base j
 have h := pos j
 have e : (M (j+1):Int)=42*(M j:Int) := by rw [M]; omega
 rw [fastG_correct,e]
 apply geq
 · simp only [modG,hu,Int.add_mul_emod_self_left]
   apply Int.emod_eq_of_lt <;> omega
 · simp only [modG,hv,Int.mul_emod_right]
theorem forced (n : Nat) (hz : hard n=0) (j : Nat) : n%M j=r j := by
 induction j with
 | zero => exact kernel48 n hz
 | succ j ih =>
   have h := pos (j+1)
   have hp : (1:Int)%(M (j+1):Int)=1 := Int.emod_eq_of_lt (by decide) (by omega)
   have hf : 0 ≤ F (M (j+1)) (r j) := Int.emod_nonneg _ (by omega)
   exact predict n _ _ _ _ hz ih hp (ret _ A j) (ret _ B j) (Int.toNat_of_nonneg hf).symm

theorem coherent (j : Nat) : r (j+1)%M j=r j := by
 induction j with
 | zero => decide +kernel
 | succ j ih =>
   have cast (i : Nat) : (r (i+1):Int)=F (M (i+1)) (r i) := by
     have l := pos (i+1)
     rw [r]
     exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
   have h := pos (j+1)
   have g := pos (j+2)
   have dv : (M (j+1):Int) ∣ (M (j+2):Int) := by
     rw [show M (j+2)=42*M (j+1) by rfl,Int.natCast_mul]
     exact Int.dvd_mul_left _ _
   have hp : (1:Int)%(M (j+1):Int)=1 := Int.emod_eq_of_lt (by decide) (by omega)
   have a := ret _ A j
   have b := ret _ B j
   apply Int.ofNat_inj.mp
   rw [Int.natCast_emod,cast (j+1),raw (M (j+2)) _ (by omega),
     Int.emod_emod_of_dvd _ dv,← raw (M (j+1)) _ (by omega),cast j]
   simp only [F,fastG_correct,← mgp_correct] at a b ⊢
   rw [reduce _ _ _ (r (j+1)) a hp,reduce _ _ _ (r (j+1)) b hp,ih]

theorem ample (n : Nat) : 48*size n ≤ M n := by
 induction n with
 | zero => decide
 | succ n ih => rw [M,size]; omega

theorem diagonal (n : Nat) : hard n=0 ↔ r (n+1)=n := by
 have b := ample n
 have e := (envelope n).1
 have s : M (n+1)=42*M n := rfl
 constructor
 · intro h
   rw [← forced n h, Nat.mod_eq_of_lt (by omega : n<M (n+1))]
 · intro h
   have t := coherent n
   rw [h,Nat.mod_eq_of_lt (by omega : n<M n)] at t
   rw [r,← t] at h
   have lo : 0 ≤ F (M (n+1)) n := Int.emod_nonneg _ (by omega)
   have eq : F (M (n+1)) n=(n:Int) := by omega
   have f := formula (M (n+1)) n
   rw [eq,Int.mul_neg_one,Int.add_right_neg,Int.zero_emod] at f
   have d : M (n+1) ∣ (hard n).natAbs := Int.natAbs_dvd_natAbs.mpr
     (Int.dvd_iff_emod_eq_zero.mpr f.symm)
   by_cases z : (hard n).natAbs=0
   · omega
   have := Nat.le_of_dvd (by omega : 0<(hard n).natAbs) d
   have := magnitude n
   omega
theorem descent (i j n : Nat) (le : i≤j) (lt : n<M i) (h : r j=n) : r i=n := by
 induction j with
 | zero => rw [show i=0 by omega]; exact h
 | succ j ih =>
   by_cases e : i=j+1
   · rw [e]; exact h
   have hmon (k : Nat) (hk : i≤k) : M i ≤ M k := by
     induction k with
     | zero => rw [show i=0 by omega]; exact Nat.le_refl _
     | succ k prev =>
       by_cases eq : i=k+1
       · rw [eq]; exact Nat.le_refl _
       have := prev (by omega)
       rw [show M (k+1)=42*M k by rfl]; omega
   have c := coherent j
   rw [h,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le lt (hmon j (by omega)))] at c
   exact ih (by omega) c.symm

theorem global : (∀ n, hard n≠0) ↔ ∀ k, k ≤ r k := by
 constructor
 · intro h k
   apply Nat.le_of_not_gt
   intro lt
   apply h (r k)
   apply (diagonal _).mpr
   have a := ample (r k+1)
   have b := (envelope (r k+1)).1
   exact descent _ k _ lt (by omega) rfl
 · intro h n hz
   have t := h (n+1)
   rw [(diagonal n).mp hz] at t
   omega
#print axioms global
#print axioms diagonal
theorem first_pause : (∀ i : Fin 37, r i.val ≠ r (i.val+1)) ∧
 r 37=r 38 ∧ r 38≠r 39 := by native_decide
theorem finite_check : ∀ n, hard n=0 → 2^1024 ≤ n := by
 intro n hz
 have b : 2^1024 ≤ r 200 := by native_decide
 rw [← forced n hz] at b
 exact Nat.le_trans b (Nat.mod_le _ _)
#print axioms first_pause
#print axioms finite_check
end Joint42