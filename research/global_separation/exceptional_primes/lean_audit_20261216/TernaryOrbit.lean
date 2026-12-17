import BinaryJump
namespace TernaryOrbit
open GlobalSeparation DOAMFinitePrefix ZeroPhase OrbitFormula
set_option maxHeartbeats 5000000
def T (j : Nat) := 8*3^j
def r : Nat → Nat
 | 0 => 4
 | j+1 => (F (T (j+1)) (r j)).toNat
theorem grow (j : Nat) : T (j+1)=3*T j := by
 unfold T
 rw [Nat.pow_succ]
 grind
theorem positive (j : Nat) : 8 ≤ T j := by
 induction j with
 | zero => decide
 | succ j ih => rw [grow]; omega
def Base (a : G) := ∃ u v : Int,
 (gp a 8).re=1+24*u ∧ (gp a 8).im=24*v
theorem lift3 (a : G) (base : Base a) (j : Nat) :
 ∃ u v : Int, (gp a (T j)).re=1+3*(T j:Int)*u ∧ (gp a (T j)).im=3*(T j:Int)*v := by
 induction j with
 | zero => exact base
 | succ j ih =>
   obtain ⟨u,v,hu,hv⟩ := ih
   let z : Int := T j
   refine ⟨u+3*z*(u*u-v*v)+3*z*z*(u*u*u-3*u*v*v),
     v+6*z*u*v+3*z*z*(3*u*u*v-v*v*v),?_⟩
   rw [grow,show 3*T j=T j+T j+T j by omega,gp_add,gp_add a (T j) (T j)]
   simp only [mul,hu,hv,Int.natCast_add]
   unfold z
   constructor <;> grind
theorem ret3 (a : G) (base : Base a) (j : Nat) :
 fastG (T (j+1)) a (T j)=⟨1,0⟩ := by
 obtain ⟨u,v,hu,hv⟩ := lift3 a base j
 have h := positive j
 have e : (T (j+1):Int)=3*(T j:Int) := by rw [grow]; omega
 rw [fastG_correct,e]
 apply geq
 · simp only [modG,hu,Int.add_mul_emod_self_left]
   apply Int.emod_eq_of_lt <;> omega
 · simp only [modG,hv,Int.mul_emod_right]
theorem forced (n : Nat) (hz : hard n=0) (j : Nat) : n%T j=r j := by
 induction j with
 | zero =>
   have h := BinaryOrbit.kernel48 n hz
   exact (Nat.mod_mod_of_dvd n (show 8 ∣ 48 by decide)).symm.trans (by rw [h]; rfl)
 | succ j ih =>
   have h := positive (j+1)
   have hp : (1:Int)%(T (j+1):Int)=1 := Int.emod_eq_of_lt (by decide) (by omega)
   have hf : 0 ≤ F (T (j+1)) (r j) := Int.emod_nonneg _ (by omega)
   rw [r]
   exact predict n _ _ _ _ hz ih hp
     (ret3 _ ⟨405088,623784,by decide⟩ j) (ret3 _ ⟨-394592,-630476,by decide⟩ j)
     (Int.toNat_of_nonneg hf).symm
open BinaryOrbit
theorem mismatch (k j : Nat) (miss : digit k % T j ≠ r j) :
 ∃ i, k ≤ i ∧ i < deadline k ∧ digit (i+1)≠digit i := by
 apply Classical.byContradiction
 intro hn
 apply miss
 apply forced
 apply (finite_test k).mp
 intro i lo hi
 induction i with
 | zero => rw [show k=0 by omega]
 | succ i ih =>
   by_cases e : k=i+1
   · rw [e]
   have eq : digit (i+1)=digit i := Classical.byContradiction
     (fun ne => hn ⟨i,by omega,by omega,ne⟩)
   exact eq.trans (ih (by omega) (by omega))
theorem powers (n : Nat) (hz : hard n=0) (j : Nat) :
 n%3^j = r j%3^j := by
 rw [← forced n hz j]
 exact (Nat.mod_mod_of_dvd n (show 3^j ∣ T j from Nat.dvd_mul_left _ _)).symm
theorem example532 : digit 8%3=1 ∧ digit 8%9=1 ∧ digit 8%27≠r 3%27 := by native_decide
theorem next532 : ∃ i, 8 ≤ i ∧ i < deadline 8 ∧ digit (i+1)≠digit i :=
 mismatch 8 3 (by native_decide)
#print axioms powers
#print axioms mismatch
#print axioms forced
#eval (List.range 8).map fun i => (i,r i,r i%3^i)
end TernaryOrbit