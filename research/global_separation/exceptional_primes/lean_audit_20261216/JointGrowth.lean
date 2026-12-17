import Joint42
namespace Joint42
open GlobalSeparation OrbitFormula BinaryOrbit
set_option maxHeartbeats 3000000
theorem mono (i j : Nat) (le : i≤j) : r i≤r j := by
 induction j with
 | zero => rw [show i=0 by omega]; exact Nat.le_refl _
 | succ j ih =>
   by_cases e : i=j+1
   · rw [e]; exact Nat.le_refl _
   have t := Nat.mod_le (r (j+1)) (M j)
   rw [coherent] at t
   exact Nat.le_trans (ih (by omega)) t

theorem jump_size (k : Nat) (ne : r (k+1)≠r k) :
 ∃ d, 1≤d ∧ d≤41 ∧ r (k+1)=r k+M k*d := by
 have b := pos (k+1)
 have u : F (M (k+1)) (r k)<(M (k+1):Int) := Int.emod_lt_of_pos _ (by omega)
 have lt : r (k+1)<42*M k := by
   rw [r,← show M (k+1)=42*M k by rfl]
   omega
 have h := Nat.mod_add_div (r (k+1)) (M k)
 rw [coherent] at h
 refine ⟨_,?_,?_,h.symm⟩
 · by_cases e : r (k+1)/M k=0
   · rw [e,Nat.mul_zero,Nat.add_zero] at h; exact False.elim (ne h.symm)
   exact Nat.pos_of_ne_zero e
 · have p := pos k
   have e := (Nat.div_lt_iff_lt_mul (by omega : 0<M k)).mpr lt
   omega
theorem safe (k j : Nat) (ne : r (k+1)≠r k) (lo : k+1≤j)
 (hi : j≤r k+M k) : j≤r j := by
 obtain ⟨d,a,_,e⟩ := jump_size k ne
 have h := Nat.mul_le_mul_left (M k) a
 rw [Nat.mul_one] at h
 have := mono _ _ lo
 omega

def fits (n m : Nat) : Prop :=
 80*(n+1)≤m ∧ 80*(gp ⟨8,1⟩ n).re.natAbs≤m ∧
 80*(gp ⟨8,1⟩ n).im.natAbs≤m ∧ 80*(gp ⟨-4,7⟩ n).re.natAbs≤m ∧
 80*(gp ⟨-4,7⟩ n).im.natAbs≤m
theorem block (n m : Nat) (h : fits n m) :
 fits (n+14) (9682651996416*m) := by
 have a : gp ⟨8,1⟩ 14=⟨-830209161537,4831417084016⟩ := by decide +kernel
 have b : gp ⟨-4,7⟩ 14=⟨-2710831643553,-4084510997896⟩ := by decide +kernel
 unfold fits at *
 rw [gp_add _ n 14,gp_add ⟨-4,7⟩ n 14,a,b]
 simp only [mul]
 omega
theorem cap (q s : Nat) (hs : s<14) :
 fits (s+14*q) (M (10+8*q)) := by
 induction q with
 | zero =>
   have t : ∀ i : Fin 14, 80*size i.val ≤ M 10 := by decide +kernel
   have b : 80*size s ≤ M 10 := t ⟨s,hs⟩
   have := envelope s
   simp only [Nat.mul_zero,Nat.add_zero, fits]
   omega
 | succ q ih =>
   have eq (j : Nat) : M (j+8)=9682651996416*M j := by
     simp only [M]; omega
   rw [Nat.mul_succ,Nat.mul_succ 8,← Nat.add_assoc,← Nat.add_assoc,eq]
   exact block _ _ ih

def cut (n : Nat) := 10+8*(n/14)
theorem bound (n : Nat) : (hard n).natAbs < M (cut n) ∧ n < M (cut n) := by
 have b := cap (n/14) (n%14) (Nat.mod_lt _ (by decide))
 rw [Nat.mod_add_div] at b
 unfold fits at b
 simp only [hard,mul,cut]
 omega
theorem early (n : Nat) : hard n=0 ↔ r (cut n+1)=n := by
 obtain ⟨b,e⟩ := bound n
 have s : M (cut n+1)=42*M (cut n) := rfl
 constructor
 · intro h
   rw [← forced n h, Nat.mod_eq_of_lt (by omega : n<M (cut n+1))]
 · intro h
   have t := coherent (cut n)
   rw [h,Nat.mod_eq_of_lt e] at t
   rw [r,← t] at h
   have lo : 0 ≤ F (M (cut n+1)) n := Int.emod_nonneg _ (by omega)
   have eq : F (M (cut n+1)) n=(n:Int) := by omega
   have f := formula (M (cut n+1)) n
   rw [eq,Int.mul_neg_one,Int.add_right_neg,Int.zero_emod] at f
   have d : M (cut n+1) ∣ (hard n).natAbs := Int.natAbs_dvd_natAbs.mpr
     (Int.dvd_iff_emod_eq_zero.mpr f.symm)
   by_cases z : (hard n).natAbs=0
   · omega
   have := Nat.le_of_dvd (by omega : 0<(hard n).natAbs) d
   omega

theorem crossing (k : Nat) (h : cut (r k)<k) : hard (r k)=0 := by
 apply (early _).mpr
 have b := (bound (r k)).2
 have m : M (cut (r k)+1)=42*M (cut (r k)) := rfl
 exact descent _ k _ h (by omega) rfl

theorem growth_iff : (∀ n, hard n≠0) ↔ ∀ k, k ≤ cut (r k) := by
 constructor
 · exact fun hz k => Nat.le_of_not_gt (fun h => hz _ (crossing k h))
 · intro h n hz
   have t := h (cut n+1)
   rw [(early n).mp hz] at t
   omega
#print axioms safe
#print axioms early
#print axioms growth_iff
end Joint42