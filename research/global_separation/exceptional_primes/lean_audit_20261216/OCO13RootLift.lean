import Hard13ContactGap
namespace DOAMHard13ContactGap
open DOAMJacobianDyadic DOAMJointGrid DOAMSingleOrbit

-- Exact local isometry of the actual split-unit expression, not just at zeros.
theorem oco13_difference (I : Int) (hi : (13:Int) ∣ I-5)
    (j l e : Nat) (hjl : j≤l) (hd : (13:Nat)^e ∣ l-j) :
    (13:Int)^(e+1) ∣ F I l-F I j-48*((l-j:Nat):Int) := by
  obtain ⟨ha,hb⟩ := phase48 I hi
  obtain ⟨x,hx⟩ := power_gap (A I) j l e hjl ha hd
  obtain ⟨y,hy⟩ := power_gap (B I) j l e hjl hb hd
  have hn : (n l:Int)-(n j:Int)=48*((l-j:Nat):Int) := by
    unfold n
    push_cast
    rw [Int.ofNat_sub hjl]
    ring
  refine ⟨34*x+(4+I)*y,?_⟩
  unfold F
  linear_combination 34*hx+(4+I)*hy+hn

theorem oco13_isometry (I : Int) (hi : (13:Int) ∣ I-5)
    (j l h : Nat) (hjl : j≤l) :
    (13:Int)^h ∣ F I l-F I j ↔ (13:Nat)^h ∣ l-j := by
  induction h with
  | zero => simp
  | succ h ih =>
    constructor
    · intro hd
      have hd' := ih.mp ((pow_dvd_pow (13:Int) (by omega : h≤h+1)).trans hd)
      have H := dvd_sub hd (oco13_difference I hi j l h hjl hd')
      have H' : (13:Int)^(h+1) ∣ 48*((l-j:Nat):Int) := by
        simpa only [sub_sub_cancel] using H
      have hc : IsCoprime (13:Int) 48 := ⟨-11,3,by decide⟩
      have hc' : IsCoprime ((13:Int)^(h+1)) 48 := (cp_pow_right 48 13 hc.symm (h+1)).symm
      exact_mod_cast hc'.dvd_of_dvd_mul_left H'
    · intro hd
      have hd' := (pow_dvd_pow (13:Nat) (by omega : h≤h+1)).trans hd
      have H := oco13_difference I hi j l h hjl hd'
      have hdZ : (13:Int)^(h+1) ∣ ((l-j:Nat):Int) := by exact_mod_cast hd
      have E := dvd_add H (dvd_mul_of_dvd_right hdZ (48:Int))
      simpa only [sub_add_cancel] using E

-- Existence at every finite depth by lifting a single residue, no enumeration.
theorem oco13_root_exists (I : Int) (hi : (13:Int) ∣ I-5) (h : Nat) :
    ∃ j : Nat, j < 13^h ∧ (13:Int)^h ∣ F I j := by
  induction h with
  | zero => exact ⟨0,by decide,by simp⟩
  | succ h ih =>
    obtain ⟨j,hj,t,ht⟩ := ih
    let d : Nat := ((-3*t)%13).toNat
    have hdZ : (d:Int)=(-3*t)%13 := by dsimp [d]; omega
    have hd : d<13 := by omega
    let l := j+13^h*d
    have hl : l<13^(h+1) := by
      dsimp [l]
      rw [pow_succ]
      have E := Nat.mul_le_mul_left (13^h) (show d+1≤13 by omega)
      rw [Nat.mul_add,Nat.mul_one] at E
      omega
    have hjl : j≤l := by dsimp [l]; omega
    have he : l-j=13^h*d := by dsimp [l]; omega
    have H := oco13_difference I hi j l h hjl (by rw [he]; exact dvd_mul_right _ _)
    obtain ⟨s,hs⟩ := H
    have hdiv : (13:Int) ∣ t+48*(d:Int) := by
      refine ⟨(t+48*(d:Int))/13,?_⟩
      omega
    obtain ⟨q,hq⟩ := hdiv
    refine ⟨l,hl,s+q,?_⟩
    rw [he] at hs
    push_cast at hs
    rw [pow_succ]
    linear_combination hs+ht+(13:Int)^h*hq

theorem oco13_root_unique (I : Int) (hi : (13:Int) ∣ I-5) (h j l : Nat)
    (hj : j<13^h) (hl : l<13^h)
    (hj0 : (13:Int)^h ∣ F I j) (hl0 : (13:Int)^h ∣ F I l) : j=l := by
  wlog hle : j≤l generalizing j l
  · exact (this l j hl hj hl0 hj0 (by omega)).symm
  have hd := (oco13_isometry I hi j l h hle).mp (dvd_sub hl0 hj0)
  have H := Nat.eq_zero_of_dvd_of_lt hd (by omega : l-j<13^h)
  omega

#print axioms oco13_difference
#print axioms oco13_isometry
#print axioms oco13_root_exists
#print axioms oco13_root_unique
end DOAMHard13ContactGap
