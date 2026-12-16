import OCO13RootLift
namespace DOAMHard13ContactGap
open DOAMJacobianDyadic DOAMJointGrid DOAMSingleOrbit

-- The two Hensel representatives of the chosen square root agree at common precision.
theorem oco13_branch_compatible (I J : Int) (h : Nat)
    (hi : (13:Int) ∣ I-5) (hj : (13:Int) ∣ J-5)
    (hI : (13:Int)^h ∣ I^2+1) (hJ : (13:Int)^h ∣ J^2+1) :
    (13:Int)^h ∣ I-J := by
  obtain ⟨a,ha⟩ := hi
  obtain ⟨b,hb⟩ := hj
  have hc : IsCoprime (13:Int) (I+J) := by
    refine ⟨-3-4*(a+b),4,?_⟩
    linear_combination 4*ha+4*hb
  have hc' : IsCoprime ((13:Int)^h) (I+J) := (cp_pow_right (I+J) 13 hc.symm h).symm
  have H := dvd_sub hI hJ
  have E : (13:Int)^h ∣ (I+J)*(I-J) := by
    convert H using 1 <;> ring
  exact hc'.dvd_of_dvd_mul_left E

-- Polynomial evaluation is independent of the chosen lift.
theorem oco13_read_compatible (I J : Int) (h j : Nat)
    (hd : (13:Int)^h ∣ I-J) : (13:Int)^h ∣ F I j-F J j := by
  let m : Nat := 13^h
  have H := (ZMod.intCast_eq_intCast_iff_dvd_sub J I m).2 (by simpa [m] using hd)
  have E : ((F J j:Int):ZMod m) = ((F I j:Int):ZMod m) := by
    unfold F A B
    push_cast
    rw [H]
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub (F J j) (F I j) m).1 E

theorem oco13_root_reduce (I : Int) (hi : (13:Int) ∣ I-5) (h l : Nat)
    (hl : (13:Int)^h ∣ F I l) : (13:Int)^h ∣ F I (l%13^h) := by
  have hle : l%13^h≤l := Nat.mod_le _ _
  have he : l-l%13^h=13^h*(l/13^h) := by
    have H := Nat.mod_add_div l (13^h)
    omega
  have H := (oco13_isometry I hi (l%13^h) l h hle).mpr (by rw [he]; exact dvd_mul_right _ _)
  have E := dvd_sub hl H
  simpa only [sub_sub_cancel] using E

-- A canonical inverse system of root residues, independent of all choices.
theorem oco13_tower_compatible (I J : Int) (h k r s : Nat) (hh : h≤k)
    (hi : (13:Int) ∣ I-5) (hj : (13:Int) ∣ J-5)
    (hI : (13:Int)^h ∣ I^2+1) (hJ : (13:Int)^k ∣ J^2+1)
    (hr : r<13^h) (hr0 : (13:Int)^h ∣ F I r)
    (hs0 : (13:Int)^k ∣ F J s) : s%13^h=r := by
  have hd := pow_dvd_pow (13:Int) hh
  have H := oco13_branch_compatible I J h hi hj hI (hd.trans hJ)
  have E := oco13_read_compatible I J h s H
  have hs : (13:Int)^h ∣ F I s := by
    have T := dvd_add E (hd.trans hs0)
    simpa only [sub_add_cancel] using T
  exact oco13_root_unique I hi h _ r (Nat.mod_lt _ (by positivity)) hr (oco13_root_reduce I hi h s hs) hr0

#print axioms oco13_branch_compatible
#print axioms oco13_read_compatible
#print axioms oco13_root_reduce
#print axioms oco13_tower_compatible
end DOAMHard13ContactGap
