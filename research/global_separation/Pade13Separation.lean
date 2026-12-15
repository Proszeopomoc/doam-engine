import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Arithmetic separation from two independent rational approximants.
The existence of a uniformly small pair for the actual root is NOT
proved here. All divisibility and height premises are explicit. -/
namespace DOAMPade13

theorem two_approx (m n a b c d : Int)
    (hdet : a*d-b*c ≠ 0)
    (h1 : m ∣ b*n-a) (h2 : m ∣ d*n-c)
    (hs1 : (b*n-a).natAbs < m.natAbs)
    (hs2 : (d*n-c).natAbs < m.natAbs) : False := by
  have e1 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h1 hs1
  have e2 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h2 hs2
  apply hdet
  have ea : a = b*n := by omega
  have ec : c = d*n := by omega
  rw [ea, ec]
  ring

theorem transfer_contact (m r n a b : Int)
    (hr : m ∣ n-r) (ha : m ∣ b*r-a) : m ∣ b*n-a := by
  obtain ⟨x,hx⟩ := hr
  obtain ⟨y,hy⟩ := ha
  refine ⟨b*x+y, ?_⟩
  calc
    b*n-a = b*(n-r)+(b*r-a) := by ring
    _ = m*(b*x+y) := by rw [hx,hy]; ring

theorem residual_bound (n a b : Int) (H : Nat)
    (ha : a.natAbs ≤ H) (hb : b.natAbs ≤ H) :
    (b*n-a).natAbs ≤ H*(n.natAbs+1) := by
  calc
    (b*n-a).natAbs ≤ (b*n).natAbs + a.natAbs := by
      simpa [sub_eq_add_neg] using Int.natAbs_add_le (b*n) (-a)
    _ = b.natAbs*n.natAbs+a.natAbs := by rw [Int.natAbs_mul]
    _ ≤ H*n.natAbs+H := Nat.add_le_add (Nat.mul_le_mul_right _ hb) ha
    _ = H*(n.natAbs+1) := by ring

theorem certificate_excludes (m : Nat) (r n a b c d : Int) (H : Nat)
    (hr : (m:Int) ∣ n-r)
    (h1 : (m:Int) ∣ b*r-a) (h2 : (m:Int) ∣ d*r-c)
    (ha : a.natAbs ≤ H) (hb : b.natAbs ≤ H)
    (hc : c.natAbs ≤ H) (hd : d.natAbs ≤ H)
    (hdet : a*d-b*c ≠ 0) (hsize : H*(n.natAbs+1) < m) : False := by
  apply two_approx (m:Int) n a b c d hdet
    (transfer_contact _ _ _ _ _ hr h1)
    (transfer_contact _ _ _ _ _ hr h2)
  · simpa using lt_of_le_of_lt (residual_bound n a b H ha hb) hsize
  · simpa using lt_of_le_of_lt (residual_bound n c d H hc hd) hsize

theorem index_margin (k : Nat) (hk : 1 ≤ k) : 4*k+1 < 13^k := by
  obtain ⟨j,rfl⟩ : ∃ j : Nat, k = j+1 := ⟨k-1, by omega⟩
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show j+1+1=j+1+1 by rfl, Nat.pow_succ]
    omega

-- At a zero n=4k, the exact 13-adic contact gives the first
-- divisibility premise (once the true root residue is instantiated).
theorem four_block_exclusion (k : Nat) (hk : 1 ≤ k)
    (r a b c d : Int)
    (hr : ((13^(4*k):Nat):Int) ∣ ((4*k:Nat):Int)-r)
    (h1 : ((13^(4*k):Nat):Int) ∣ b*r-a)
    (h2 : ((13^(4*k):Nat):Int) ∣ d*r-c)
    (ha : a.natAbs ≤ 13^(3*k)) (hb : b.natAbs ≤ 13^(3*k))
    (hc : c.natAbs ≤ 13^(3*k)) (hd : d.natAbs ≤ 13^(3*k))
    (hdet : a*d-b*c ≠ 0) : False := by
  apply certificate_excludes (13^(4*k)) r ((4*k:Nat):Int) a b c d
    (13^(3*k)) hr h1 h2 ha hb hc hd hdet
  change 13^(3*k)*(4*k+1) < 13^(4*k)
  have hp : 0 < (13:Nat)^(3*k) := Nat.pow_pos (by decide)
  have h := Nat.mul_lt_mul_of_pos_left (index_margin k hk) hp
  rw [← Nat.pow_add, show 3*k+k=4*k by omega] at h
  exact h

-- A universal construction independent of the actual residue is impossible:
-- if r itself is small, every pair in the proposed size box is dependent.
theorem small_residue_forces_dependence (m : Nat) (r a b c d : Int) (H : Nat)
    (h1 : (m:Int) ∣ b*r-a) (h2 : (m:Int) ∣ d*r-c)
    (ha : a.natAbs ≤ H) (hb : b.natAbs ≤ H)
    (hc : c.natAbs ≤ H) (hd : d.natAbs ≤ H)
    (hsize : H*(r.natAbs+1) < m) : a*d-b*c=0 := by
  by_contra hn
  exact certificate_excludes m r r a b c d H (by simp) h1 h2 ha hb hc hd hn hsize

#print axioms two_approx
#print axioms transfer_contact
#print axioms residual_bound
#print axioms certificate_excludes
#print axioms index_margin
#print axioms four_block_exclusion
#print axioms small_residue_forces_dependence
end DOAMPade13
