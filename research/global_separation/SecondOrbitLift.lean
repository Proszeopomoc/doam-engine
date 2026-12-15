import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! Dimension obstruction for multiplying the same zero condition by
distinct monomial exponential shifts. This does not address arbitrary
nonlinear reductions. -/
namespace DOAMMonomialLift

theorem support_growth {G : Type*} [AddGroup G] [DecidableEq G]
    (S L T : Finset G) (grade : G → Int)
    (hne : S.Nonempty) (hS : S ⊆ T)
    (hT : ∀ s ∈ S, ∀ l ∈ L, s+l ∈ T)
    (hgrade : ∀ s ∈ S, ∀ l ∈ L, grade s < grade (s+l)) :
    S.card+L.card ≤ T.card := by
  obtain ⟨s,hs,hmax⟩ := Finset.exists_max_image S grade hne
  let E := L.image (fun l => s+l)
  have he : E.card=L.card := Finset.card_image_of_injective L
    (fun _ _ h => add_left_cancel h)
  have hd : Disjoint S E := by
    apply Finset.disjoint_left.mpr
    intro x hx hxe
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hxe
    exact (not_lt_of_ge (hmax _ hx)) (hgrade s hs l hl)
  have hu : S ∪ E ⊆ T := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hS hx
    · obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hx
      exact hT s hs l hl
  have H := Finset.card_le_card hu
  rw [Finset.card_union_of_disjoint hd,he] at H
  exact H

theorem dimension_lower_bound {G : Type*} [AddGroup G] [DecidableEq G]
    (S L T : Finset G) (grade : G → Int)
    (hne : S.Nonempty) (hS : S ⊆ T) (hL : L.card=4)
    (hT : ∀ s ∈ S, ∀ l ∈ L, s+l ∈ T)
    (hgrade : ∀ s ∈ S, ∀ l ∈ L, grade s < grade (s+l))
    (d : Nat) (hd : T.card+S.card ≤ d) :
    2*S.card+4 ≤ d := by
  have H := support_growth S L T grade hne hS hT hgrade
  omega

theorem pow_margin (t : Nat) (ht : 5 ≤ t) : (2*t)^2 < 3^t := by
  obtain ⟨r,hr⟩ : ∃ r : Nat, t=5+r := ⟨t-5,by omega⟩
  subst t
  clear ht
  induction r with
  | zero => decide
  | succ r ih =>
    rw [show 5+(r+1)=5+r+1 by omega,Nat.pow_succ]
    have hn : (5:Nat) ≤ 5+r := by omega
    have H := Nat.mul_lt_mul_of_pos_right ih (by decide : 0<3)
    have J : (2*(5+r+1))^2 ≤ (2*(5+r))^2*3 := by
      nlinarith
    exact lt_of_le_of_lt J H

-- The logarithmic criterion of Theorem 2 is 3^(d-k)<=d^2.
-- The dimension estimate excludes it for monomial lifts.
theorem no_logarithmic_case (s d k : Nat) (hs : 1≤s)
    (hd : 2*s+4≤d) (hk : k≤s) :
    d^2 < 3^(d-k) := by
  have ht : 5≤d-k := by omega
  have hdt : d≤2*(d-k) := by omega
  have h := pow_margin (d-k) ht
  have hh : d^2≤(2*(d-k))^2 := Nat.pow_le_pow_left hdt 2
  exact lt_of_le_of_lt hh h

theorem no_low_dimensional_cases (s d k : Nat)
    (hd : 2*s+4≤d) (hk : k≤s) :
    ¬ ((d=6 ∧ k=2) ∨ (d=9 ∧ k=4) ∨ (d=12 ∧ k=6)) := by
  omega

#print axioms support_growth
#print axioms dimension_lower_bound
#print axioms pow_margin
#print axioms no_logarithmic_case
#print axioms no_low_dimensional_cases
end DOAMMonomialLift
