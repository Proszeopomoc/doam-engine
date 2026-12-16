import Lean
namespace OCOOperatorStructure
-- Extensional form of the existing polynomial root_criterion.
def contact {A : Type} (orb w k : A → Prop) : A → Prop :=
  fun z => orb z ∧ w z ∧ k z

theorem idempotent {A : Type} (o w k : A → Prop) :
    contact o (contact o w k) k = contact o w k := by
  funext z
  apply propext
  simp only [contact]
  constructor
  · intro h; exact h.2.1
  · intro h; exact ⟨h.1,h,h.2.2⟩

theorem monotone {A : Type} (o w k w' k' : A → Prop)
    (hw : ∀ z, w z → w' z) (hk : ∀ z, k z → k' z) :
    ∀ z, contact o w k z → contact o w' k' z := by
  intro z h
  exact ⟨h.1,hw z h.2.1,hk z h.2.2⟩

theorem transport {A : Type} (f : A → A) (o w k : A → Prop) :
    (fun z => contact o w k (f z)) =
      contact (fun z => o (f z)) (fun z => w (f z)) (fun z => k (f z)) := rfl

theorem reflection_criterion {A : Type} (f : A → A) (o w k : A → Prop)
    (ho : ∀ z, o (f z) ↔ o z) :
    (∀ z, contact o w k (f z) ↔ contact o w k z) ↔
      (∀ z, o z → ((w (f z) ∧ k (f z)) ↔ (w z ∧ k z))) := by
  constructor
  · intro h z hz
    constructor
    · intro a
      exact ((h z).1 ⟨(ho z).2 hz,a⟩).2
    · intro a
      exact ((h z).2 ⟨hz,a⟩).2
  · intro h z
    constructor
    · intro a
      have hz := (ho z).1 a.1
      exact ⟨hz,(h z hz).1 a.2⟩
    · intro a
      exact ⟨(ho z).2 a.1,(h z a.1).2 a.2⟩

theorem reflection_not_automatic :
    ¬ (∀ z : Bool, contact (fun _ => True) (fun x => x = true)
      (fun _ => True) (!z) ↔ contact (fun _ => True) (fun x => x = true)
      (fun _ => True) z) := by
  intro h
  have t := (h true).2 ⟨True.intro,rfl,True.intro⟩
  exact Bool.noConfusion t.2.1

#print axioms idempotent
#print axioms monotone
#print axioms transport
#print axioms reflection_criterion
#print axioms reflection_not_automatic
end OCOOperatorStructure
