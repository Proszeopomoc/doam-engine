import Lean
namespace OCOThreeVectorLogic
theorem exclusive (A B C : Prop) (h : ¬ (B ∧ C)) :
 ¬ (A ∧ B ∧ C) ∧ (A → (B ∧ ¬ C) ∨ (¬ B ∧ C) ∨ (¬ B ∧ ¬ C)) := by
 classical
 constructor
 · intro t
   exact h t.2
 · intro _
   by_cases b : B
   · exact Or.inl ⟨b, fun c => h ⟨b,c⟩⟩
   · by_cases c : C
     · exact Or.inr (Or.inl ⟨b,c⟩)
     · exact Or.inr (Or.inr ⟨b,c⟩)
theorem defect_norm (s d a b p : Int) :
 (s+p*a)^2+(d+p*b)^2-(s*s+d*d)=
 p*(2*s*a+2*d*b)+p*p*(a*a+b*b) := by grind
#print axioms exclusive
#print axioms defect_norm
end OCOThreeVectorLogic
