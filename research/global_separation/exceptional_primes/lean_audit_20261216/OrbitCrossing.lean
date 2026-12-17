import ZeroPhase
namespace OrbitCrossing
open GlobalSeparation
theorem first_negative : (∀ i : Fin 13, 0 < hard i.val) ∧
  hard 12 = 1012904529848 ∧ hard 13 = -5164787022209 := by decide +kernel
#print axioms first_negative
end OrbitCrossing