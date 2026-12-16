import Lean
namespace OCOInverseReadout
def twiceRead (a b c d x y s t : Int) : Int :=
  a*x-b*y+c*s-d*t
theorem reflection_delta (a b c d x y s t : Int) :
    twiceRead a b c d x (-y) s (-t) -
      twiceRead a b c d x y s t = 2*(b*y+d*t) := by
  simp only [twiceRead, Int.mul_neg]
  omega

theorem reflection_fixed_iff (a b c d x y s t : Int) :
    twiceRead a b c d x (-y) s (-t) =
      twiceRead a b c d x y s t ↔ b*y+d*t=0 := by
  have h := reflection_delta a b c d x y s t
  omega

def defect (p : Nat) (D : Int) : Int := D^p-D
theorem defect_reflection (p : Nat) (D delta E : Int)
    (h : E=D+delta) :
    defect p E - defect p D = (D+delta)^p-D^p-delta := by
  rw [h]
  unfold defect
  omega

theorem fixed_readout_preserves_defect (p : Nat) (D E : Int)
    (h : E=D) : defect p E=defect p D := by rw [h]

#print axioms reflection_delta
#print axioms reflection_fixed_iff
#print axioms defect_reflection
#print axioms fixed_readout_preserves_defect
end OCOInverseReadout
