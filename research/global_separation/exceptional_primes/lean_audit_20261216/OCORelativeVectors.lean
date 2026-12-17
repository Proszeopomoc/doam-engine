import Lean
namespace OCORelativeVectors
theorem relative_norm (a b z w : Int) :
 (a*z+b*w)^2+(a*w-b*z)^2=(a*a+b*b)*(z*z+w*w) := by grind
theorem center_norm (a b z w : Int) :
 (a+z)^2+(b+w)^2=a*a+b*b+z*z+w*w+2*(a*z+b*w) := by grind
theorem relative_step (a b z w : Int) :
 (8*a-b)*(-4*z-7*w)+(a+8*b)*(7*z-4*w) =
 -25*(a*z+b*w)-60*(a*w-b*z) ∧
 (8*a-b)*(7*z-4*w)-(a+8*b)*(-4*z-7*w) =
 60*(a*z+b*w)-25*(a*w-b*z) := by constructor <;> grind
#print axioms relative_norm
#print axioms center_norm
#print axioms relative_step
end OCORelativeVectors
