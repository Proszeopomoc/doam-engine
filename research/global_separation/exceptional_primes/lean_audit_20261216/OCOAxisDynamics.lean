import Lean
namespace OCOAxisDynamics
theorem normP (x y : Int) :
 (63*x-16*y)^2+(16*x+63*y)^2=4225*(x*x+y*y) := by grind
theorem normQ (z w : Int) :
 (-33*z+56*w)^2+(-56*z-33*w)^2=4225*(z*z+w*w) := by grind
theorem defect_step (x y z w k : Int) :
 (63*x-16*y)+(-33*z+56*w)+(k+1)=
 63*(x+z+k)-96*z-16*y+56*w-62*k+1 := by omega
#print axioms normP
#print axioms normQ
#print axioms defect_step
end OCOAxisDynamics
