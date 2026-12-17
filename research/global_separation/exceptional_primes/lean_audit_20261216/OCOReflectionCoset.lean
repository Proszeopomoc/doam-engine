import Lean
namespace OCOReflectionCoset
theorem gaussian_obstruction (a b c d h j u v : Int)
 (hh : h=1) (hj : j=0) (hu : u=1) (hv : v=0)
 (re : a*h-b*j=c*u-d*v)
 (im : a*j+b*h=c*v+d*u) : a=c ∧ b=d := by
 subst h; subst j; subst u; subst v
 simp_all
theorem lift_defect (p l a b : Int) :
 (1+p*a)*(1+p*b)=1+p*(a+b)+p*p*a*b := by grind
#print axioms gaussian_obstruction
#print axioms lift_defect
end OCOReflectionCoset
