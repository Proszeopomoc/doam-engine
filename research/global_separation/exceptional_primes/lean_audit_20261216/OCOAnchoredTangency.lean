import Lean
namespace OCOAnchoredTangency
theorem eliminate (a b c x y : Int)
 (h : x*x+y*y=b*b) (j : (x-a)*(x-a)+y*y=c*c) :
 2*a*x=a*a+b*b-c*c := by grind
theorem branches (a b c x y u v : Int) (ha : a ≠ 0)
 (h : x*x+y*y=b*b) (j : (x-a)*(x-a)+y*y=c*c)
 (h' : u*u+v*v=b*b) (j' : (u-a)*(u-a)+v*v=c*c) :
 x=u ∧ (y=v ∨ y= -v) := by
 have e := eliminate a b c x y h j
 have f := eliminate a b c u v h' j'
 have g : a*(x-u)=0 := by grind
 have xu : x=u := by
   rcases Int.mul_eq_zero.mp g with z | z
   · contradiction
   · omega
 subst u
 have q : (y-v)*(y+v)=0 := by grind
 constructor
 · rfl
 · rcases Int.mul_eq_zero.mp q with z | z
   · left; omega
   · right; omega
#print axioms eliminate
#print axioms branches
end OCOAnchoredTangency
