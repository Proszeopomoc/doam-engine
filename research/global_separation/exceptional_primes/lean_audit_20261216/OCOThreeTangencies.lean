import Lean
namespace OCOThreeTangencies
theorem heron_tangent (a b c : Int) :
  ((a+b)+(a+c)+(b+c)) *
  (-(a+b)+(a+c)+(b+c)) *
  ((a+b)-(a+c)+(b+c)) *
  ((a+b)+(a+c)-(b+c)) =
  16*(a*b*c*(a+b+c)) := by grind
theorem radii_unique (a b c x y z : Int)
 (h1 : a+b=x+y) (h2 : a+c=x+z) (h3 : b+c=y+z) :
 a=x ∧ b=y ∧ c=z := by omega
theorem gram_tangent (a b c : Int) :
 4*(a+b)^2*(a+c)^2-
 ((a+b)^2+(a+c)^2-(b+c)^2)^2 =
 16*(a*b*c*(a+b+c)) := by grind
#print axioms heron_tangent
#print axioms radii_unique
#print axioms gram_tangent
end OCOThreeTangencies
