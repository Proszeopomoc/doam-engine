import Lean
namespace OCOTangentBridge
theorem doubled_radii (a b c : Int) :
 (a+b-c)+(a+c-b)=2*a ∧
 (a+b-c)+(b+c-a)=2*b ∧
 (a+c-b)+(b+c-a)=2*c := by omega
theorem positive_radii (a b c : Int)
 (h1 : a+b>c) (h2 : a+c>b) (h3 : b+c>a) :
 a+b-c>0 ∧ a+c-b>0 ∧ b+c-a>0 := by omega
theorem gram_reduction (x y z w : Int) :
 4*(x*x+y*y)*((x+z)^2+(y+w)^2)-
 ((x*x+y*y)+((x+z)^2+(y+w)^2)-(z*z+w*w))^2 =
 4*(x*w-y*z)^2 := by grind
#print axioms doubled_radii
#print axioms positive_radii
#print axioms gram_reduction
end OCOTangentBridge
