import Lean
namespace OrbitalUnimodular
theorem form_split (r s h l t v : Int) :
 (r*r+s*s)*t*t+2*(r*l-s*h)*t*v+(h*h+l*l)*v*v =
 (r*t+l*v)^2+(s*t-h*v)^2 := by grind
theorem integral_inverse (r s h l t v : Int) (hb : r*h+s*l=1) :
 h*(r*t+l*v)+l*(s*t-h*v)=t ∧
 s*(r*t+l*v)-r*(s*t-h*v)=v := by
 constructor <;> grind
theorem original_coordinates (r s h l c d k t v : Int)
 (hb : r*h+s*l=1)
 (hs : h*c-l*d = -k)
 (ht : h*d+l*c=t)
 (hk : k=(r*l-s*h)*t+(h*h+l*l)*v)
 (hn : h*h+l*l ≠ 0) :
 c= s*t-h*v ∧ d=r*t+l*v := by
 have e : (h*h+l*l)*(v+r*c-s*d)=0 := by grind
 have z := (Int.mul_eq_zero.mp e).resolve_left hn
 constructor <;> grind
#print axioms form_split
#print axioms integral_inverse
#print axioms original_coordinates
end OrbitalUnimodular
