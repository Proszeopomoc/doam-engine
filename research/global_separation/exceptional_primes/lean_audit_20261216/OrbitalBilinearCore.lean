import Lean
namespace OrbitalBilinearCore
theorem norm_identity (a b c d : Int) :
 (38*a*c-b*c-30*b*d+a*d)^2 +
 ((38*a-b)*d+(30*b-a)*c)^2 =
 (a*a+b*b)* (c*c+d*d)*1173 +
 (c*c+d*d)*(272*(a*a-b*b)-136*a*b) := by
  grind
theorem inverse_rows (a b h l : Int)
 (hh : h=38*a-b) (hl : l=30*b-a) :
 30*h+l=1139*a ∧ h+38*l=1139*b := by omega
theorem contact_norm (a b c d k t : Int)
 (hs : 38*a*c-b*c-30*b*d+a*d = -k)
 (ht : t=(38*a-b)*d+(30*b-a)*c) :
 k*k+t*t=((38*a-b)^2+(30*b-a)^2)*(c*c+d*d) := by
  grind
#print axioms norm_identity
#print axioms inverse_rows
#print axioms contact_norm
end OrbitalBilinearCore
