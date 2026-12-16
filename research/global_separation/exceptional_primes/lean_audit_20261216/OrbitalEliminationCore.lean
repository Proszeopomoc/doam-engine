import Lean
namespace OrbitalEliminationCore
theorem inverse_contact (h l c d k t : Int)
 (hs : h*c-l*d = -k) (ht : h*d+l*c=t) :
 (h*h+l*l)*c = -h*k+l*t ∧
 (h*h+l*l)*d = l*k+h*t := by
  constructor <;> grind
theorem reverse_contact (h l c d k t : Int)
 (hn : h*h+l*l ≠ 0)
 (hc : (h*h+l*l)*c = -h*k+l*t)
 (hd : (h*h+l*l)*d = l*k+h*t) :
 h*c-l*d = -k ∧ h*d+l*c=t := by
  have e1 : (h*h+l*l)*(h*c-l*d+k)=0 := by grind
  have e2 : (h*h+l*l)*(h*d+l*c-t)=0 := by grind
  have z1 := (Int.mul_eq_zero.mp e1).resolve_left hn
  have z2 := (Int.mul_eq_zero.mp e2).resolve_left hn
  constructor <;> omega
theorem primitive_contact (q h l c d k t r s : Int)
 (hq : q=h*h+l*l)
 (hb : r*h+s*l=1)
 (hc : q*c = -h*k+l*t)
 (hd : q*d = l*k+h*t) :
 q*(r*c-s*d) = -k+(r*l-s*h)*t := by
  grind
#print axioms inverse_contact
#print axioms reverse_contact
#print axioms primitive_contact
end OrbitalEliminationCore
