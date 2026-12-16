import Lean
namespace OrbitalNormCongruence
theorem bezout_norm (h l r s : Int) (hb : r*h+s*l=1) :
 1+(r*l-s*h)^2=(r*r+s*s)*(h*h+l*l) := by
  have e : (r*h+s*l)^2+(r*l-s*h)^2=(r*r+s*s)*(h*h+l*l) := by grind
  rw [hb] at e
  exact e
theorem norm_redundancy (q k t L B v : Int)
 (hb : 1+L*L=q*B) (hk : k=L*t+q*v) :
 k*k+t*t=q*(B*t*t+2*L*t*v+q*v*v) := by
  grind
theorem quotient_contact (q k t L B v N : Int)
 (hb : 1+L*L=q*B) (hk : k=L*t+q*v)
 (hn : k*k+t*t=q*N) (hq : q ≠ 0) :
 N=B*t*t+2*L*t*v+q*v*v := by
  have e := norm_redundancy q k t L B v hb hk
  have z : q*(N-(B*t*t+2*L*t*v+q*v*v))=0 := by grind
  have zz := (Int.mul_eq_zero.mp z).resolve_left hq
  omega
#print axioms bezout_norm
#print axioms norm_redundancy
#print axioms quotient_contact
end OrbitalNormCongruence
