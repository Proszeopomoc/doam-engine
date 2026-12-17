import Lean
namespace OCOAxisTangency
theorem axis_contact (x z k : Int) (hk : k>0) :
 (x+z= -k) ↔ ((x+z)^2=k^2 ∧ x+z<0) := by
 constructor
 · intro h
   constructor
   · rw [h]; grind
   · omega
 · intro ⟨h, hs⟩
   have e : (x+z-k)*(x+z+k)=0 := by grind
   rcases Int.mul_eq_zero.mp e with e | e <;> omega
theorem contact_point (s t k v : Int) (h : s= -k) :
 s*s+(v-t)^2=k*k ↔ v=t := by
 subst s
 constructor
 · intro h
   have e : (v-t)*(v-t)=0 := by grind
   rcases Int.mul_eq_zero.mp e with e | e <;> omega
 · intro h
   subst v
   grind
#print axioms axis_contact
#print axioms contact_point
end OCOAxisTangency
