import Lean

namespace DOAMExpandingAxis

-- An affine, rather than homogeneous, modular projection of the axis.
theorem affine_axis (k w I E M : Int)
    (hI : M ∣ I*I+1) (hP : M ∣ -k+I*w-E) :
    M ∣ w+I*(k+E) := by
  obtain ⟨s,hs⟩ := hI
  obtain ⟨t,ht⟩ := hP
  exact ⟨s*w-I*t,by grind⟩

-- Modular multiplication in the Gaussian embedding.
theorem projection_mul (a b x y I M : Int)
    (hI : M ∣ I*I+1) :
    M ∣ (a+b*I)*(x+y*I)-((a*x-b*y)+I*(a*y+b*x)) := by
  obtain ⟨s,hs⟩ := hI
  exact ⟨b*y*s,by grind⟩

-- Combine the projections using a checked Bezout identity.
theorem joint_divisibility (P Q w a b r x y : Int)
    (hcop : P*x+Q*y=1)
    (h1 : P ∣ w-a) (h2 : Q ∣ w-b)
    (h3 : P ∣ r-a) (h4 : Q ∣ r-b) :
    P*Q ∣ w-r := by
  obtain ⟨s,hs⟩ := h1
  obtain ⟨t,ht⟩ := h2
  obtain ⟨u,hu⟩ := h3
  obtain ⟨v,hv⟩ := h4
  have H : w-r = P*(s-u) := by grind
  have J : w-r = Q*(t-v) := by grind
  refine ⟨x*(t-v)+y*(s-u),?_⟩
  calc
    w-r = (P*x+Q*y)*(w-r) := by rw [hcop]; simp
    _ = P*x*(w-r)+Q*y*(w-r) := by grind
    _ = P*x*(Q*(t-v))+Q*y*(P*(s-u)) := by
      conv => lhs; lhs; rhs; rw [J]
      conv => lhs; rhs; rhs; rw [H]
    _ = P*Q*(x*(t-v)+y*(s-u)) := by grind

-- Uniform growth comparison for the hard case n=2k.
theorem expansion_gap (k : Nat) (hk : 2≤k) :
    78*65^k < 65^(2*k) := by
  obtain ⟨j,hj⟩ : ∃ j : Nat, k=2+j := ⟨k-2,by omega⟩
  have h : 78 < 65^k := by
    rw [hj,Nat.pow_add]
    have H : 1≤65^j := Nat.one_le_pow _ _ (by decide)
    calc
      78 < 65^2 := by decide
      _ ≤ 65^2*65^j := by simpa using Nat.mul_le_mul_left (65^2) H
  rw [show 2*k=k*2 by omega,Nat.pow_mul,Nat.pow_two]
  exact Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos (by decide))

end DOAMExpandingAxis
#print axioms DOAMExpandingAxis.affine_axis
#print axioms DOAMExpandingAxis.projection_mul
#print axioms DOAMExpandingAxis.joint_divisibility
#print axioms DOAMExpandingAxis.expansion_gap
