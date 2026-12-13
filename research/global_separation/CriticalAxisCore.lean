import Lean

namespace DOAMCriticalAxis

-- The Gaussian projection x+i*y -> x+I*y respects multiplication
-- modulo M when I^2 = -1 modulo M.
theorem projected_product (a b x y I M : Int)
    (hI : M ∣ I*I+1) (hV : M ∣ a+b*I) :
    M ∣ (a*x-b*y)+I*(b*x+a*y) := by
  obtain ⟨s,hs⟩ := hI
  obtain ⟨t,ht⟩ := hV
  exact ⟨t*(x+I*y)-b*y*s,by grind⟩

-- A point on the critical line has real part -k before normalization.
-- Multiplying its vanishing projected coordinate by I gives w=-k*I mod M.
theorem axis_residue (k w I M : Int)
    (hI : M ∣ I*I+1) (hP : M ∣ -k+I*w) :
    M ∣ w+k*I := by
  obtain ⟨s,hs⟩ := hI
  obtain ⟨t,ht⟩ := hP
  exact ⟨s*w-I*t,by grind⟩

theorem axis_from_product (a b x y k w I M : Int)
    (hI : M ∣ I*I+1) (hV : M ∣ a+b*I)
    (hx : a*x-b*y = -k) (hy : b*x+a*y=w) :
    M ∣ w+k*I := by
  have H := projected_product a b x y I M hI hV
  rw [hx,hy] at H
  exact axis_residue k w I M hI H

-- The interval of permitted imaginary coordinates is shorter than M.
-- Two congruent admissible points must coincide.
theorem axis_unique (w₁ w₂ C M : Int)
    (hM : 2*C<M) (hC : 0≤C)
    (h₁ : -C≤w₁) (h₂ : w₁≤C)
    (h₃ : -C≤w₂) (h₄ : w₂≤C)
    (h : M ∣ w₁-w₂) : w₁=w₂ := by
  obtain ⟨t,ht⟩ := h
  have hm : 0≤M := by omega
  by_cases hp : 0<t
  · have H := Int.mul_nonneg hm (show 0≤t-1 by omega)
    have E : M*(t-1)=M*t-M := by grind
    rw [E] at H
    omega
  · by_cases hn : t<0
    · have H := Int.mul_nonneg hm (show 0≤-t-1 by omega)
      have E : M*(-t-1)=-(M*t)-M := by grind
      rw [E] at H
      omega
    · have E : t=0 := by omega
      simp [E] at ht
      omega

-- An exact criterion without complex division: the normalized point
-- -W/n has real part 1/2 iff twice the real coordinate plus n is zero.
theorem axis_equivalence (n x : Int) : n+2*x=0 ↔ -2*x=n := by omega

end DOAMCriticalAxis
#print axioms DOAMCriticalAxis.projected_product
#print axioms DOAMCriticalAxis.axis_residue
#print axioms DOAMCriticalAxis.axis_from_product
#print axioms DOAMCriticalAxis.axis_unique
#print axioms DOAMCriticalAxis.axis_equivalence
