import LiftingCore

namespace DOAMLift

-- A whole block of digits can be lifted by linearizing the jump modulo M,
-- whenever the square of the orbital correction factor is divisible by M.
theorem block_linear (h M s x y : Int) (n : Nat) (hs : h*h = M*s) :
    Cong M (gp ⟨1+h*x,h*y⟩ n) ⟨1+(n:Int)*h*x,(n:Int)*h*y⟩ := by
  cases n with
  | zero =>
    simp only [gp_zero,Int.natCast_zero,Int.zero_mul,Int.add_zero]
    exact cong_refl _ _
  | succ n =>
    obtain ⟨r,t,hr,hi⟩ := pow_linear_delta one ⟨x,y⟩ h n
    simp only [gp_one] at hr hi
    simp only [one,mul] at hr hi
    refine ⟨s*r,s*t,?_,?_⟩
    · simp only [Int.zero_add] at hi
      have H : (gp ⟨1+h*x,h*y⟩ (n+1)).re = 1+((n+1:Nat):Int)*h*x+M*(s*r) := by
        simpa [hs,Int.mul_assoc] using hr
      exact H
    · have H : (gp ⟨1+h*x,h*y⟩ (n+1)).im = ((n+1:Nat):Int)*h*y+M*(s*t) := by
        simpa [hs,Int.mul_assoc] using hi
      exact H

end DOAMLift
#print axioms DOAMLift.block_linear
