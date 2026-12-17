import Mathlib.Tactic.Ring

namespace ContactPrimaryLattice
set_option autoImplicit false

section Polynomial
variable {R : Type*} [CommRing R]

-- Twice the logarithm truncated at degree two.
theorem log_mul_remainder (x y : R) :
    (2*(x+y+x*y)-(x+y+x*y)^2)-(2*x-x^2)-(2*y-y^2) =
      -x*y*(2*x+2*y+x*y) := by ring

theorem log_mul_mod_cube (p a b : ℤ) :
    p^3 ∣ (2*(p*a+p*b+(p*a)*(p*b))-(p*a+p*b+(p*a)*(p*b))^2)
      -(2*(p*a)-(p*a)^2)-(2*(p*b)-(p*b)^2) := by
  refine ⟨-a*b*(2*a+2*b+p*a*b), ?_⟩
  ring

-- Adjugate extracts twice the logs of the two angular coordinates.
theorem adjugate_logs (a b c d x y : R) :
    d*(a*x+b*y)-b*(c*x+d*y)=(a*d-b*c)*x ∧
    -c*(a*x+b*y)+a*(c*x+d*y)=(a*d-b*c)*y := by
  constructor <;> ring

-- Exact third-order remainder of the division-free inverse correction.
theorem inverse_remainder (h D : R) :
    (1+h)*(8*D^2-4*D*(D*(2*h-h^2))+(D*(2*h-h^2))^2)-8*D^2 =
      D^2*h^3*(4-3*h+h^2) := by ring

theorem inverse_mod_cube (p a D b : ℤ) :
    let h := p*a
    let w := D*(2*h-h^2)+p^3*b
    p^3 ∣ (1+h)*(8*D^2-4*D*w+w^2)-8*D^2 := by
  dsimp
  refine ⟨D^2*a^3*(4-3*(p*a)+(p*a)^2) +
    (1+p*a)*b*(-4*D+2*D*(2*(p*a)-(p*a)^2)+p^3*b), ?_⟩
  ring

-- Binomial expansion through its first-order part, for any commutative ring.
theorem pow_linear_error (x : R) (n : ℕ) :
    ∃ t : R, (1+x)^n=1+(n:R)*x+x^2*t := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨(n:R)+(1+x)*t, ?_⟩
    rw [pow_succ, ht, Nat.cast_succ]
    ring

-- Raising a principal unit at level k+1 to M lifts it one level.
-- M need not be prime.
theorem lift_one (M k : ℕ) (a : R) :
    ∃ b : R, (1+(M:R)^(k+1)*a)^M=1+(M:R)^(k+2)*b := by
  obtain ⟨t, ht⟩ := pow_linear_error ((M:R)^(k+1)*a) M
  refine ⟨a+(M:R)^k*a^2*t, ?_⟩
  rw [ht]
  simp only [pow_succ]
  ring

-- Composite-modulus principal-unit exponent bound.
theorem principal_pow_lift (M k : ℕ) (a : R) :
    ∃ b : R, (1+(M:R)*a)^(M^k)=1+(M:R)^(k+1)*b := by
  induction k with
  | zero =>
    exact ⟨a, by simp⟩
  | succ k ih =>
    obtain ⟨b,hb⟩ := ih
    rw [pow_succ, pow_mul, hb]
    exact lift_one M k b
end Polynomial

section Projection
variable {U : Type*} [Monoid U]

theorem projection_order (x : U) (d k e a : ℕ)
    (he : e=k*a) (hx : x^(d*k)=1) :
    (x^e)^d=1 := by
  rw [he, ← pow_mul]
  rw [show k*a*d=d*k*a by ring, pow_mul, hx, one_pow]

theorem preserve_reduction (x : U) (d e b : ℕ)
    (he : e=1+d*b) (hx : x^d=1) : x^e=x := by
  rw [he, pow_add, pow_one, pow_mul, hx, one_pow, mul_one]

-- If a ratio is killed by both orders and the CRT exponent exists,
-- it is the identity. No primality premise.
theorem unique_projection (x : U) (d k e a b : ℕ)
    (he1 : e=k*a) (he2 : e=1+d*b) (hd : x^d=1) (hk : x^k=1) :
    x=1 := by
  calc
    x=x^e := (preserve_reduction x d e b he2 hd).symm
    _=1 := by rw [he1, pow_mul, hk, one_pow]
end Projection

#print axioms log_mul_remainder
#print axioms log_mul_mod_cube
#print axioms adjugate_logs
#print axioms inverse_remainder
#print axioms inverse_mod_cube
#print axioms pow_linear_error
#print axioms lift_one
#print axioms principal_pow_lift
#print axioms projection_order
#print axioms preserve_reduction
#print axioms unique_projection
end ContactPrimaryLattice
