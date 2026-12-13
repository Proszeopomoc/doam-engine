import HardABCBridge
set_option maxHeartbeats 10000000
namespace DOAMRationalCircle
open GlobalSeparation

def Z (n : Nat) : G := gp ⟨2,1⟩ n
def subG (a b : G) : G := ⟨a.re-b.re,a.im-b.im⟩
def scale (s : Int) (a : G) : G := ⟨s*a.re,s*a.im⟩
def cross (z c : G) : Int := z.re*c.im-z.im*c.re

theorem circle_norm (n : Nat) : norm (Z n)=(5:Int)^n := by
  unfold Z
  rw [norm_gp]
  rfl

theorem relative_numerator (n : Nat) :
    gp ⟨3,4⟩ n=mul (Z n) (Z n) := by
  unfold Z
  rw [← gp_product_g]
  rfl

-- Modulo 5, the two real integer coordinates are never zero.
theorem phase_digits (n : Nat) :
    (Z (n+1)).re % 5 = (2*(Z (n+1)).im) % 5 ∧
    (Z (n+1)).im % 5 ≠ 0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨h,j⟩ := ih
    have step : Z (n+1+1)=mul (Z (n+1)) ⟨2,1⟩ := rfl
    rw [step]
    simp only [mul,Int.mul_one]
    omega

-- Exact distance identity on the unit circle, with denominators cleared.
theorem rational_chord (z c : G) :
    norm (subG (scale (norm c) (mul z z)) (scale (norm z) (mul c c))) =
      4*norm z*norm c*(cross z c)*(cross z c) := by
  simp [norm,subG,scale,mul,cross]
  grind

theorem cross_nonzero (n : Nat) (c : G)
    (hc : (c.re-2*c.im)%5≠0) : cross (Z (n+1)) c≠0 := by
  obtain ⟨a,b⟩ := phase_digits n
  intro hz
  have H : (Z (n+1)).re = 2*(Z (n+1)).im+5*((Z (n+1)).re/5-(2*(Z (n+1)).im)/5) := by omega
  have K : (Z (n+1)).im*(2*c.im-c.re) =
      5*(-((Z (n+1)).re/5-(2*(Z (n+1)).im)/5)*c.im) := by
    unfold cross at hz
    grind
  have U : (Z (n+1)).im % 5=1 ∨ (Z (n+1)).im % 5=2 ∨
      (Z (n+1)).im % 5=3 ∨ (Z (n+1)).im % 5=4 := by omega
  have V : (2*c.im-c.re)%5=1 ∨ (2*c.im-c.re)%5=2 ∨
      (2*c.im-c.re)%5=3 ∨ (2*c.im-c.re)%5=4 := by omega
  have E : ((Z (n+1)).im*(2*c.im-c.re))%5=0 := by rw [K]; omega
  rw [Int.mul_emod] at E
  rcases U with U|U|U|U <;> rcases V with V|V|V|V <;> rw [U,V] at E <;> contradiction

theorem square_ge_one (x : Int) (h : x≠0) : 1≤x*x := by
  by_cases H : 0<x
  · have K := Int.mul_le_mul_of_nonneg_right (show 1≤x by omega) (show 0≤x by omega)
    simp at K
    omega
  · have L : 1≤ -x := by omega
    have K := Int.mul_le_mul_of_nonneg_right L (show 0≤ -x by omega)
    have E : (-x)*(-x)=x*x := by grind
    rw [Int.one_mul,E] at K
    omega

theorem fixed_target_gap (n : Nat) (c : G)
    (hc : (c.re-2*c.im)%5≠0) :
    4*(5:Int)^(n+1)*norm c ≤
      norm (subG (scale (norm c) (gp ⟨3,4⟩ (n+1)))
        (scale ((5:Int)^(n+1)) (mul c c))) := by
  rw [relative_numerator,← circle_norm,rational_chord]
  have H := square_ge_one _ (cross_nonzero n c hc)
  have N : 0≤norm (Z (n+1)) := by
    rw [circle_norm]
    exact Int.pow_nonneg (by decide)
  have C : 0≤norm c := by
    have x := sq_nonneg c.re
    have y := sq_nonneg c.im
    simp [norm]
    omega
  have P : 0≤4*norm (Z (n+1))*norm c := by
    exact Int.mul_nonneg (Int.mul_nonneg (by decide) N) C
  have L := Int.mul_le_mul_of_nonneg_left H P
  simp only [Int.mul_one] at L
  grind

end DOAMRationalCircle
#print axioms DOAMRationalCircle.relative_numerator
#print axioms DOAMRationalCircle.phase_digits
#print axioms DOAMRationalCircle.rational_chord
#print axioms DOAMRationalCircle.cross_nonzero
#print axioms DOAMRationalCircle.fixed_target_gap
