import GaussianUpperCore
set_option maxHeartbeats 10000000
namespace DOAMExceptional
open GlobalSeparation DOAMGaussianUpper

-- The zero triple determines the projective point W/(2k).
-- Its squared absolute value increases strictly with k, even when
-- the two original orbit phases move in different directions.
theorem W_norm_bounds (k : Nat) :
    841*65^(2*k)≤N (W k) ∧ N (W k)≤1521*65^(2*k) := by
  unfold W
  rw [N_mul,N_gp,show N V=13 by decide,show (65:Nat)=5*13 by decide,Nat.mul_pow]
  obtain ⟨hl,hu⟩ := N_den_bounds k
  constructor
  · have H := Nat.mul_le_mul_right (13^(2*k)) hl
    grind
  · have H := Nat.mul_le_mul_right (13^(2*k)) hu
    grind

theorem ratio_growth (k : Nat) (hk : 0<k) :
    N (W k)*N (Z (k+1)) < N (W (k+1))*N (Z k) := by
  rw [N_Z,N_Z]
  have H := Nat.pow_le_pow_left (show 2*(k+1)≤2*(2*k) by omega) 2
  have E : (2*(2*k))^2=4*(2*k)^2 := by
    rw [Nat.mul_pow]
  rw [E] at H
  have U := Nat.mul_le_mul (W_norm_bounds k).2 H
  have L := Nat.mul_le_mul_right ((2*k)^2) (W_norm_bounds (k+1)).1
  have p : 0<65^(2*k)*(2*k)^2 := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega))
  have F := Nat.mul_lt_mul_of_pos_right (show 1521*4<841*65^2 by decide) p
  have E1 : 1521*65^(2*k)*(4*(2*k)^2)=(1521*4)*(65^(2*k)*(2*k)^2) := by ac_rfl
  have E2 : 841*65^(2*(k+1))*(2*k)^2=(841*65^2)*(65^(2*k)*(2*k)^2) := by
    rw [show 2*(k+1)=2*k+2 by omega,Nat.pow_add]
    ac_rfl
  rw [E1] at U
  rw [E2] at L
  exact Nat.lt_of_le_of_lt U (Nat.lt_of_lt_of_le F L)

theorem ratio_escape (k : Nat) (hk : 0<k) :
    2^(2*k)*N (Z k) < N (W k) := by
  rw [N_Z]
  have H := nat_lt_pow2 k
  have K : (2*k)^2 ≤ (2^(k+1))^2 := by
    apply Nat.pow_le_pow_left
    rw [Nat.pow_succ]
    omega
  have E : (2^(k+1))^2=4*2^(2*k) := by
    rw [← Nat.pow_mul,show (k+1)*2=2+2*k by omega,Nat.pow_add]
  rw [E] at K
  have P := Nat.mul_le_mul_left (2^(2*k)) K
  have E' : 2^(2*k)*(4*2^(2*k))=4*4^(2*k) := by
    rw [show (4:Nat)=2*2 by decide,Nat.mul_pow]
    ac_rfl
  rw [E'] at P
  have F : 4*4^(2*k) < 841*65^(2*k) := by
    have H := Nat.pow_le_pow_left (show 4≤65 by decide) (2*k)
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 H)
      (Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by decide)))
  exact Nat.lt_of_le_of_lt P (Nat.lt_of_lt_of_le F (W_norm_bounds k).1)

-- A Gaussian rational exceptional point represented by a/b.
-- If W/(2k)=a/b, the norm of the numerator already bounds the index.
theorem exception_numerator (k : Nat) (hk : 0<k) (a b : G)
    (hb : 0<N b) (he : mul (W k) b=mul a (Z k)) :
    2^(2*k)<N a := by
  have H := congrArg N he
  rw [N_mul,N_mul] at H
  have L := Nat.mul_le_mul_left (N (W k)) (show 1≤N b by omega)
  rw [Nat.mul_one,H] at L
  have P := Nat.lt_of_lt_of_le (ratio_escape k hk) L
  exact Nat.lt_of_mul_lt_mul_right P

theorem exception_upper (k B : Nat) (hk : 0<k) (a b : G)
    (hb : 0<N b) (he : mul (W k) b=mul a (Z k))
    (hA : N a≤2^B) : 2*k<B := by
  have H := Nat.lt_of_lt_of_le (exception_numerator k hk a b hb he) hA
  by_cases h : 2*k<B
  · exact h
  · have L := Nat.pow_le_pow_right (by decide : 0<2) (show B≤2*k by omega)
    omega

-- For a homogeneous finite exceptional set, a certificate may
-- simply give a bound on the norm of the numerator of each
-- rational point. No enumeration of sequence indices is required.
theorem close_with_exceptions (radN : G → Nat) (laws : GaussRadicalLaws radN)
    (K B E : Nat) (hK : K≤2^(3*B))
    (abc_or_exception : ∀ k : Nat, hard (2*k)=0 →
      (N (W k))^5≤K*(N (Z k))^5*(radN (mul (mul (W k) (conj (W k))) (Z k)))^6 ∨
      ∃ a b : G, 0<N b ∧ mul (W k) b=mul a (Z k) ∧ N a≤2^E)
    (n : Nat) (hn : max 2048 (max (2*B) E)≤n) : hard n≠0 := by
  intro hz
  have he := zero_even n hz
  let k := n/2
  have hn2 : n=2*k := by dsimp [k]; omega
  have hk : 1024≤k := by omega
  have hz2 : hard (2*k)=0 := by rw [← hn2]; exact hz
  rcases abc_or_exception k hz2 with h|⟨a,b,hb,he,hA⟩
  · have H := index_bound k (N (W k)) (N (Z k))
      (radN (mul (mul (W k) (conj (W k))) (Z k))) K B hk
      (N_W_lower k) (by rw [N_Z]; exact Nat.le_refl _)
      (radical_at_zero_bound radN laws k (by omega)) h hK
    omega
  · have H := exception_upper k E (by omega) a b hb he hA
    omega

end DOAMExceptional
#print axioms DOAMExceptional.ratio_growth
#print axioms DOAMExceptional.ratio_escape
#print axioms DOAMExceptional.exception_numerator
#print axioms DOAMExceptional.exception_upper
#print axioms DOAMExceptional.close_with_exceptions

namespace DOAMExceptional
open GlobalSeparation DOAMGaussianUpper

-- A squared-modulus bound is sufficient; the exceptional roots
-- themselves need not be enumerated.
theorem exception_radius (k E : Nat) (hk : 0<k)
    (h : N (W k)≤2^E*N (Z k)) : 2*k<E := by
  have H := Nat.lt_of_lt_of_le (ratio_escape k hk) h
  have L := Nat.lt_of_mul_lt_mul_right H
  by_cases hlt : 2*k<E
  · exact hlt
  · have R := Nat.pow_le_pow_right (by decide : 0<2) (show E≤2*k by omega)
    omega

-- The marked points 0, -1, infinity cannot occur in a zero triple.
theorem avoids_marks (k : Nat) (hk : 0<k) (hz : hard (2*k)=0) :
    W k≠⟨0,0⟩ ∧ Z k≠⟨0,0⟩ ∧ add (W k) (Z k)≠⟨0,0⟩ := by
  have hx : (W k).re=-(k:Int) := by
    have H := hard_even k
    rw [hz] at H
    change 0=2*(k:Int)+2*(W k).re at H
    omega
  constructor
  · intro H
    have h := congrArg G.re H
    change (W k).re=0 at h
    omega
  · constructor
    · intro H
      have h := congrArg G.re H
      change 2*(k:Int)=0 at h
      omega
    · intro H
      have h := congrArg G.re H
      change (W k).re+2*(k:Int)=0 at h
      omega

theorem close_with_radius (radN : G → Nat) (laws : GaussRadicalLaws radN)
    (K B E : Nat) (hK : K≤2^(3*B))
    (abc_or_exception : ∀ k : Nat, hard (2*k)=0 →
      (N (W k))^5≤K*(N (Z k))^5*(radN (mul (mul (W k) (conj (W k))) (Z k)))^6 ∨
      N (W k)≤2^E*N (Z k))
    (n : Nat) (hn : max 2048 (max (2*B) E)≤n) : hard n≠0 := by
  intro hz
  have he := zero_even n hz
  let k := n/2
  have hn2 : n=2*k := by dsimp [k]; omega
  have hk : 1024≤k := by omega
  have hz2 : hard (2*k)=0 := by rw [← hn2]; exact hz
  rcases abc_or_exception k hz2 with h|h
  · have H := index_bound k (N (W k)) (N (Z k))
      (radN (mul (mul (W k) (conj (W k))) (Z k))) K B hk
      (N_W_lower k) (by rw [N_Z]; exact Nat.le_refl _)
      (radical_at_zero_bound radN laws k (by omega)) h hK
    omega
  · have H := exception_radius k E (by omega) h
    omega

end DOAMExceptional
#print axioms DOAMExceptional.exception_radius
#print axioms DOAMExceptional.avoids_marks
#print axioms DOAMExceptional.close_with_radius
