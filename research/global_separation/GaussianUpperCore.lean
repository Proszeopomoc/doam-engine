import HardABCBridge
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
namespace DOAMGaussianUpper
open GlobalSeparation

-- A squared-height numerator and denominator, and the norm of the
-- Gaussian radical ideal. The number-field interpretation is separate.
theorem dyadic_cost (b : Nat) (hb : 10≤b) :
    180+22*(b+2)<2^b := by
  obtain ⟨j,hj⟩ : ∃ j : Nat, b=10+j := ⟨b-10,by omega⟩
  subst b
  clear hb
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 10+(j+1)=(10+j)+1 by omega,Nat.pow_succ]
    omega

theorem poly_cost (k : Nat) (hk : 1024≤k) :
    19773^12*(2*k)^22 < 2^k := by
  have hn : k≠0 := by omega
  let b := k.log2
  have hb : 10≤b := (Nat.le_log2 hn).mpr (by exact hk)
  have hlo : 2^b≤k := (Nat.le_log2 hn).mp (Nat.le_refl b)
  have hhi : k<2^(b+1) := (Nat.log2_lt hn).mp (by omega)
  have H := Nat.lt_of_lt_of_le (dyadic_cost b hb) hlo
  have C : 19773^12≤(2:Nat)^180 := by
    have h := Nat.pow_le_pow_left (by decide : 19773≤(2:Nat)^15) 12
    rw [← Nat.pow_mul] at h
    exact h
  have K : 2*k≤2^(b+2) := by
    rw [show b+2=(b+1)+1 by omega,Nat.pow_succ]
    omega
  have K' : (2*k)^22≤(2:Nat)^((b+2)*22) := by
    have h := Nat.pow_le_pow_left K 22
    rw [← Nat.pow_mul] at h
    exact h
  calc
    _ ≤ 2^180*2^((b+2)*22) := Nat.mul_le_mul C K'
    _ = 2^(180+22*(b+2)) := by rw [← Nat.pow_add]; congr 1; omega
    _ < _ := Nat.pow_lt_pow_right (by decide) H

theorem exp_cost (k : Nat) (hk : 1024≤k) :
    2^(3*k)*(19773^12*(2*k)^22)*(5^(2*k))^12 < (65^(2*k))^5 := by
  have P := Nat.mul_lt_mul_of_pos_left (poly_cost k hk)
    (show 0<2^(3*k) by exact Nat.pow_pos (by decide))
  rw [← Nat.pow_add,show 3*k+k=4*k by omega] at P
  have Q := Nat.mul_lt_mul_of_pos_right P
    (show 0<(5^(2*k))^12 by exact Nat.pow_pos (Nat.pow_pos (by decide)))
  have E : 2^(4*k)*(5^(2*k))^12 = (4*5^12)^(2*k) := by
    have H4 : (2:Nat)^(4*k)=4^(2*k) := by rw [show 4*k=2*(2*k) by omega,Nat.pow_mul]
    rw [H4,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul]
    congr 1; congr 1; omega
  rw [E] at Q
  have F : (4*5^12)^(2*k) < (65^5)^(2*k) :=
    Nat.pow_lt_pow_left (by decide) (by omega)
  have E2 : ((65:Nat)^5)^(2*k)=((65:Nat)^(2*k))^5 := by
    rw [← Nat.pow_mul,← Nat.pow_mul]; congr 1; omega
  rw [E2] at F
  exact Nat.lt_trans Q F

theorem gaussian_margin (k A G R : Nat) (hk : 1024≤k)
    (hA : 65^(2*k)≤A)
    (hG : G≤(2*k)^2)
    (hR : R≤(19773*(2*k)*5^(2*k))^2) :
    2^(3*k)*G^5*R^6 < A^5 := by
  have hg := Nat.pow_le_pow_left hG 5
  have hr := Nat.pow_le_pow_left hR 6
  have H := Nat.mul_le_mul (Nat.mul_le_mul_left (2^(3*k)) hg) hr
  have E : 2^(3*k)*((2*k)^2)^5*((19773*(2*k)*5^(2*k))^2)^6 =
      2^(3*k)*(19773^12*(2*k)^22)*(5^(2*k))^12 := by
    rw [← Nat.pow_mul,← Nat.pow_mul]
    change 2^(3*k)*(2*k)^10*(19773*(2*k)*5^(2*k))^12=_
    rw [Nat.mul_pow (19773*(2*k)) (5^(2*k)) 12, Nat.mul_pow 19773 (2*k) 12,show (22:Nat)=10+12 by decide,Nat.pow_add]
    ac_rfl
  rw [E] at H
  exact Nat.lt_of_le_of_lt H (Nat.lt_of_lt_of_le (exp_cost k hk) (Nat.pow_le_pow_left hA 5))

-- Conditional on the genuine number-field ABC multiplier K and
-- the radical norm estimate, not on a new axiom.
theorem multiplier_obstruction (k A G R K : Nat) (hk : 1024≤k)
    (hA : 65^(2*k)≤A) (hG : G≤(2*k)^2)
    (hR : R≤(19773*(2*k)*5^(2*k))^2)
    (habc : A^5≤K*G^5*R^6) :
    2^(3*k)<K := by
  have H := Nat.lt_of_lt_of_le (gaussian_margin k A G R hk hA hG hR) habc
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_right H)

theorem index_bound (k A G R K B : Nat) (hk : 1024≤k)
    (hA : 65^(2*k)≤A) (hG : G≤(2*k)^2)
    (hR : R≤(19773*(2*k)*5^(2*k))^2)
    (habc : A^5≤K*G^5*R^6) (hK : K≤2^(3*B)) :
    k<B := by
  have H := Nat.lt_of_lt_of_le (multiplier_obstruction k A G R K hk hA hG hR habc) hK
  by_cases hn : k<B
  · exact hn
  · have L := Nat.pow_le_pow_right (by decide : 0<2) (show 3*B≤3*k by omega)
    omega

end DOAMGaussianUpper
#print axioms DOAMGaussianUpper.poly_cost
#print axioms DOAMGaussianUpper.exp_cost
#print axioms DOAMGaussianUpper.gaussian_margin
#print axioms DOAMGaussianUpper.multiplier_obstruction
#print axioms DOAMGaussianUpper.index_bound

namespace DOAMGaussianUpper
open GlobalSeparation

def N (z : G) : Nat := (norm z).natAbs

theorem N_mul (a b : G) : N (mul a b)=N a*N b := by
  unfold N
  rw [norm_mul,Int.natAbs_mul]

theorem N_conj (a : G) : N (conj a)=N a := by
  have H : norm (conj a)=norm a := by simp [norm,conj]; grind
  unfold N
  rw [H]

theorem N_gp (a : G) (n : Nat) : N (gp a n)=N a^n := by
  induction n with
  | zero => simp [gp,N,norm]
  | succ n ih => simp only [gp,N_mul,ih,Nat.pow_succ]

def W (k : Nat) : G := mul (den (gp U (2*k))) (gp V (2*k))
def Z (k : Nat) : G := ⟨2*(k:Int),0⟩

theorem N_Z (k : Nat) : N (Z k)=(2*k)^2 := by
  unfold N Z norm
  simp [Int.natAbs_mul,Nat.pow_two]

theorem zero_sum (k : Nat) (hz : hard (2*k)=0) :
    add (add (W k) (conj (W k))) (Z k)=⟨0,0⟩ := by
  have H := hard_even k
  rw [hz] at H
  change 0=2*(k:Int)+2*(W k).re at H
  apply geq <;> simp [add,conj,Z] <;> omega

theorem N_den_bounds (k : Nat) :
    841*5^(2*k)≤N (den (gp U (2*k))) ∧
    N (den (gp U (2*k)))≤1521*5^(2*k) := by
  let a := gp U (2*k)
  have hnormA : norm a=(5:Int)^(2*k) := by
    dsimp [a]; rw [norm_gp]; rfl
  have hlow := norm_den_lower a
  have hupp := norm_den_upper a
  rw [hnormA] at hlow hupp
  have hN0 : 0≤norm (den a) := by
    have H := sq_nonneg (den a).re
    have J := sq_nonneg (den a).im
    simp [norm]
    omega
  have hN : (N (den a):Int)=norm (den a) := Int.natAbs_of_nonneg hN0
  change 841*5^(2*k)≤N (den a) ∧ N (den a)≤1521*5^(2*k)
  constructor
  · have H : ((841*5^(2*k):Nat):Int)≤(N (den a):Int) := by
      push_cast
      rw [hN]
      exact hlow
    omega
  · have H : (N (den a):Int)≤((1521*5^(2*k):Nat):Int) := by
      push_cast
      rw [hN]
      exact hupp
    omega

theorem N_W_lower (k : Nat) : 65^(2*k)≤N (W k) := by
  unfold W
  rw [N_mul,N_gp,show N V=13 by decide,show (65:Nat)=5*13 by decide,Nat.mul_pow]
  have H := (N_den_bounds k).1
  exact Nat.mul_le_mul_right _ (by omega)

-- Abstract interface only. In Z[i], radN is the norm of the
-- product of distinct Gaussian prime ideals dividing a nonzero
-- principal ideal, extended by zero at the zero element.
structure GaussRadicalLaws (radN : G → Nat) : Prop where
  self_le : ∀ a : G, radN a≤N a
  mul_le : ∀ a b : G, radN (mul a b)≤radN a*radN b
  conj_eq : ∀ a : G, radN (conj a)=radN a
  power_le : ∀ a : G, ∀ n : Nat, 0<n → radN (gp a n)≤N a

theorem radical_at_zero_bound (radN : G → Nat) (laws : GaussRadicalLaws radN)
    (k : Nat) (hk : 0<k) :
    radN (mul (mul (W k) (conj (W k))) (Z k))≤
      (19773*(2*k)*5^(2*k))^2 := by
  have H : radN (W k)≤19773*5^(2*k) := by
    unfold W
    calc
      _ ≤ radN (den (gp U (2*k)))*radN (gp V (2*k)) := laws.mul_le _ _
      _ ≤ N (den (gp U (2*k)))*N V :=
        Nat.mul_le_mul (laws.self_le _) (laws.power_le _ _ (by omega))
      _ ≤ (1521*5^(2*k))*13 := Nat.mul_le_mul (N_den_bounds k).2 (by decide)
      _ = _ := by grind
  calc
    _ ≤ radN (mul (W k) (conj (W k)))*radN (Z k) := laws.mul_le _ _
    _ ≤ (radN (W k)*radN (conj (W k)))*N (Z k) :=
      Nat.mul_le_mul (laws.mul_le _ _) (laws.self_le _)
    _ ≤ (19773*5^(2*k))*(19773*5^(2*k))*(2*k)^2 := by
      rw [laws.conj_eq,N_Z]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul H H)
    _ = _ := by rw [Nat.pow_two,Nat.pow_two]; ac_rfl

-- The unnormalized ABC inequality follows from ordinary Gaussian
-- ABC with an integer multiplier K, by bounding the norm of the
-- common gcd by the norm of z. It is an explicit hypothesis here.
def GaussABC (radN : G → Nat) (K : Nat) : Prop :=
  ∀ x y z : G, add (add x y) z=⟨0,0⟩ →
    0<N x → 0<N y → 0<N z →
    (N x)^5≤K*(N z)^5*(radN (mul (mul x y) z))^6

theorem hard_upper_from_gaussian (radN : G → Nat) (laws : GaussRadicalLaws radN)
    (K B : Nat) (abc : GaussABC radN K) (hK : K≤2^(3*B))
    (n : Nat) (hn : max 2048 (2*B)≤n) : hard n≠0 := by
  intro hz
  have he := zero_even n hz
  let k := n/2
  have hn2 : n=2*k := by dsimp [k]; omega
  have hk : 1024≤k := by omega
  have hz2 : hard (2*k)=0 := by rw [← hn2]; exact hz
  have hx : 0<N (W k) :=
    Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0<65)) (N_W_lower k)
  have hy : 0<N (conj (W k)) := by rw [N_conj]; exact hx
  have hZ : 0<N (Z k) := by rw [N_Z]; exact Nat.pow_pos (by omega)
  have habc := abc (W k) (conj (W k)) (Z k) (zero_sum k hz2) hx hy hZ
  have hb := index_bound k (N (W k)) (N (Z k))
    (radN (mul (mul (W k) (conj (W k))) (Z k))) K B hk
    (N_W_lower k) (by rw [N_Z]; exact Nat.le_refl _) (radical_at_zero_bound radN laws k (by omega)) habc hK
  omega

end DOAMGaussianUpper
#print axioms DOAMGaussianUpper.zero_sum
#print axioms DOAMGaussianUpper.radical_at_zero_bound
#print axioms DOAMGaussianUpper.hard_upper_from_gaussian
