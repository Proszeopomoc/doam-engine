import NeighborAxisCore
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 2048

namespace DOAMGeneralNeighbor
open DOAMJointAxis DOAMNeighborAxis

def lam (I : Int) : Int := (4+7*I)^2
def coef (I : Int) : Int := I*(I-4)

theorem E_eq (I : Int) (k : Nat) : E I k=(4-I)*(lam I)^k := by
  unfold E lam
  rw [Int.pow_mul]
  simp [ph,GlobalSeparation.mul,GlobalSeparation.conj,GlobalSeparation.U,GlobalSeparation.V]
  grind

theorem affine_cong (k : Nat) (I r : Int)
    (h : (5:Int)^(2*k) ∣ r+I*((k:Int)+E I k)) :
    (5:Int)^(2*k) ∣ r+I*(k:Int)-coef I*(lam I)^k := by
  rw [E_eq] at h
  obtain ⟨a,ha⟩ := h
  exact ⟨a,by unfold coef; grind⟩

theorem fifth_lift (a : Int) (e : Nat)
    (ha : (5:Int)^(e+1) ∣ a-1) :
    (5:Int)^(e+1+1) ∣ a^5-1 := by
  obtain ⟨t,ht⟩ := ha
  let L := (5:Int)^e
  have H : a=1+5*L*t := by rw [Int.pow_succ] at ht; dsimp [L]; grind
  refine ⟨t+10*L*t*t+50*L^2*t^3+125*L^3*t^4+125*L^4*t^5,?_⟩
  have hM : (5:Int)^(e+1+1)=L*5*5 := by dsimp [L]; rw [Int.pow_succ,Int.pow_succ]
  rw [H,hM]
  grind

theorem lifted_period (a : Int) (ha : (5:Int) ∣ a-1) (e s : Nat) :
    (5:Int)^(e+1) ∣ a^(5^e*s)-1 := by
  have H : (5:Int)^(e+1) ∣ a^(5^e)-1 := by
    induction e with
    | zero => simpa [Int.pow_one] using ha
    | succ e ih =>
      rw [Nat.pow_succ,Int.pow_mul]
      exact fifth_lift _ e ih
  have K := pow_cong _ _ 1 H s
  rw [← Int.pow_mul,Int.one_pow] at K
  exact K

theorem lambda_unit (I : Int) (hI : (5:Int) ∣ I-2) :
    (5:Int) ∣ lam I*4-1 := by
  obtain ⟨t,ht⟩ := hI
  refine ⟨4*7*t*(4+7*I+18)+259,?_⟩
  unfold lam
  grind

theorem coefficient_unit (I : Int) (hI : (5:Int) ∣ I-2) :
    (5:Int) ∣ coef I-1 := by
  obtain ⟨t,ht⟩ := hI
  refine ⟨5*t*t-1,?_⟩
  unfold coef
  grind

theorem lambda_square (I : Int) (hI : (5:Int) ∣ I-2) :
    (5:Int) ∣ (lam I)^2-1 := by
  obtain ⟨t,ht⟩ := hI
  have A : (5:Int) ∣ lam I-324 := ⟨7*t*(4+7*I+18),by unfold lam; grind⟩
  obtain ⟨a,ha⟩ := pow_cong 5 (lam I) 324 A 2
  exact ⟨a+20995,by grind⟩

-- Transfer the second residue to the coherent lower Hensel branch.
theorem lower5 (k l : Nat) (hkl : k≤l) (I K r : Int)
    (hI : (5:Int)^(2*k) ∣ I*I+1) (hIb : (5:Int) ∣ I-2)
    (hK : (5:Int)^(2*l) ∣ K*K+1) (hKb : (5:Int) ∣ K-2)
    (hr : (5:Int)^(2*l) ∣ r+K*(l:Int)-coef K*(lam K)^l) :
    (5:Int)^(2*k) ∣ r+I*(l:Int)-coef I*(lam I)^l := by
  let M := (5:Int)^(2*k)
  have A := lower_power 5 _ (2*k) (2*l) (by omega) hK
  obtain ⟨a,ha⟩ := branch_unique 5 2 4 I K (by decide) (by decide) (2*k) hI A hIb hKb
  have B : M ∣ lam I-lam K := ⟨7*a*(4+7*I+ (4+7*K)),by unfold lam; grind⟩
  obtain ⟨b,hb⟩ := pow_cong M (lam I) (lam K) B l
  obtain ⟨c,hc⟩ := lower_power 5 _ (2*k) (2*l) (by omega) hr
  refine ⟨c+a*(l:Int)-a*(I+K-4)*(lam K)^l-coef I*b,?_⟩
  unfold coef at *
  grind

theorem determinant_formula (k h : Nat) (I r s M : Int)
    (a : M ∣ r+I*(k:Int)-coef I*(lam I)^k)
    (b : M ∣ s+I*((k+h:Nat):Int)-coef I*(lam I)^(k+h)) :
    M ∣ (k:Int)*s-((k+h:Nat):Int)*r-
        coef I*(lam I)^k*((k:Int)*((lam I)^h-1)-(h:Int)) := by
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := b
  refine ⟨(k:Int)*y-((k+h:Nat):Int)*x,?_⟩
  rw [Int.pow_add] at hy
  push_cast at hy ⊢
  grind

-- This covers arbitrary even shifts with a known 5-adic valuation.
-- The assumptions on h specify h=2*5^e*s and exact valuation e.
theorem arbitrary_even_gap (k h e s : Nat)
    (hh : h=2*5^e*s) (he : e+1≤2*k)
    (hv : ¬ (5:Int)^(e+1) ∣ (h:Int))
    (I0 J0 r0 I1 J1 r1 : Int)
    (a : AxisAt k I0 J0 r0) (b : AxisAt (k+h) I1 J1 r1) :
    (k:Int)*r1-((k+h:Nat):Int)*r0≤-(13:Int)^(2*k) ∨
    (13:Int)^(2*k)≤(k:Int)*r1-((k+h:Nat):Int)*r0 := by
  obtain ⟨aI,aIb,aJ,aJb,ar,as⟩ := a
  obtain ⟨bI,bIb,bJ,bJb,br,bs⟩ := b
  let M := (5:Int)^(e+1)
  have X := affine_cong k I0 r0 ar
  have Y := lower5 k (k+h) (by omega) I0 I1 r1 aI aIb bI bIb
    (affine_cong (k+h) I1 r1 br)
  have F := determinant_formula k h I0 r0 r1 M
    (lower_power 5 _ (e+1) (2*k) he X)
    (lower_power 5 _ (e+1) (2*k) he Y)
  have T := lifted_period ((lam I0)^2) (lambda_square I0 aIb) e s
  rw [← Int.pow_mul,← Nat.mul_assoc,← hh] at T
  have nz : (k:Int)*r1-((k+h:Nat):Int)*r0≠0 := by
    intro hz
    obtain ⟨u,hu⟩ := F
    rw [hz] at hu
    have H : M ∣ (coef I0*(lam I0)^k)*((k:Int)*((lam I0)^h-1)-(h:Int)) :=
      ⟨-u,by grind⟩
    have inv := unit_pow 5 (lam I0) 4 (lambda_unit I0 aIb) k
    have H1 := cancel_unit_pow 5 ((lam I0)^k) ((4:Int)^k) (by decide) inv (e+1)
      (coef I0*((k:Int)*((lam I0)^h-1)-(h:Int)))
      (by have eq : (coef I0*((k:Int)*((lam I0)^h-1)-(h:Int)))*(lam I0)^k =
                    (coef I0*(lam I0)^k)*((k:Int)*((lam I0)^h-1)-(h:Int)) := by grind
          rw [eq]; exact H)
    have H2 := cancel_unit_pow 5 (coef I0) 1 (by decide)
      (by simpa using coefficient_unit I0 aIb) (e+1)
      ((k:Int)*((lam I0)^h-1)-(h:Int))
      (by rw [Int.mul_comm]; exact H1)
    obtain ⟨v,hv1⟩ := T
    obtain ⟨w,hw⟩ := H2
    exact hv ⟨(k:Int)*v-w,by grind⟩
  obtain ⟨x,hx⟩ := as
  obtain ⟨y,hy⟩ := lower13 k (k+h) (by omega) J0 J1 aJ aJb bJ bJb r1 bs
  have D : (13:Int)^(2*k) ∣ (k:Int)*r1-((k+h:Nat):Int)*r0 := by
    exact ⟨(k:Int)*y-((k+h:Nat):Int)*x,by grind⟩
  exact nonzero_multiple _ _ (Int.pow_pos (by decide)) nz D

end DOAMGeneralNeighbor
#print axioms DOAMGeneralNeighbor.fifth_lift
#print axioms DOAMGeneralNeighbor.arbitrary_even_gap

namespace DOAMGeneralNeighbor
open DOAMJointAxis DOAMNeighborAxis

theorem no_two_general (k h e s : Nat)
    (hh : h=2*5^e*s) (he : e+1≤2*k)
    (hv : ¬ (5:Int)^(e+1) ∣ (h:Int))
    (G : (k+h)*(39*65^k)+k*(39*65^(k+h))<13^(2*k))
    (I0 J0 r0 I1 J1 r1 : Int)
    (a : AxisAt k I0 J0 r0) (b : AxisAt (k+h) I1 J1 r1) :
    ¬ (r0.natAbs≤39*65^k ∧ r1.natAbs≤39*65^(k+h)) := by
  intro ⟨ha,hb⟩
  have D := arbitrary_even_gap k h e s hh he hv I0 J0 r0 I1 J1 r1 a b
  have H : (((k+h)*(39*65^k)+k*(39*65^(k+h)):Nat):Int)<((13^(2*k):Nat):Int) := by omega
  push_cast at H
  have A0 : (r0.natAbs:Int)≤((39*65^k:Nat):Int) := by omega
  have A1 : (r1.natAbs:Int)≤((39*65^(k+h):Nat):Int) := by omega
  push_cast at A0 A1
  have p0 : 0≤((k+h:Nat):Int) := by omega
  have p1 : 0≤(k:Int) := by omega
  have U0 := Int.mul_le_mul_of_nonneg_left (show r0≤39*65^k by omega) p0
  have L0 := Int.mul_le_mul_of_nonneg_left (show -(39*65^k)≤r0 by omega) p0
  have U1 := Int.mul_le_mul_of_nonneg_left (show r1≤39*65^(k+h) by omega) p1
  have L1 := Int.mul_le_mul_of_nonneg_left (show -(39*65^(k+h))≤r1 by omega) p1
  have e0 : ((k+h:Nat):Int)*(-(39*65^k))=-(((k+h:Nat):Int)*(39*65^k)) := by grind
  have e1 : (k:Int)*(-(39*65^(k+h)))=-((k:Int)*(39*65^(k+h))) := by grind
  rw [e0] at L0
  rw [e1] at L1
  push_cast at U0 L0 D
  omega

-- Explicit integer inequality; the large variable appears only as an exponent.
theorem absorb_linear (t : Nat) (ht : 32≤t) : 12870*t<2^t := by
  obtain ⟨j,hj⟩ : ∃ j : Nat, t=32+j := ⟨t-32,by omega⟩
  subst t
  clear ht
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Nat.add_succ,Nat.pow_succ]
    have H : 12870*(32+j+1)≤12870*(32+j)*2 := by omega
    exact Nat.lt_of_le_of_lt H (Nat.mul_lt_mul_of_pos_right ih (by decide))

-- h=25*t and k≥110*t imply k/h≥4.4. No need to compute 65^k.
theorem huge_growth (t k : Nat) (ht : 32≤t) (hk : 110*t≤k) :
    (k+25*t)*(39*65^k)+k*(39*65^(k+25*t))<13^(2*k) := by
  let h := 25*t
  let k0 := 110*t
  have hh : h≤k0 := by dsimp [h,k0]; omega
  have hk0 : 1≤k0 := by dsimp [k0]; omega
  have L : (2*65^135)^t < (169^110)^t :=
    Nat.pow_lt_pow_left (by decide) (by omega)
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul] at L
  have L' : 2^t*65^(k0+h)<169^k0 := by
    have A : 135*t=k0+h := by dsimp [k0,h]; omega
    rw [A] at L
    exact L
  have S : 117*k0<2^t := by
    dsimp [k0]
    have H := absorb_linear t ht
    omega
  have S' := Nat.mul_lt_mul_of_pos_right S (show 0<65^(k0+h) by exact Nat.pow_pos (by decide))
  have C : 39*(2+65^h)*k0*65^k0≤117*k0*65^(k0+h) := by
    have U : 1≤65^h := Nat.one_le_pow _ _ (by decide)
    have V : 39*(2+65^h)≤117*65^h := by omega
    have X := Nat.mul_le_mul_right (k0*65^k0) V
    rw [Nat.pow_add]
    grind
  have B : 39*(2+65^h)*k0*65^k0<169^k0 :=
    Nat.lt_of_le_of_lt C (Nat.lt_trans S' L')
  have Z := linear_growth (39*(2+65^h)) k0 k hk0 hk B
  have H1 : h≤k := Nat.le_trans hh hk
  have H2 := Nat.mul_le_mul_right (39*65^k) (show k+h≤2*k by omega)
  have R : (2*k)*(39*65^k)+k*(39*65^(k+h))=39*(2+65^h)*k*65^k := by
    rw [Nat.pow_add]
    grind
  change (k+h)*(39*65^k)+k*(39*65^(k+h))<13^(2*k)
  rw [Nat.pow_mul]
  change _<169^k
  rw [← R] at Z
  omega

theorem huge_no_two (t k e s : Nat)
    (ht : 32≤t) (hk : 110*t≤k)
    (hh : 25*t=2*5^e*s) (he : e+1≤2*k)
    (hv : ¬ (5:Int)^(e+1) ∣ ((25*t:Nat):Int))
    (I0 J0 r0 I1 J1 r1 : Int)
    (a : AxisAt k I0 J0 r0) (b : AxisAt (k+25*t) I1 J1 r1) :
    ¬ (r0.natAbs≤39*65^k ∧ r1.natAbs≤39*65^(k+25*t)) :=
  no_two_general k (25*t) e s hh he hv (huge_growth t k ht hk)
    I0 J0 r0 I1 J1 r1 a b

end DOAMGeneralNeighbor
#print axioms DOAMGeneralNeighbor.no_two_general
#print axioms DOAMGeneralNeighbor.huge_growth
#print axioms DOAMGeneralNeighbor.huge_no_two

namespace DOAMGeneralNeighbor
open GlobalSeparation DOAMJointAxis

def subG (a b : G) : G := ⟨a.re-b.re,a.im-b.im⟩
def primary (k : Nat) : G := mul ⟨34,0⟩ (gp ⟨8,1⟩ (2*k))
def secondary (k : Nat) : G := mul ⟨4,-1⟩ (gp ⟨4,7⟩ (2*k))

theorem gp_add (a : G) (m n : Nat) : gp a (m+n)=mul (gp a m) (gp a n) := by
  induction n with
  | zero =>
    apply geq <;> simp [gp,mul]
  | succ n ih =>
    rw [Nat.add_succ]
    simp only [gp,ih]
    exact mul_assoc_g _ _ _

theorem W_decompose (k : Nat) : W k=add (primary k) (secondary k) := by
  unfold W primary secondary
  rw [show (⟨8,1⟩:G)=mul U V by decide,
      show (⟨4,7⟩:G)=mul (conj U) V by decide,
      gp_product_g,gp_product_g,gp_conj_g]
  apply geq <;> simp [den,mul,add,conj] <;> grind

-- Co-rotate the earlier point by the main orbital component.
-- The difference is precisely the secondary component times a chord.
theorem rotating_chord (k h : Nat) :
    subG (W (k+h)) (mul (gp ⟨8,1⟩ (2*h)) (W k)) =
    mul (subG (gp ⟨4,7⟩ (2*h)) (gp ⟨8,1⟩ (2*h))) (secondary k) := by
  rw [W_decompose,W_decompose]
  unfold primary secondary
  rw [show 2*(k+h)=2*k+2*h by omega,gp_add,gp_add]
  apply geq <;> simp [subG,mul,add] <;> grind

theorem rotating_chord_norm (k h : Nat) :
    norm (subG (W (k+h)) (mul (gp ⟨8,1⟩ (2*h)) (W k))) =
    17*65^(2*k)*norm (subG (gp ⟨4,7⟩ (2*h)) (gp ⟨8,1⟩ (2*h))) := by
  rw [rotating_chord,norm_mul]
  have H : norm (secondary k)=17*65^(2*k) := by
    unfold secondary
    rw [norm_mul,norm_gp]
    rfl
  rw [H]
  grind

theorem chord_squared (a b : G) :
    norm (subG a b)=norm a+norm b-2*(a.re*b.re+a.im*b.im) := by
  simp [subG,norm]
  grind

end DOAMGeneralNeighbor
#print axioms DOAMGeneralNeighbor.W_decompose
#print axioms DOAMGeneralNeighbor.rotating_chord
#print axioms DOAMGeneralNeighbor.rotating_chord_norm
#print axioms DOAMGeneralNeighbor.chord_squared
