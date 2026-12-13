import JointAxisCore
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 2048

namespace DOAMNeighborAxis
open DOAMJointAxis

theorem pow_cong (M x y : Int) (h : M ∣ x-y) (n : Nat) :
    M ∣ x^n-y^n := by
  obtain ⟨a,ha⟩ := h
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨b*x+a*y^n,?_⟩
    rw [Int.pow_succ,Int.pow_succ]
    grind

theorem lower_power (p x : Int) (m n : Nat) (hm : m≤n)
    (h : p^n ∣ x) : p^m ∣ x := by
  obtain ⟨j,hj⟩ : ∃ j : Nat, n=m+j := ⟨n-m,by omega⟩
  obtain ⟨a,ha⟩ := h
  refine ⟨p^j*a,?_⟩
  rw [hj,Int.pow_add] at ha
  grind

-- Fix the low 5-adic digits. The 5-adic Hensel branch has root 57 mod 125.
theorem low125 (k : Nat) (hk : 2≤k) (I r : Int)
    (hI : (5:Int)^(2*k) ∣ I*I+1) (hIb : (5:Int) ∣ I-2)
    (hr : (5:Int)^(2*k) ∣ r+I*((k:Int)+E I k)) :
    (125:Int) ∣ r+57*((k:Int)-53*34^k) := by
  have H := lower_power 5 _ 3 (2*k) (by omega) hI
  have J := branch_unique 5 2 4 I 57 (by decide) (by decide) 3 H (by decide) hIb (by decide)
  change (125:Int) ∣ I-57 at J
  obtain ⟨a,ha⟩ := J
  have B : (125:Int) ∣ (4+7*I)^2-34 := by
    refine ⟨7*a*(4+7*I+403)+1299,?_⟩
    grind
  obtain ⟨b,hb⟩ := pow_cong 125 ((4+7*I)^2) 34 B k
  rw [← Int.pow_mul] at hb
  have hh : E I k=(4-I)*(4+7*I)^(2*k) := by
    simp [E,ph,GlobalSeparation.mul,GlobalSeparation.conj,GlobalSeparation.U,GlobalSeparation.V]
    grind
  have L := lower_power 5 _ 3 (2*k) (by omega) hr
  change (125:Int) ∣ _ at L
  obtain ⟨c,hc⟩ := L
  refine ⟨c-a*((k:Int)+E I k)-57*((4-I)*b-a*34^k),?_⟩
  rw [hh] at hc ⊢
  grind

-- The second difference is nonzero modulo 125 for both step sizes.
theorem second_nonzero (k h : Nat) (hs : h=1 ∨ h=24) (r0 r1 r2 : Int)
    (a : (125:Int) ∣ r0+57*((k:Int)-53*34^k))
    (b : (125:Int) ∣ r1+57*((k+h:Nat)-53*34^(k+h)))
    (c : (125:Int) ∣ r2+57*((k+2*h:Nat)-53*34^(k+2*h))) :
    ¬ (125:Int) ∣ r2-2*r1+r0 := by
  intro hz
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := b
  obtain ⟨z,hz1⟩ := c
  obtain ⟨t,ht⟩ := hz
  have H : (125:Int) ∣ (3021*(34^h-1)^2)*(34:Int)^k := by
    refine ⟨t-z+2*y-x,?_⟩
    rw [Int.pow_add] at hy hz1
    rw [show 2*h=h+h by omega,Int.pow_add] at hz1
    push_cast at hy hz1
    grind
  have inv := unit_pow 5 34 4 (by decide) k
  have Q := cancel_unit_pow 5 ((34:Int)^k) ((4:Int)^k) (by decide) inv 3 _ H
  rcases hs with e|e
  · subst h
    exact (by decide : ¬ (125:Int) ∣ 3021*(34^1-1)^2) Q
  · subst h
    exact (by decide : ¬ (125:Int) ∣ 3021*(34^24-1)^2) Q

theorem lower13 (k l : Nat) (hkl : k≤l) (J K : Int)
    (hJ : (13:Int)^(2*k) ∣ J*J+1) (hJb : (13:Int) ∣ J-5)
    (hK : (13:Int)^(2*l) ∣ K*K+1) (hKb : (13:Int) ∣ K-5)
    (r : Int) (hr : (13:Int)^(2*l) ∣ r+K*(l:Int)) :
    (13:Int)^(2*k) ∣ r+J*(l:Int) := by
  have A := lower_power 13 _ (2*k) (2*l) (by omega) hK
  obtain ⟨a,ha⟩ := branch_unique 13 5 4 J K (by decide) (by decide) (2*k) hJ A hJb hKb
  obtain ⟨b,hb⟩ := lower_power 13 _ (2*k) (2*l) (by omega) hr
  exact ⟨b+a*(l:Int),by grind⟩

-- A nonzero multiple of Q cannot have absolute value less than Q.
theorem nonzero_multiple (Q x : Int) (hQ : 0<Q) (hx : x≠0)
    (h : Q ∣ x) : x≤-Q ∨ Q≤x := by
  obtain ⟨a,ha⟩ := h
  by_cases H : 0<a
  · right
    have B := Int.mul_nonneg (show 0≤Q by omega) (show 0≤a-1 by omega)
    have E : Q*(a-1)=Q*a-Q := by grind
    rw [E] at B
    omega
  · left
    have hh : a≠0 := by intro e; rw [e,Int.mul_zero] at ha; exact hx ha
    have B := Int.mul_nonneg (show 0≤Q by omega) (show 0≤-a-1 by omega)
    have E : Q*(-a-1)=-(Q*a)-Q := by grind
    rw [E] at B
    omega

def AxisAt (k : Nat) (I J r : Int) : Prop :=
  (5:Int)^(2*k) ∣ I*I+1 ∧ (5:Int) ∣ I-2 ∧
  (13:Int)^(2*k) ∣ J*J+1 ∧ (13:Int) ∣ J-5 ∧
  (5:Int)^(2*k) ∣ r+I*((k:Int)+E I k) ∧
  (13:Int)^(2*k) ∣ r+J*(k:Int)

theorem second_gap (k h : Nat) (hk : 2≤k) (hs : h=1 ∨ h=24)
    (I0 J0 r0 I1 J1 r1 I2 J2 r2 : Int)
    (a : AxisAt k I0 J0 r0)
    (b : AxisAt (k+h) I1 J1 r1)
    (c : AxisAt (k+2*h) I2 J2 r2) :
    r2-2*r1+r0≤-(13:Int)^(2*k) ∨ (13:Int)^(2*k)≤r2-2*r1+r0 := by
  obtain ⟨aI,aIb,aJ,aJb,ar,as⟩ := a
  obtain ⟨bI,bIb,bJ,bJb,br,bs⟩ := b
  obtain ⟨cI,cIb,cJ,cJb,cr,cs⟩ := c
  have N := second_nonzero k h hs r0 r1 r2
      (low125 k hk I0 r0 aI aIb ar)
      (low125 (k+h) (by omega) I1 r1 bI bIb br)
      (low125 (k+2*h) (by omega) I2 r2 cI cIb cr)
  have nz : r2-2*r1+r0≠0 := by
    intro e
    apply N
    rw [e]
    simp
  obtain ⟨x,hx⟩ := as
  obtain ⟨y,hy⟩ := lower13 k (k+h) (by omega) J0 J1 aJ aJb bJ bJb r1 bs
  obtain ⟨z,hz⟩ := lower13 k (k+2*h) (by omega) J0 J2 aJ aJb cJ cJb r2 cs
  have D : (13:Int)^(2*k) ∣ r2-2*r1+r0 := by
    refine ⟨z-2*y+x,?_⟩
    push_cast at hy hz
    grind
  exact nonzero_multiple _ _ (Int.pow_pos (by decide)) nz D

theorem growth (C k0 k : Nat) (hk : k0≤k)
    (hb : C*65^k0<169^k0) : C*65^k<169^k := by
  obtain ⟨j,hj⟩ : ∃ j : Nat, k=k0+j := ⟨k-k0,by omega⟩
  subst k
  clear hk
  induction j with
  | zero => simpa using hb
  | succ j ih =>
    rw [Nat.add_succ,Nat.pow_succ,Nat.pow_succ]
    have H := Nat.mul_lt_mul_of_pos_right ih (show 0<65 by decide)
    have J := Nat.mul_le_mul_left (169^(k0+j)) (show 65≤169 by decide)
    rw [← Nat.mul_assoc]
    exact Nat.lt_of_lt_of_le H J

theorem window_growth (k h : Nat)
    (hh : (h=1 ∧ 13≤k) ∨ (h=24 ∧ 214≤k)) :
    39*(1+2*65^h+65^(2*h))*65^k<13^(2*k) := by
  have E : 13^(2*k)=169^k := by rw [Nat.pow_mul]
  rw [E]
  rcases hh with ⟨e,he⟩|⟨e,he⟩
  · subst h
    exact growth _ 13 k he (by decide)
  · subst h
    exact growth _ 214 k he (by decide)

-- Three consecutive allowed windows cannot all contain their residues.
theorem no_three_windows (k h : Nat)
    (hh : (h=1 ∧ 13≤k) ∨ (h=24 ∧ 214≤k))
    (I0 J0 r0 I1 J1 r1 I2 J2 r2 : Int)
    (a : AxisAt k I0 J0 r0)
    (b : AxisAt (k+h) I1 J1 r1)
    (c : AxisAt (k+2*h) I2 J2 r2) :
    ¬ (r0.natAbs≤39*65^k ∧ r1.natAbs≤39*65^(k+h) ∧
       r2.natAbs≤39*65^(k+2*h)) := by
  intro ⟨ha,hb,hc⟩
  have hk : 2≤k := by omega
  have hs : h=1 ∨ h=24 := by omega
  have D := second_gap k h hk hs I0 J0 r0 I1 J1 r1 I2 J2 r2 a b c
  have G := window_growth k h hh
  have B : 39*65^k+2*(39*65^(k+h))+39*65^(k+2*h)<13^(2*k) := by
    rw [Nat.pow_add,Nat.pow_add]
    have E : 39*65^k+2*(39*(65^k*65^h))+39*(65^k*65^(2*h)) =
        39*(1+2*65^h+65^(2*h))*65^k := by grind
    rw [E]
    exact G
  have H : ((39*65^k+2*(39*65^(k+h))+39*65^(k+2*h):Nat):Int)<((13^(2*k):Nat):Int) := by omega
  push_cast at H
  have A0 : (r0.natAbs:Int)≤((39*65^k:Nat):Int) := by omega
  have A1 : (r1.natAbs:Int)≤((39*65^(k+h):Nat):Int) := by omega
  have A2 : (r2.natAbs:Int)≤((39*65^(k+2*h):Nat):Int) := by omega
  push_cast at A0 A1 A2
  omega

end DOAMNeighborAxis
#print axioms DOAMNeighborAxis.low125
#print axioms DOAMNeighborAxis.second_nonzero
#print axioms DOAMNeighborAxis.second_gap
#print axioms DOAMNeighborAxis.window_growth
#print axioms DOAMNeighborAxis.no_three_windows

namespace DOAMNeighborAxis
open DOAMJointAxis

-- The two-point determinant cancels the 13-adic linear term.
theorem pair_nonzero (k h : Nat) (hs : h=2 ∨ h=24) (r0 r1 : Int)
    (a : (125:Int) ∣ r0+57*((k:Int)-53*34^k))
    (b : (125:Int) ∣ r1+57*((k+h:Nat)-53*34^(k+h))) :
    ¬ (5:Int) ∣ (k:Int)*r1-((k+h:Nat):Int)*r0 := by
  intro hz
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := b
  obtain ⟨t,ht⟩ := hz
  have H : (5:Int) ∣ (3021*((k:Int)*(34^h-1)-(h:Int)))*(34:Int)^k := by
    refine ⟨t-25*((k:Int)*y-((k+h:Nat):Int)*x),?_⟩
    rw [Int.pow_add] at hy
    push_cast at hy ht ⊢
    grind
  have inv := unit_pow 5 34 4 (by decide) k
  have Q := cancel_unit_pow 5 ((34:Int)^k) ((4:Int)^k) (by decide) inv 1 _ H
  have Q' := cancel_unit_pow 5 3021 1 (by decide) (by decide) 1 _
      (show (5:Int)^1 ∣ ((k:Int)*(34^h-1)-(h:Int))*3021 by
        simpa [Int.mul_comm] using Q)
  have hd : (5:Int) ∣ 34^h-1 := by rcases hs with e|e <;> subst h <;> decide
  obtain ⟨v,hv⟩ := hd
  obtain ⟨u,hu⟩ := Q'
  rw [Int.pow_one] at hu
  have bad : (5:Int) ∣ (h:Int) := ⟨(k:Int)*v-u,by grind⟩
  rcases hs with e|e <;> subst h <;> exact (by decide : ¬ (5:Int) ∣ _) bad

theorem pair_gap (k h : Nat) (hk : 2≤k) (hs : h=2 ∨ h=24)
    (I0 J0 r0 I1 J1 r1 : Int)
    (a : AxisAt k I0 J0 r0) (b : AxisAt (k+h) I1 J1 r1) :
    (k:Int)*r1-((k+h:Nat):Int)*r0≤-(13:Int)^(2*k) ∨
    (13:Int)^(2*k)≤(k:Int)*r1-((k+h:Nat):Int)*r0 := by
  obtain ⟨aI,aIb,aJ,aJb,ar,as⟩ := a
  obtain ⟨bI,bIb,bJ,bJb,br,bs⟩ := b
  have N := pair_nonzero k h hs r0 r1
    (low125 k hk I0 r0 aI aIb ar) (low125 (k+h) (by omega) I1 r1 bI bIb br)
  have nz : (k:Int)*r1-((k+h:Nat):Int)*r0≠0 := by
    intro e
    apply N
    rw [e]
    simp
  obtain ⟨x,hx⟩ := as
  obtain ⟨y,hy⟩ := lower13 k (k+h) (by omega) J0 J1 aJ aJb bJ bJb r1 bs
  have D : (13:Int)^(2*k) ∣ (k:Int)*r1-((k+h:Nat):Int)*r0 := by
    refine ⟨(k:Int)*y-((k+h:Nat):Int)*x,?_⟩
    grind
  exact nonzero_multiple _ _ (Int.pow_pos (by decide)) nz D

theorem linear_growth (C k0 k : Nat) (hk0 : 1≤k0) (hk : k0≤k)
    (hb : C*k0*65^k0<169^k0) : C*k*65^k<169^k := by
  obtain ⟨j,hj⟩ : ∃ j : Nat, k=k0+j := ⟨k-k0,by omega⟩
  subst k
  clear hk
  induction j with
  | zero => simpa using hb
  | succ j ih =>
    let m := k0+j
    have H : m+1≤2*m := by dsimp [m]; omega
    have L := Nat.mul_le_mul_right (65^m*65) (Nat.mul_le_mul_left C H)
    have E : C*(2*m)*(65^m*65)=(C*m*65^m)*130 := by grind
    rw [E] at L
    have P := Nat.mul_lt_mul_of_pos_right ih (show 0<130 by decide)
    have Q := Nat.mul_le_mul_left (169^m) (show 130≤169 by decide)
    change C*(m+1)*65^(m+1)<169^(m+1)
    rw [Nat.pow_succ,Nat.pow_succ]
    exact Nat.lt_of_le_of_lt L (Nat.lt_of_lt_of_le P Q)

theorem pair_window_growth (k h : Nat)
    (hh : (h=2 ∧ 16≤k) ∨ (h=24 ∧ 114≤k)) :
    (k+h)*(39*65^k)+k*(39*65^(k+h))<13^(2*k) := by
  have B : 39*(2+65^h)*k*65^k<169^k := by
    rcases hh with ⟨e,he⟩|⟨e,he⟩
    · subst h
      exact linear_growth _ 16 k (by decide) he (by decide)
    · subst h
      exact linear_growth _ 114 k (by decide) he (by decide)
  have hhk : h≤k := by omega
  have L := Nat.mul_le_mul_right (39*65^k) (show k+h≤2*k by omega)
  have R : (2*k)*(39*65^k)+k*(39*65^(k+h))=39*(2+65^h)*k*65^k := by
    rw [Nat.pow_add]
    grind
  rw [Nat.pow_mul]
  change _<169^k
  rw [← R] at B
  omega

theorem no_two_windows (k h : Nat)
    (hh : (h=2 ∧ 16≤k) ∨ (h=24 ∧ 114≤k))
    (I0 J0 r0 I1 J1 r1 : Int)
    (a : AxisAt k I0 J0 r0) (b : AxisAt (k+h) I1 J1 r1) :
    ¬ (r0.natAbs≤39*65^k ∧ r1.natAbs≤39*65^(k+h)) := by
  intro ⟨ha,hb⟩
  have D := pair_gap k h (by omega) (by omega) I0 J0 r0 I1 J1 r1 a b
  have G := pair_window_growth k h hh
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

end DOAMNeighborAxis
#print axioms DOAMNeighborAxis.pair_nonzero
#print axioms DOAMNeighborAxis.pair_gap
#print axioms DOAMNeighborAxis.pair_window_growth
#print axioms DOAMNeighborAxis.no_two_windows
