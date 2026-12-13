import HardABCBridge
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

namespace DOAMJointAxis
open GlobalSeparation

-- Explicit Hensel lifting: only integer divisibility, no new axioms.
theorem branch (p i b : Int) (h0 : p ∣ i*i+1)
    (hinv : p ∣ 2*i*b-1) (j : Nat) :
    ∃ I : Int, p^(j+1) ∣ I*I+1 ∧ p ∣ I-i := by
  induction j with
  | zero =>
    exact ⟨i,by rw [show 0+1=1 by rfl,Int.pow_one]; exact h0,by simp⟩
  | succ j ih =>
    obtain ⟨I,⟨t,ht⟩,⟨a,ha⟩⟩ := ih
    obtain ⟨c,hc⟩ := hinv
    let M := p^(j+1)
    let L := p^j
    have hML : M=p*L := by dsimp [M,L]; rw [Int.pow_succ]; grind
    have hI : I*I+1=M*t := ht
    let K := I-t*b*M
    refine ⟨K,?_,?_⟩
    · refine ⟨t*(-c-2*a*b)+t*t*b*b*L,?_⟩
      change K*K+1=p^(j+1+1)*_
      rw [Int.pow_succ]
      change K*K+1=M*p*_
      dsimp [K]
      calc
        _ = M*t*(1-2*I*b)+t*t*b*b*M*M := by grind
        _ = M*p*(t*(-c-2*a*b)+t*t*b*b*L) := by grind
    · exact ⟨a-t*b*L,by dsimp [K]; grind⟩

def ph (I : Int) (z : G) : Int := z.re+I*z.im

theorem proj_power (I M : Int) (hI : M ∣ I*I+1) (z : G) (n : Nat) :
    M ∣ ph I (gp z n)-(ph I z)^n := by
  obtain ⟨c,hc⟩ := hI
  induction n with
  | zero => simp [gp,ph]
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨a*ph I z-c*(gp z n).im*z.im,?_⟩
    simp only [gp,Int.pow_succ,ph,mul] at *
    grind

theorem proj_annihilate (p I : Int) (z : G) (n : Nat)
    (hI : p^n ∣ I*I+1) (hz : p ∣ ph I z) :
    p^n ∣ ph I (gp z n) := by
  obtain ⟨a,ha⟩ := proj_power I (p^n) hI z n
  obtain ⟨b,hb⟩ := hz
  refine ⟨a+b^n,?_⟩
  rw [hb,Int.mul_pow] at ha
  grind

theorem proj_mul_dvd (I M : Int) (hI : M ∣ I*I+1)
    (z v : G) : M ∣ ph I (mul z v)-ph I z*ph I v := by
  obtain ⟨c,hc⟩ := hI
  refine ⟨-c*z.im*v.im,?_⟩
  simp [ph,mul]
  grind

theorem proj_sum (I : Int) (z v : G) :
    ph I (add z v)=ph I z+ph I v := by simp [ph,add]; grind

def W (k : Nat) : G := mul (den (gp U (2*k))) (gp V (2*k))
def E (I : Int) (k : Nat) : Int :=
  ph I ⟨4,-1⟩ * (ph I (mul (conj U) V))^(2*k)

theorem projection5 (k : Nat) (I : Int)
    (hI : (5:Int)^(2*k) ∣ I*I+1) (hbase : (5:Int) ∣ I-2) :
    (5:Int)^(2*k) ∣ ph I (W k)-E I k := by
  let M := (5:Int)^(2*k)
  have hz : (5:Int) ∣ ph I U := by
    obtain ⟨a,ha⟩ := hbase
    exact ⟨-a,by simp [ph,U]; grind⟩
  obtain ⟨a,ha⟩ := proj_annihilate 5 I U (2*k) hI hz
  obtain ⟨b,hb⟩ := proj_mul_dvd I M hI ⟨34,0⟩ (gp U (2*k))
  obtain ⟨c,hc⟩ := proj_mul_dvd I M hI ⟨4,-1⟩ (conj (gp U (2*k)))
  obtain ⟨d,hd⟩ := proj_mul_dvd I M hI (den (gp U (2*k))) (gp V (2*k))
  obtain ⟨e,he⟩ := proj_mul_dvd I M hI (conj (gp U (2*k))) (gp V (2*k))
  obtain ⟨f,hf⟩ := proj_power I M hI (mul (conj U) V) (2*k)
  have H : mul (conj (gp U (2*k))) (gp V (2*k)) =
      gp (mul (conj U) V) (2*k) := by rw [gp_product_g,gp_conj_g]
  rw [H] at he
  have Hden : ph I (den (gp U (2*k))) =
      ph I (mul ⟨34,0⟩ (gp U (2*k))) +
      ph I (mul ⟨4,-1⟩ (conj (gp U (2*k)))) := proj_sum _ _ _
  refine ⟨d+(34*a+b+c)*ph I (gp V (2*k))+(4-I)*(f-e),?_⟩
  change ph I (W k)-E I k=M*_
  have h34 : ph I ⟨34,0⟩=34 := by simp [ph]
  have h4 : ph I ⟨4,-1⟩=4-I := by simp [ph]; grind
  unfold W E
  grind

theorem projection13 (k : Nat) (J : Int)
    (hJ : (13:Int)^(2*k) ∣ J*J+1) (hbase : (13:Int) ∣ J-5) :
    (13:Int)^(2*k) ∣ ph J (W k) := by
  let M := (13:Int)^(2*k)
  have hz : (13:Int) ∣ ph J V := by
    obtain ⟨a,ha⟩ := hbase
    exact ⟨1+2*a,by simp [ph,V]; grind⟩
  obtain ⟨a,ha⟩ := proj_annihilate 13 J V (2*k) hJ hz
  obtain ⟨b,hb⟩ := proj_mul_dvd J M hJ (den (gp U (2*k))) (gp V (2*k))
  exact ⟨b+ph J (den (gp U (2*k)))*a,by unfold W; grind⟩

theorem axis_congruence (k w I E M : Int)
    (hI : M ∣ I*I+1) (hP : M ∣ -k+I*w-E) :
    M ∣ w+I*(k+E) := by
  obtain ⟨s,hs⟩ := hI
  obtain ⟨t,ht⟩ := hP
  exact ⟨s*w-I*t,by grind⟩

-- A putative zero must belong to a narrow annulus, not the whole disk.
theorem annulus (R k w : Nat) (hR : 0<R) (hk : k*k≤R)
    (hlo : 841*R*R≤k*k+w*w) (hhi : k*k+w*w≤1521*R*R) :
    29*R≤w ∧ w≤39*R := by
  constructor
  · by_cases H : 29*R≤w
    · exact H
    · have h : w+1≤29*R := by omega
      have A := Nat.mul_le_mul h h
      have B : w*w+2*w+1≤841*R*R := by
        calc
          _ = (w+1)*(w+1) := by grind
          _ ≤ (29*R)*(29*R) := A
          _ = _ := by grind
      have hw : R≤w := by
        by_cases H' : R≤w
        · exact H'
        · have hh : w≤R := by omega
          have Hs := Nat.mul_le_mul hh hh
          have Hr : R≤R*R := by
            simpa using Nat.mul_le_mul_left R (show 1≤R by omega)
          have E : 841*R*R=841*(R*R) := by grind
          omega
      omega
  · by_cases H : w≤39*R
    · exact H
    · have h : 39*R<w := by omega
      have A := Nat.mul_lt_mul_of_pos_right h (show 0<w by omega)
      have B := Nat.mul_le_mul_left (39*R) (show 39*R≤w by omega)
      have E : (39*R)*(39*R)=1521*R*R := by grind
      omega

theorem k_square_bound (k : Nat) : k*k≤65^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases h : k=0
    · subst k
      decide
    · have H : k+1≤2*k := by omega
      have P := Nat.mul_le_mul H H
      have E : (2*k)*(2*k)=4*(k*k) := by grind
      rw [E] at P
      rw [Nat.pow_succ]
      omega
theorem hard_annulus (k : Nat) (hz : hard (2*k)=0) :
    29*65^k≤(W k).im.natAbs ∧ (W k).im.natAbs≤39*65^k := by
  have hx : (W k).re=-(k:Int) := by
    have H := hard_even k
    rw [hz] at H
    change 0=2*(k:Int)+2*(W k).re at H
    omega
  have A := norm_den_lower (gp U (2*k))
  have B := norm_den_upper (gp U (2*k))
  have C : norm (gp U (2*k))=(5:Int)^(2*k) := by rw [norm_gp]; rfl
  have D : norm (gp V (2*k))=(13:Int)^(2*k) := by rw [norm_gp]; rfl
  rw [C] at A B
  have H := zero_norm_equation (gp U (2*k)) (gp V (2*k)) (k:Int) hx
  rw [D] at H
  have P : 0≤(13:Int)^(2*k) := Int.pow_nonneg (by decide)
  have L := Int.mul_le_mul_of_nonneg_right A P
  have U1 := Int.mul_le_mul_of_nonneg_right B P
  rw [Int.mul_assoc,← Int.mul_pow] at L
  rw [Int.mul_assoc,← Int.mul_pow] at U1
  change (841:Int)*65^(2*k)≤_ at L
  change _≤(1521:Int)*65^(2*k) at U1
  have low : (841:Int)*65^(2*k)≤(k:Int)*(k:Int)+(W k).im*(W k).im := by
    change (k:Int)*(k:Int)+(W k).im*(W k).im=_ at H
    rw [H]; exact L
  have high : (k:Int)*(k:Int)+(W k).im*(W k).im≤1521*65^(2*k) := by
    change (k:Int)*(k:Int)+(W k).im*(W k).im=_ at H
    rw [H]; exact U1
  have lo : 841*65^k*65^k≤k*k+(W k).im.natAbs*(W k).im.natAbs := by
    have h : (841:Int)*65^k*65^k≤(k:Int)*(k:Int)+(W k).im*(W k).im := by
      rw [show 2*k=k+k by omega,Int.pow_add] at low
      grind
    have hh : ((841*65^k*65^k:Nat):Int)≤((k*k+(W k).im.natAbs*(W k).im.natAbs:Nat):Int) := by
      push_cast; rw [Int.natAbs_mul_self']; exact h
    omega
  have hi : k*k+(W k).im.natAbs*(W k).im.natAbs≤1521*65^k*65^k := by
    have h : (k:Int)*(k:Int)+(W k).im*(W k).im≤1521*65^k*65^k := by
      rw [show 2*k=k+k by omega,Int.pow_add] at high
      grind
    have hh : ((k*k+(W k).im.natAbs*(W k).im.natAbs:Nat):Int)≤((1521*65^k*65^k:Nat):Int) := by
      push_cast; rw [Int.natAbs_mul_self']; exact h
    omega
  exact annulus (65^k) k _ (Nat.pow_pos (by decide)) (k_square_bound k) lo hi
theorem hard_zero_joint (k : Nat) (hk : 0<k) (hz : hard (2*k)=0) :
    ∃ I J w : Int,
      (5:Int)^(2*k) ∣ I*I+1 ∧ (5:Int) ∣ I-2 ∧
      (13:Int)^(2*k) ∣ J*J+1 ∧ (13:Int) ∣ J-5 ∧
      (5:Int)^(2*k) ∣ w+I*((k:Int)+E I k) ∧
      (13:Int)^(2*k) ∣ w+J*(k:Int) ∧
      29*65^k≤w.natAbs ∧ w.natAbs≤39*65^k := by
  obtain ⟨I,hI,hIb⟩ := branch 5 2 4 (by decide) (by decide) (2*k-1)
  obtain ⟨J,hJ,hJb⟩ := branch 13 5 4 (by decide) (by decide) (2*k-1)
  rw [show 2*k-1+1=2*k by omega] at hI hJ
  have hx : (W k).re=-(k:Int) := by
    have H := hard_even k
    rw [hz] at H
    change 0=2*(k:Int)+2*(W k).re at H
    omega
  have P := projection5 k I hI hIb
  have Q := projection13 k J hJ hJb
  unfold ph at P Q
  rw [hx] at P Q
  have L := axis_congruence (k:Int) (W k).im I (E I k) _ hI P
  have R := axis_congruence (k:Int) (W k).im J 0 _ hJ (by simpa using Q)
  exact ⟨I,J,(W k).im,hI,hIb,hJ,hJb,L,by simpa using R,hard_annulus k hz⟩

end DOAMJointAxis
#print axioms DOAMJointAxis.branch
#print axioms DOAMJointAxis.proj_annihilate
#print axioms DOAMJointAxis.projection5
#print axioms DOAMJointAxis.projection13
#print axioms DOAMJointAxis.annulus
#print axioms DOAMJointAxis.hard_annulus
#print axioms DOAMJointAxis.hard_zero_joint

namespace DOAMJointAxis
open GlobalSeparation

-- Cancellation of a unit modulo an arbitrary prime power, using an
-- explicit inverse modulo p. This does not require primality.
theorem cancel_unit_pow (p y b : Int) (hp : p≠0)
    (hy : p ∣ y*b-1) (n : Nat) (x : Int)
    (h : p^n ∣ x*y) : p^n ∣ x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    obtain ⟨c,hc⟩ := h
    obtain ⟨d,hd⟩ := hy
    let z := p^n*c*b-x*d
    have hx : x=p*z := by
      dsimp [z]
      rw [Int.pow_succ] at hc
      grind
    have H : p*(z*y-p^n*c)=0 := by
      rw [Int.pow_succ,hx] at hc
      grind
    have Z : z*y-p^n*c=0 := by
      rcases Int.mul_eq_zero.mp H with h0|h1
      · exact False.elim (hp h0)
      · exact h1
    obtain ⟨t,ht⟩ := ih z ⟨c,by omega⟩
    refine ⟨t,?_⟩
    rw [hx,ht,Int.pow_succ]
    grind

theorem unit_pow (p y b : Int) (h : p ∣ y*b-1) (n : Nat) :
    p ∣ y^n*b^n-1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨a,ha⟩ := h
    obtain ⟨c,hc⟩ := ih
    refine ⟨a+c+a*c*p,?_⟩
    rw [Int.pow_succ,Int.pow_succ]
    grind

theorem branch_unique (p i b I J : Int) (hp : p≠0)
    (hinv : p ∣ 2*i*b-1) (n : Nat)
    (hI : p^n ∣ I*I+1) (hJ : p^n ∣ J*J+1)
    (hi : p ∣ I-i) (hj : p ∣ J-i) : p^n ∣ I-J := by
  obtain ⟨a,ha⟩ := hi
  obtain ⟨c,hc⟩ := hj
  obtain ⟨d,hd⟩ := hinv
  have inv : p ∣ (I+J)*b-1 := ⟨d+(a+c)*b,by grind⟩
  obtain ⟨u,hu⟩ := hI
  obtain ⟨v,hv⟩ := hJ
  exact cancel_unit_pow p (I+J) b hp inv n (I-J) ⟨u-v,by grind⟩

theorem join65 (n : Nat) (x : Int)
    (h5 : (5:Int)^n ∣ x) (h13 : (13:Int)^n ∣ x) : (65:Int)^n ∣ x := by
  obtain ⟨t,ht⟩ := h13
  have inv := unit_pow 5 13 2 (by decide) n
  have H : (5:Int)^n ∣ t*(13:Int)^n := by
    have E : t*(13:Int)^n=x := by grind
    rw [E]
    exact h5
  obtain ⟨s,hs⟩ := cancel_unit_pow 5 ((13:Int)^n) ((2:Int)^n) (by decide) inv n t H
  refine ⟨s,?_⟩
  rw [ht,hs,show (65:Int)=13*5 by decide,Int.mul_pow]
  grind

theorem centered_unique (M w r : Int)
    (hM : 0<M) (hw1 : -M<2*w) (hw2 : 2*w<M)
    (hr1 : -M≤2*r) (hr2 : 2*r≤M) (hd : M ∣ w-r) : w=r := by
  obtain ⟨t,ht⟩ := hd
  by_cases hp : 0<t
  · have H := Int.mul_nonneg (show 0≤M by omega) (show 0≤t-1 by omega)
    have E : M*(t-1)=M*t-M := by grind
    rw [E] at H
    omega
  · by_cases hn : t<0
    · have H := Int.mul_nonneg (show 0≤M by omega) (show 0≤-t-1 by omega)
      have E : M*(-t-1)=-(M*t)-M := by grind
      rw [E] at H
      omega
    · have E : t=0 := by omega
      simp [E] at ht
      omega

theorem radial_gap (k : Nat) (hk : 2≤k) :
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

-- End-to-end certificate: the supplied residues can be checked by
-- modular arithmetic. No assumption of a general separation theorem.
theorem hard_nonzero_of_axis (k : Nat) (hk : 2≤k) (I J r : Int)
    (hI : (5:Int)^(2*k) ∣ I*I+1) (hIb : (5:Int) ∣ I-2)
    (hJ : (13:Int)^(2*k) ∣ J*J+1) (hJb : (13:Int) ∣ J-5)
    (h5 : (5:Int)^(2*k) ∣ r+I*((k:Int)+E I k))
    (h13 : (13:Int)^(2*k) ∣ r+J*(k:Int))
    (hr1 : -(65:Int)^(2*k)≤2*r) (hr2 : 2*r≤(65:Int)^(2*k))
    (outside : r.natAbs<29*65^k ∨ 39*65^k<r.natAbs) :
    hard (2*k)≠0 := by
  intro hz
  let w := (W k).im
  have hx : (W k).re=-(k:Int) := by
    have H := hard_even k
    rw [hz] at H
    change 0=2*(k:Int)+2*(W k).re at H
    omega
  have P := projection5 k I hI hIb
  have Q := projection13 k J hJ hJb
  unfold ph at P Q
  rw [hx] at P Q
  have L := axis_congruence (k:Int) w I (E I k) _ hI P
  have R := axis_congruence (k:Int) w J 0 _ hJ (by simpa using Q)
  obtain ⟨a,ha⟩ := L
  obtain ⟨b,hb⟩ := h5
  obtain ⟨c,hc⟩ := R
  obtain ⟨d,hd⟩ := h13
  have hL : (5:Int)^(2*k) ∣ w-r := ⟨a-b,by grind⟩
  have hR : (13:Int)^(2*k) ∣ w-r := ⟨c-d,by grind⟩
  have D := join65 (2*k) (w-r) hL hR
  have bounds : 29*65^k≤w.natAbs ∧ w.natAbs≤39*65^k := hard_annulus k hz
  have gap := radial_gap k hk
  have gapI : (78:Int)*65^k < 65^(2*k) := by
    have H : ((78*65^k:Nat):Int)<((65^(2*k):Nat):Int) := by omega
    push_cast at H
    exact H
  have wb : w.natAbs≤39*65^k := bounds.2
  have wbI : (w.natAbs:Int)≤39*65^k := by
    have H : (w.natAbs:Int)≤((39*65^k:Nat):Int) := by omega
    push_cast at H
    exact H
  have hM : 0<(65:Int)^(2*k) := Int.pow_pos (by decide)
  have he := centered_unique ((65:Int)^(2*k)) w r hM (by omega) (by omega) hr1 hr2 D
  rw [he] at bounds
  omega

end DOAMJointAxis
#print axioms DOAMJointAxis.branch_unique
#print axioms DOAMJointAxis.join65
#print axioms DOAMJointAxis.hard_nonzero_of_axis
