import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Jacobian of the two synchronized weighted orbital vectors,
and finite dyadic localization with exact integer denominators.
No global separation or ABC bound is assumed. -/
namespace DOAMJacobianDyadic
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def gp {R : Type*} [CommRing R] (a b : R) : Nat → R × R
  | 0 => (1,0)
  | n+1 => let p := gp a b n; (a*p.1-b*p.2,b*p.1+a*p.2)

theorem gp_norm {R : Type*} [CommRing R] (a b : R) (n : Nat) :
    (gp a b n).1^2+(gp a b n).2^2=(a^2+b^2)^n := by
  induction n with
  | zero => simp [gp]
  | succ n ih =>
    simp only [gp,pow_succ (a^2+b^2) n]
    linear_combination (a^2+b^2)*ih

theorem gp_cast (p : Nat) (a b : Int) (n : Nat) :
    (((gp a b n).1:ZMod p),((gp a b n).2:ZMod p)) =
    gp (a:ZMod p) (b:ZMod p) n := by
  induction n with
  | zero => simp [gp]
  | succ n ih =>
    have h1 := congrArg Prod.fst ih
    have h2 := congrArg Prod.snd ih
    change ((gp a b n).1:ZMod p)=(gp (a:ZMod p) (b:ZMod p) n).1 at h1
    change ((gp a b n).2:ZMod p)=(gp (a:ZMod p) (b:ZMod p) n).2 at h2
    simp only [gp,Int.cast_add,Int.cast_sub,Int.cast_mul,h1,h2]

theorem period {R : Type*} [CommRing R] (a b : R)
    (h : gp a b 52=gp a b 4) (n : Nat) :
    gp a b (4+n+48)=gp a b (4+n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [show 4+(n+1)+48=4+n+48+1 by omega]
    change (a*(gp a b (4+n+48)).1-b*(gp a b (4+n+48)).2,
      b*(gp a b (4+n+48)).1+a*(gp a b (4+n+48)).2) =
      (a*(gp a b (4+n)).1-b*(gp a b (4+n)).2,
      b*(gp a b (4+n)).1+a*(gp a b (4+n)).2)
    rw [ih]

theorem gate {R : Type*} [CommRing R] (a b : R)
    (h : gp a b 52=gp a b 4) (j : Nat) :
    gp a b (4+48*j)=gp a b 4 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show 4+48*(j+1)=4+48*j+48 by omega,period a b h,ih]

theorem phase5 (j : Nat) :
    gp (2:ZMod 5) (-1) (4+48*j)=(3,1) ∧
    gp (3:ZMod 5) 2 (4+48*j)=(1,0) := by
  constructor
  · rw [gate _ _ (by decide)]; decide
  · rw [gate _ _ (by decide)]; decide

theorem phase7 (j : Nat) :
    gp (2:ZMod 7) (-1) (4+48*j)=(0,4) ∧
    gp (3:ZMod 7) 2 (4+48*j)=(0,1) := by
  constructor
  · rw [gate _ _ (by decide)]; decide
  · rw [gate _ _ (by decide)]; decide

theorem phase13 (j : Nat) :
    gp (2:ZMod 13) (-1) (4+48*j)=(6,2) ∧
    gp (3:ZMod 13) 2 (4+48*j)=(11,3) := by
  constructor
  · rw [gate _ _ (by decide)]; decide
  · rw [gate _ _ (by decide)]; decide

def PX {R : Type*} [CommRing R] (a b c d : R) := 34*(a*c-b*d)
def PY {R : Type*} [CommRing R] (a b c d : R) := 34*(a*d+b*c)
def QX {R : Type*} [CommRing R] (a b c d : R) := 4*(a*c+b*d)-(b*c-a*d)
def QY {R : Type*} [CommRing R] (a b c d : R) := a*c+b*d+4*(b*c-a*d)
def L13 {R : Type*} [CommRing R] (a b : R) := b^2-a^2-8*a*b
def L5 {R : Type*} [CommRing R] (c d : R) := c^2-d^2-8*c*d

theorem det13_factor {R : Type*} [CommRing R] (a b c d : R) :
    -PX a b c d*QY a b c d-PY a b c d*QX a b c d =
      34*(c^2+d^2)*L13 a b := by
  unfold PX PY QX QY L13
  ring

theorem det5_factor {R : Type*} [CommRing R] (a b c d : R) :
    PX a b c d*QY a b c d-PY a b c d*QX a b c d =
      34*(a^2+b^2)*L5 c d := by
  unfold PX PY QX QY L5
  ring

-- Entries are integral; the factors remaining after removing 13^n
-- and 5^n are units at the indicated primes.
theorem units13 (a b c d : Int)
    (ha : (a:ZMod 13)=6) (hb : (b:ZMod 13)=2)
    (hc : (c:ZMod 13)=11) (hd : (d:ZMod 13)=3) :
    ((34*L13 a b:Int):ZMod 13)=3 ∧
    ((PX a b c d:Int):ZMod 13)=12 := by
  simp only [L13,PX,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_pow,Int.cast_ofNat,ha,hb,hc,hd]
  decide

theorem units5 (a b c d : Int)
    (ha : (a:ZMod 5)=3) (hb : (b:ZMod 5)=1)
    (hc : (c:ZMod 5)=1) (hd : (d:ZMod 5)=0) :
    ((34*L5 c d:Int):ZMod 5)=4 ∧
    ((PX a b c d:Int):ZMod 5)=2 := by
  simp only [L5,PX,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_pow,Int.cast_ofNat,ha,hb,hc,hd]
  decide

theorem units7 (a b c d : Int)
    (ha : (a:ZMod 7)=0) (hb : (b:ZMod 7)=4)
    (hc : (c:ZMod 7)=0) (hd : (d:ZMod 7)=1) :
    ((PX a b c d:Int):ZMod 7)=4 ∧
    ((QX a b c d:Int):ZMod 7)=2 ∧
    ((PX a b c d*QX a b c d:Int):ZMod 7)=1 := by
  simp only [PX,QX,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_ofNat,ha,hb,hc,hd]
  decide

-- Exact adjugate: an integer matrix with determinant divisible by M
-- has a nonzero modular kernel if the indicated entry is a unit.
theorem adjugate_kernel (a b c d M : Int)
    (h : M ∣ a*d-b*c) :
    M ∣ a*d+b*(-c) ∧ M ∣ c*d+d*(-c) := by
  constructor
  · simpa only [mul_neg,sub_eq_add_neg] using h
  · rw [show c*d+d*(-c)=0 by ring]
    exact dvd_zero _

theorem adjugate_inverse (a b c d s t e f : Int)
    (h1 : a*s+b*t=e) (h2 : c*s+d*t=f) :
    (a*d-b*c)*s=d*e-b*f ∧
    (a*d-b*c)*t=a*f-c*e := by
  constructor
  · linear_combination d*h1-b*h2
  · linear_combination a*h2-c*h1

-- The Hessian at a fixed pair of radii is diagonal (-x,-z).
-- Trace at a zero and discriminant supply no independent equation.
theorem hessian_at_zero (x z k : Int) (h : x+z= -k) :
    -x-z=k ∧ k^2-4*x*z=(x-z)^2 := by
  constructor
  · omega
  · linear_combination -(x+z-k)*h

-- Two rational candidates in the same half-open cell. Denominator
-- bound B, and cell scale q>=B^2, imply exact equality.
theorem bounded_rational_cell (a b c d B q l : Int)
    (hb : 0<b) (hd : 0<d) (hB1 : b≤B) (hB2 : d≤B)
    (hq : B^2≤q)
    (h1 : l*b≤q*a) (h2 : q*a<(l+1)*b)
    (h3 : l*d≤q*c) (h4 : q*c<(l+1)*d) :
    a*d=b*c := by
  have hB : 0<B := lt_of_lt_of_le hb hB1
  have hbd : b*d≤q := by
    calc
      b*d≤B*B := mul_le_mul hB1 hB2 hd.le hB.le
      _=B^2 := by ring
      _≤q := hq
  have hqp : 0<q := lt_of_lt_of_le (mul_pos hb hd) hbd
  have hA := mul_lt_mul_of_pos_right h2 hd
  have hB' := mul_le_mul_of_nonneg_right h3 hb.le
  have hC := mul_lt_mul_of_pos_right h4 hb
  have hD := mul_le_mul_of_nonneg_right h1 hd.le
  have up : q*(a*d-b*c)<b*d := by nlinarith only [hA,hB']
  have dn : q*(b*c-a*d)<b*d := by nlinarith only [hC,hD]
  by_contra hn
  rcases lt_or_gt_of_ne hn with ht|ht
  · have H : 1≤b*c-a*d := by omega
    have HH := mul_le_mul_of_nonneg_left H hqp.le
    linarith
  · have H : 1≤a*d-b*c := by omega
    have HH := mul_le_mul_of_nonneg_left H hqp.le
    linarith

theorem fixed_grid_cell (a c R q l : Int) (hR : 0<R) (hq : R≤q)
    (h1 : l*R≤q*a) (h2 : q*a<(l+1)*R)
    (h3 : l*R≤q*c) (h4 : q*c<(l+1)*R) : a=c := by
  have hqp : 0<q := lt_of_lt_of_le hR hq
  have up : q*(a-c)<R := by nlinarith only [h2,h3]
  have dn : q*(c-a)<R := by nlinarith only [h4,h1]
  by_contra hn
  rcases lt_or_gt_of_ne hn with ht|ht
  · have H : 1≤c-a := by omega
    have HH := mul_le_mul_of_nonneg_left H hqp.le
    linarith
  · have H : 1≤a-c := by omega
    have HH := mul_le_mul_of_nonneg_left H hqp.le
    linarith

theorem grid_scale (k : Nat) : (65:Int)^k≤2^(7*k) := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _


theorem cp_pow_right (a b : Int) (h : IsCoprime a b) (n : Nat) :
    IsCoprime a (b^n) := by
  induction n with
  | zero => exact ⟨0,1,by ring⟩
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul_right h


theorem odd_denominator (k m : Nat) :
    IsCoprime ((65:Int)^k) ((2:Int)^m) := by
  have h : IsCoprime (65:Int) 2 := ⟨1,-32,by decide⟩
  exact cp_pow_right _ _ (cp_pow_right 2 65 h.symm k).symm m

theorem dyadic_target_impossible (k m : Nat) (l : Int)
    (hk : 0<k) (hs : (k:Int)<65^k) :
    (2:Int)^m*(k:Int)≠l*65^k := by
  intro h
  have hd : (65:Int)^k ∣ (2:Int)^m*(k:Int) := ⟨l,by rw [h]; ring⟩
  have hd' := (odd_denominator k m).dvd_of_dvd_mul_left hd
  have H := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd' (by
    exact_mod_cast hs)
  omega

#print axioms gp_norm
#print axioms gp_cast
#print axioms period
#print axioms gate
#print axioms phase5
#print axioms phase7
#print axioms phase13
#print axioms det13_factor
#print axioms det5_factor
#print axioms units13
#print axioms units5
#print axioms units7
#print axioms adjugate_kernel
#print axioms adjugate_inverse
#print axioms hessian_at_zero
#print axioms bounded_rational_cell
#print axioms fixed_grid_cell
#print axioms grid_scale
#print axioms odd_denominator
#print axioms dyadic_target_impossible
theorem gate_coordinates (p j : Nat) (a b c d : ZMod p)
    (hu : gp (2:ZMod p) (-1) (4+48*j)=(a,b))
    (hv : gp (3:ZMod p) 2 (4+48*j)=(c,d)) :
    let u := gp (2:Int) (-1) (4+48*j)
    let v := gp (3:Int) 2 (4+48*j)
    (u.1:ZMod p)=a ∧ (u.2:ZMod p)=b ∧
    (v.1:ZMod p)=c ∧ (v.2:ZMod p)=d := by
  dsimp
  have H := gp_cast p 2 (-1) (4+48*j)
  have J := gp_cast p 3 2 (4+48*j)
  push_cast at H J
  rw [hu] at H
  rw [hv] at J
  exact ⟨congrArg Prod.fst H,congrArg Prod.snd H,
    congrArg Prod.fst J,congrArg Prod.snd J⟩

theorem actual_det13 (j : Nat) :
    let n := 4+48*j
    let u := gp (2:Int) (-1) n
    let v := gp (3:Int) 2 n
    let x := PX u.1 u.2 v.1 v.2
    let y := PY u.1 u.2 v.1 v.2
    let z := QX u.1 u.2 v.1 v.2
    let w := QY u.1 u.2 v.1 v.2
    (-x*w-y*z)=13^n*(34*L13 u.1 u.2) ∧
      ((34*L13 u.1 u.2:Int):ZMod 13)=3 ∧ (x:ZMod 13)=12 := by
  dsimp
  obtain ⟨hu,hv⟩ := phase13 j
  obtain ⟨ha,hb,hc,hd⟩ := gate_coordinates 13 j 6 2 11 3 hu hv
  refine ⟨?_, units13 _ _ _ _ ha hb hc hd⟩
  rw [det13_factor]
  have H := gp_norm (3:Int) 2 (4+48*j)
  norm_num at H
  rw [H]
  ring

theorem actual_det5 (j : Nat) :
    let n := 4+48*j
    let u := gp (2:Int) (-1) n
    let v := gp (3:Int) 2 n
    let x := PX u.1 u.2 v.1 v.2
    let y := PY u.1 u.2 v.1 v.2
    let z := QX u.1 u.2 v.1 v.2
    let w := QY u.1 u.2 v.1 v.2
    x*w-y*z=5^n*(34*L5 v.1 v.2) ∧
      ((34*L5 v.1 v.2:Int):ZMod 5)=4 ∧ (x:ZMod 5)=2 := by
  dsimp
  obtain ⟨hu,hv⟩ := phase5 j
  obtain ⟨ha,hb,hc,hd⟩ := gate_coordinates 5 j 3 1 1 0 hu hv
  refine ⟨?_, units5 _ _ _ _ ha hb hc hd⟩
  rw [det5_factor]
  have H := gp_norm (2:Int) (-1) (4+48*j)
  norm_num at H
  rw [H]
  ring

theorem next_power_not_dvd (p L : Int) (n : Nat)
    (hp : p≠0) (hL : ¬ p ∣ L) : ¬ p^(n+1) ∣ p^n*L := by
  rintro ⟨t,ht⟩
  rw [pow_succ] at ht
  have H : p^n*(L-p*t)=0 := by linear_combination ht
  have H' := (mul_eq_zero.mp H).resolve_left (pow_ne_zero n hp)
  exact hL ⟨t,by omega⟩

theorem exact_depth13 (L : Int) (n : Nat)
    (hL : (L:ZMod 13)=3) :
    (13:Int)^n ∣ 13^n*L ∧ ¬ (13:Int)^(n+1) ∣ 13^n*L := by
  refine ⟨⟨L,rfl⟩,next_power_not_dvd 13 L n (by decide) ?_⟩
  rintro ⟨t,ht⟩
  rw [ht,Int.cast_mul] at hL
  rw [show ((13:Int):ZMod 13)=0 by decide,zero_mul] at hL
  exact (by decide : (0:ZMod 13)≠3) hL

theorem exact_depth5 (L : Int) (n : Nat)
    (hL : (L:ZMod 5)=4) :
    (5:Int)^n ∣ 5^n*L ∧ ¬ (5:Int)^(n+1) ∣ 5^n*L := by
  refine ⟨⟨L,rfl⟩,next_power_not_dvd 5 L n (by decide) ?_⟩
  rintro ⟨t,ht⟩
  rw [ht,Int.cast_mul] at hL
  rw [show ((5:Int):ZMod 5)=0 by decide,zero_mul] at hL
  exact (by decide : (0:ZMod 5)≠4) hL

theorem target_growth (k : Nat) : (k:Int)<65^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    push_cast
    omega

#print axioms cp_pow_right
#print axioms gate_coordinates
#print axioms actual_det13
#print axioms actual_det5
#print axioms next_power_not_dvd
#print axioms exact_depth13
#print axioms exact_depth5
#print axioms target_growth


theorem actual_hessian7 (j : Nat) :
    let n := 4+48*j
    let u := gp (2:Int) (-1) n
    let v := gp (3:Int) 2 n
    let x := PX u.1 u.2 v.1 v.2
    let y := PY u.1 u.2 v.1 v.2
    let z := QX u.1 u.2 v.1 v.2
    let w := QY u.1 u.2 v.1 v.2
    ((x*z:Int):ZMod 7)=1 ∧ (w:ZMod 7)=4 ∧
    ((-x*w-y*z:Int):ZMod 7)=5 ∧ ((x*w-y*z:Int):ZMod 7)=2 := by
  dsimp
  obtain ⟨hu,hv⟩ := phase7 j
  obtain ⟨ha,hb,hc,hd⟩ := gate_coordinates 7 j 0 4 0 1 hu hv
  simp only [PX,PY,QX,QY,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_neg,Int.cast_ofNat,ha,hb,hc,hd]
  decide

theorem sharp_kernel (a b c d p L : Int) (n m : Nat)
    (hp : p≠0) (hc : ¬ p ∣ c) (hdet : a*d-b*c=p^n*L) :
    p^(n+m) ∣ a*(p^m*d)+b*(-(p^m*c)) ∧
    p^(n+m) ∣ c*(p^m*d)+d*(-(p^m*c)) ∧
    ¬ p^(m+1) ∣ p^m*c := by
  refine ⟨?_,?_,next_power_not_dvd p c m hp hc⟩
  · refine ⟨L,?_⟩
    rw [pow_add]
    linear_combination p^m*hdet
  · rw [show c*(p^m*d)+d*(-(p^m*c))=0 by ring]
    exact dvd_zero _

theorem recover_coordinate (p L s : Int) (n m : Nat)
    (hp : p≠0) (hc : IsCoprime L p)
    (h : p^(n+m) ∣ p^n*L*s) : p^m ∣ s := by
  obtain ⟨t,ht⟩ := h
  rw [pow_add] at ht
  have H : p^n*(L*s-p^m*t)=0 := by linear_combination ht
  have J := (mul_eq_zero.mp H).resolve_left (pow_ne_zero n hp)
  have hd : p^m ∣ L*s := ⟨t,by omega⟩
  exact (cp_pow_right L p hc m).symm.dvd_of_dvd_mul_left hd

theorem recover_both (a b c d p L s t : Int) (n m : Nat)
    (hp : p≠0) (hc : IsCoprime L p) (hdet : a*d-b*c=p^n*L)
    (h1 : p^(n+m) ∣ a*s+b*t) (h2 : p^(n+m) ∣ c*s+d*t) :
    p^m ∣ s ∧ p^m ∣ t := by
  obtain ⟨e,he⟩ := h1
  obtain ⟨f,hf⟩ := h2
  obtain ⟨H,J⟩ := adjugate_inverse a b c d s t _ _ he hf
  rw [hdet] at H J
  constructor
  · apply recover_coordinate p L s n m hp hc
    exact ⟨d*e-b*f,by linear_combination H⟩
  · apply recover_coordinate p L t n m hp hc
    exact ⟨a*f-c*e,by linear_combination J⟩

#print axioms actual_hessian7
#print axioms sharp_kernel
#print axioms recover_coordinate
#print axioms recover_both


-- Concrete depth and exact linear loss for the actual orbital matrix.
-- The input angles are independent local parameters, not the index.
theorem unit_cp13 (L : Int) (hL : (L:ZMod 13)=3) : IsCoprime L 13 := by
  have H : (13:Int) ∣ L-3 :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub 3 L 13).mp (by simpa using hL.symm)
  obtain ⟨r,hr⟩ := H
  refine ⟨9,-2-9*r,?_⟩
  omega

theorem unit_cp5 (L : Int) (hL : (L:ZMod 5)=4) : IsCoprime L 5 := by
  have H : (5:Int) ∣ L-4 :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub 4 L 5).mp (by simpa using hL.symm)
  obtain ⟨r,hr⟩ := H
  refine ⟨4,-3-4*r,?_⟩
  omega

theorem actual_precision13 (j m : Nat) :
    let n := 4+48*j
    let u := gp (2:Int) (-1) n
    let v := gp (3:Int) 2 n
    let x := PX u.1 u.2 v.1 v.2
    let y := PY u.1 u.2 v.1 v.2
    let z := QX u.1 u.2 v.1 v.2
    let w := QY u.1 u.2 v.1 v.2
    ((13:Int)^n ∣ -x*w-y*z) ∧
    (¬ (13:Int)^(n+1) ∣ -x*w-y*z) ∧
    (∀ s t : Int, (13:Int)^(n+m) ∣ -y*s+w*t →
      (13:Int)^(n+m) ∣ x*s+z*t → (13:Int)^m ∣ s ∧ (13:Int)^m ∣ t) ∧
    (∃ s t : Int, (13:Int)^(n+m) ∣ -y*s+w*t ∧
      (13:Int)^(n+m) ∣ x*s+z*t ∧ ¬ (13:Int)^(m+1) ∣ t) := by
  dsimp
  obtain ⟨hdet,hL,hx⟩ := actual_det13 j
  have hc := unit_cp13 _ hL
  have hunit : ¬ (13:Int) ∣ PX (gp (2:Int) (-1) (4+48*j)).1
      (gp (2:Int) (-1) (4+48*j)).2 (gp (3:Int) 2 (4+48*j)).1
      (gp (3:Int) 2 (4+48*j)).2 := by
    rintro ⟨r,hr⟩
    rw [hr,Int.cast_mul,show ((13:Int):ZMod 13)=0 by decide,zero_mul] at hx
    exact (by decide : (0:ZMod 13)≠12) hx
  have h := exact_depth13 _ (4+48*j) hL
  have he : -(PY (gp (2:Int) (-1) (4+48*j)).1
      (gp (2:Int) (-1) (4+48*j)).2 (gp (3:Int) 2 (4+48*j)).1
      (gp (3:Int) 2 (4+48*j)).2) *
      QX (gp (2:Int) (-1) (4+48*j)).1
      (gp (2:Int) (-1) (4+48*j)).2 (gp (3:Int) 2 (4+48*j)).1
      (gp (3:Int) 2 (4+48*j)).2 -
      QY (gp (2:Int) (-1) (4+48*j)).1
      (gp (2:Int) (-1) (4+48*j)).2 (gp (3:Int) 2 (4+48*j)).1
      (gp (3:Int) 2 (4+48*j)).2 *
      PX (gp (2:Int) (-1) (4+48*j)).1
      (gp (2:Int) (-1) (4+48*j)).2 (gp (3:Int) 2 (4+48*j)).1
      (gp (3:Int) 2 (4+48*j)).2 =
      13^(4+48*j)*(34*L13 (gp (2:Int) (-1) (4+48*j)).1
      (gp (2:Int) (-1) (4+48*j)).2) := by linear_combination hdet
  refine ⟨?_,?_,?_,?_⟩
  · rw [hdet]; exact h.1
  · rw [hdet]; exact h.2
  · intro s t hs ht
    exact recover_both _ _ _ _ 13 _ s t (4+48*j) m (by decide) hc he hs ht
  · obtain ⟨hs,ht,hn⟩ := sharp_kernel _ _ _ _ 13 _ (4+48*j) m (by decide) hunit he
    refine ⟨_,_,hs,ht,?_⟩
    simpa only [dvd_neg] using hn

theorem actual_precision5 (j m : Nat) :
    let n := 4+48*j
    let u := gp (2:Int) (-1) n
    let v := gp (3:Int) 2 n
    let x := PX u.1 u.2 v.1 v.2
    let y := PY u.1 u.2 v.1 v.2
    let z := QX u.1 u.2 v.1 v.2
    let w := QY u.1 u.2 v.1 v.2
    ((5:Int)^n ∣ x*w-y*z) ∧
    (¬ (5:Int)^(n+1) ∣ x*w-y*z) ∧
    (∀ s t : Int, (5:Int)^(n+m) ∣ -y*s-w*t →
      (5:Int)^(n+m) ∣ x*s+z*t → (5:Int)^m ∣ s ∧ (5:Int)^m ∣ t) ∧
    (∃ s t : Int, (5:Int)^(n+m) ∣ -y*s-w*t ∧
      (5:Int)^(n+m) ∣ x*s+z*t ∧ ¬ (5:Int)^(m+1) ∣ t) := by
  dsimp
  obtain ⟨hdet,hL,hx⟩ := actual_det5 j
  have hc := unit_cp5 _ hL
  have hunit : ¬ (5:Int) ∣ PX (gp (2:Int) (-1) (4+48*j)).1
      (gp (2:Int) (-1) (4+48*j)).2 (gp (3:Int) 2 (4+48*j)).1
      (gp (3:Int) 2 (4+48*j)).2 := by
    rintro ⟨r,hr⟩
    rw [hr,Int.cast_mul,show ((5:Int):ZMod 5)=0 by decide,zero_mul] at hx
    exact (by decide : (0:ZMod 5)≠2) hx
  have h := exact_depth5 _ (4+48*j) hL
  let u := gp (2:Int) (-1) (4+48*j)
  let v := gp (3:Int) 2 (4+48*j)
  let x := PX u.1 u.2 v.1 v.2
  let y := PY u.1 u.2 v.1 v.2
  let z := QX u.1 u.2 v.1 v.2
  let w := QY u.1 u.2 v.1 v.2
  change x*w-y*z=5^(4+48*j)*(34*L5 v.1 v.2) at hdet
  have he : (-y)*z-(-w)*x=5^(4+48*j)*(34*L5 v.1 v.2) := by linear_combination hdet
  refine ⟨?_,?_,?_,?_⟩
  · rw [hdet]; exact h.1
  · rw [hdet]; exact h.2
  · intro s t hs ht
    exact recover_both (-y) (-w) x z 5 _ s t (4+48*j) m (by decide) hc he
      (by simpa [sub_eq_add_neg,neg_mul] using hs) ht
  · obtain ⟨hs,ht,hn⟩ := sharp_kernel (-y) (-w) x z 5 _ (4+48*j) m (by decide) hunit he
    refine ⟨5^m*z,-(5^m*x),?_,ht,?_⟩
    · simpa [sub_eq_add_neg,neg_mul] using hs
    · simpa only [dvd_neg] using hn

theorem orbital_grid_cell (k : Nat) (a c l : Int)
    (h1 : l*65^k≤2^(7*k)*a) (h2 : 2^(7*k)*a<(l+1)*65^k)
    (h3 : l*65^k≤2^(7*k)*c) (h4 : 2^(7*k)*c<(l+1)*65^k) : a=c :=
  fixed_grid_cell a c (65^k) (2^(7*k)) l (by positivity) (grid_scale k) h1 h2 h3 h4

theorem no_dyadic_index_target (k m : Nat) (l : Int) (hk : 0<k) :
    (2:Int)^m*(k:Int)≠l*65^k :=
  dyadic_target_impossible k m l hk (target_growth k)

#print axioms unit_cp13
#print axioms unit_cp5
#print axioms actual_precision13
#print axioms actual_precision5
#print axioms orbital_grid_cell
#print axioms no_dyadic_index_target

end DOAMJacobianDyadic
