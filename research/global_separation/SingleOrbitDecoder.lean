import JointJacobianGrid

/-! Single-orbit decoder: use the Gaussian factor and the coefficient
17 to recover the missing readouts at a FIXED index. Not global separation. -/
namespace DOAMSingleOrbit
open DOAMJacobianDyadic DOAMJointGrid
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def aa (c d : Int) := 38*c+d
def bb (c d : Int) := -c-30*d
def cc (c d : Int) := 38*d-c
def dd (c d : Int) := 30*c-d

theorem readout (a b c d : Int) :
    PX a b c d+QX a b c d=aa c d*a+bb c d*b ∧
    PY a b c d-QY a b c d=cc c d*a+dd c d*b := by
  constructor <;> simp only [PX,PY,QX,QY,aa,bb,cc,dd] <;> ring

theorem determinant (c d : Int) :
    aa c d*dd c d-bb c d*cc c d=1139*(c^2+d^2) := by
  unfold aa bb cc dd
  ring

theorem inverse (a b c d s t : Int)
    (hs : s=aa c d*a+bb c d*b)
    (ht : t=cc c d*a+dd c d*b) :
    1139*(c^2+d^2)*a=dd c d*s-bb c d*t ∧
    1139*(c^2+d^2)*b=aa c d*t-cc c d*s := by
  rw [hs,ht]
  unfold aa bb cc dd
  constructor <;> ring

def v (j : Nat) := gp (3:Int) 2 (4+48*j)
def u (j : Nat) := gp (2:Int) (-1) (4+48*j)
def N (j : Nat) : Int := 13^(4+48*j)
def L (j : Nat) : Int := 17*N j

theorem vnorm (j : Nat) : (v j).1^2+(v j).2^2=N j := by
  unfold v N
  have H := gp_norm (3:Int) 2 (4+48*j)
  norm_num at H
  exact H

theorem phase17v (j : Nat) :
    gp (3:ZMod 17) 2 (4+48*j)=(0,1) := by
  rw [gate _ _ (by decide)]
  decide

theorem aunit (j : Nat) : IsCoprime (aa (v j).1 (v j).2) (L j) := by
  have hv13 := (gp_cast 13 3 2 (4+48*j)).trans (phase13 j).2
  have hv17 := (gp_cast 17 3 2 (4+48*j)).trans (phase17v j)
  have hc13 := congrArg Prod.fst hv13
  have hd13 := congrArg Prod.snd hv13
  have hc17 := congrArg Prod.fst hv17
  have hd17 := congrArg Prod.snd hv17
  change ((v j).1:ZMod 13)=11 at hc13
  change ((v j).2:ZMod 13)=3 at hd13
  change ((v j).1:ZMod 17)=0 at hc17
  change ((v j).2:ZMod 17)=1 at hd17
  have h13 : ((aa (v j).1 (v j).2:Int):ZMod 13)=5 := by
    unfold aa
    push_cast
    rw [hc13,hd13]
    decide
  have h17 : ((aa (v j).1 (v j).2:Int):ZMod 17)=1 := by
    unfold aa
    push_cast
    rw [hc17,hd17]
    decide
  have H13 := cp_residue 13 _ 5 (-5) 2 h13 (by decide)
  have H17 := cp_residue 17 _ 1 1 0 h17 (by decide)
  exact H17.mul_right (cp_pow_right _ _ H13 (4+48*j))

theorem growth (k : Nat) : (65:Int)^k≤169^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ,pow_succ]
    have h : 0≤(169:Int)^k := by positivity
    nlinarith only [ih,h]

theorem width (j : Nat) : 78*radius j<L j := by
  have h := growth (24*j)
  have hp : 0<(65:Int)^(24*j) := by positivity
  have hpow : (13:Int)^(4+48*j)=28561*169^(24*j) := by
    rw [show 4+48*j=4+2*(24*j) by omega,pow_add,pow_mul]
    norm_num
  unfold L N radius
  rw [hpow,pow_add]
  norm_num
  nlinarith only [h,hp]

theorem Lpos (j : Nat) : 0<L j := by unfold L N; positivity

theorem actual_inverse (j : Nat) :
    1139*N j*(u j).1=
      dd (v j).1 (v j).2*((orbit j).x+(orbit j).z)-
      bb (v j).1 (v j).2*((orbit j).y-(orbit j).w) ∧
    1139*N j*(u j).2=
      aa (v j).1 (v j).2*((orbit j).y-(orbit j).w)-
      cc (v j).1 (v j).2*((orbit j).x+(orbit j).z) := by
  rw [← vnorm]
  have H := readout (u j).1 (u j).2 (v j).1 (v j).2
  exact inverse _ _ _ _ _ _ H.1 H.2

-- The zero fixes t=y-w from a single modular congruence. Its
-- width is smaller than the modulus even at n=4.
theorem zero_forces_imag (j : Nat) (t : Int)
    (hz : (orbit j).x+(orbit j).z= -(2+24*(j:Int)))
    (ht : -(39*radius j)≤t ∧ t≤39*radius j)
    (hc : L j ∣ aa (v j).1 (v j).2*t+
                 cc (v j).1 (v j).2*(2+24*(j:Int))) :
    t=(orbit j).y-(orbit j).w := by
  have H := (actual_inverse j).2
  rw [hz] at H
  have ha : L j ∣ aa (v j).1 (v j).2*((orbit j).y-(orbit j).w)+
                 cc (v j).1 (v j).2*(2+24*(j:Int)) := by
    refine ⟨67*(u j).2,?_⟩
    unfold L
    linear_combination -H
  obtain ⟨m,hm⟩ := hc
  obtain ⟨q,hq⟩ := ha
  have hd : L j ∣ aa (v j).1 (v j).2*(t-((orbit j).y-(orbit j).w)) :=
    ⟨m-q,by linear_combination hm-hq⟩
  have he := (aunit j).symm.dvd_of_dvd_mul_left hd
  obtain ⟨hn1,hn2⟩ := orbit_norms j
  obtain ⟨_,hy,_,hw⟩ := radius_bounds (orbit j) (radius j) (radius_pos j) hn1 hn2
  have hb : -(39*radius j)≤(orbit j).y-(orbit j).w ∧
      (orbit j).y-(orbit j).w≤39*radius j := by
    constructor <;> linarith [hy.1,hy.2,hw.1,hw.2]
  exact bounded_dvd_eq _ _ _ _ ht hb (Lpos j)
    (by linarith [width j]) he

-- Given a fixed scalar target, any integer candidate for the two
-- coordinates of U^n whose imaginary readout is in the orbit box
-- is UNIQUE. No need to observe either imaginary readout.
theorem zero_forces_coordinates (j : Nat) (a b : Int)
    (hz : (orbit j).x+(orbit j).z= -(2+24*(j:Int)))
    (hs : aa (v j).1 (v j).2*a+bb (v j).1 (v j).2*b=
      -(2+24*(j:Int)))
    (ht : -(39*radius j)≤cc (v j).1 (v j).2*a+dd (v j).1 (v j).2*b ∧
      cc (v j).1 (v j).2*a+dd (v j).1 (v j).2*b≤39*radius j) :
    a=(u j).1 ∧ b=(u j).2 := by
  let t := cc (v j).1 (v j).2*a+dd (v j).1 (v j).2*b
  have H := inverse a b (v j).1 (v j).2 _ _ hs.symm (rfl : t=t)
  rw [vnorm] at H
  have hd : L j ∣ aa (v j).1 (v j).2*t+cc (v j).1 (v j).2*(2+24*(j:Int)) := by
    refine ⟨67*b,?_⟩
    unfold L
    linear_combination -H.2
  have ht' := zero_forces_imag j t hz ht hd
  have G := actual_inverse j
  rw [hz,← ht'] at G
  have hN : 0<1139*N j := by unfold N; positivity
  constructor
  · have E : (1139*N j)*(a-(u j).1)=0 := by linear_combination H.1-G.1
    exact sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left (ne_of_gt hN))
  · have E : (1139*N j)*(b-(u j).2)=0 := by linear_combination H.2-G.2
    exact sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left (ne_of_gt hN))

#print axioms readout
#print axioms determinant
#print axioms inverse
#print axioms vnorm
#print axioms phase17v
#print axioms aunit
#print axioms growth
#print axioms width
#print axioms Lpos
#print axioms actual_inverse
#print axioms zero_forces_imag
#print axioms zero_forces_coordinates

end DOAMSingleOrbit

namespace DOAMSingleOrbit
open DOAMJacobianDyadic DOAMJointGrid
set_option autoImplicit false
set_option maxHeartbeats 2000000

-- A norm and a Gaussian root projection determine a lattice point
-- once the phase modulo 7 is specified. No enumeration is needed.
theorem lattice_norm_unique (M I a b A B : Int)
    (hM : 0<M) (hcop : IsCoprime M 49)
    (hn : a^2+b^2=M) (hm : A^2+B^2=M)
    (hr : M ∣ I^2+1)
    (ha : M ∣ a+I*b) (hA : M ∣ A+I*B)
    (h7a : 7 ∣ a-A) (h7b : 7 ∣ b-B) :
    a=A ∧ b=B := by
  obtain ⟨p,hp⟩ := ha
  obtain ⟨P,hP⟩ := hA
  obtain ⟨h,hh⟩ := hr
  obtain ⟨q,hq⟩ := h7a
  obtain ⟨r,hrr⟩ := h7b
  have hd : M ∣ (a-A)^2+(b-B)^2 := by
    refine ⟨(p-P)*(a-A-I*(b-B))+h*(b-B)^2,?_⟩
    linear_combination (a-A-I*(b-B))*(hp-hP)+(b-B)^2*hh
  have E : (a-A)^2+(b-B)^2=49*(q^2+r^2) := by
    linear_combination (a-A+7*q)*hq+(b-B+7*r)*hrr
  rw [E] at hd
  have hdiv := hcop.dvd_of_dvd_mul_left hd
  have hb : 49*(q^2+r^2)≤4*M := by
    nlinarith only [hn,hm,E,sq_nonneg (a+A),sq_nonneg (b+B)]
  have hs : 0≤q^2+r^2 := by positivity
  have hz : q^2+r^2=0 := by
    apply bounded_dvd_eq (q^2+r^2) 0 (q^2+r^2) M
    · constructor <;> linarith
    · constructor <;> linarith
    · exact hM
    · linarith
    · simpa using hdiv
  have hq0 : q*q=0 := by nlinarith only [hz,sq_nonneg q,sq_nonneg r]
  have hr0 : r*r=0 := by nlinarith only [hz,sq_nonneg q,sq_nonneg r]
  have hqz := (mul_eq_zero.mp hq0).elim id id
  have hrz := (mul_eq_zero.mp hr0).elim id id
  constructor <;> omega

theorem root_eval {R : Type*} [CommRing R] (a b I : R)
    (hr : I^2+1=0) (n : Nat) :
    (gp a b n).1+I*(gp a b n).2=(a+I*b)^n := by
  induction n with
  | zero => simp [gp]
  | succ n ih =>
    simp only [gp,pow_succ,← ih]
    linear_combination -b*(gp a b n).2*hr

def M (j : Nat) : Int := 5^(4+48*j)

theorem unorm (j : Nat) : (u j).1^2+(u j).2^2=M j := by
  unfold u M
  have H := gp_norm (2:Int) (-1) (4+48*j)
  norm_num at H
  exact H

theorem uroot (j : Nat) (I : Int)
    (hr : M j ∣ I^2+1) (hI : (5:Int) ∣ 2-I) :
    M j ∣ (u j).1+I*(u j).2 := by
  let m : Nat := 5^(4+48*j)
  have he : (m:Int)=M j := by unfold m M; push_cast; rfl
  have hcast : ((0:Int):ZMod m)=((I^2+1:Int):ZMod m) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub 0 _ m).2 (by simpa [he] using hr)
  have hroot : (I:ZMod m)^2+1=0 := by simpa using hcast.symm
  obtain ⟨q,hq⟩ := hI
  have hp : M j ∣ (2-I)^(4+48*j) := by
    refine ⟨q^(4+48*j),?_⟩
    rw [hq,mul_pow]
    rfl
  have hcast2 : ((0:Int):ZMod m)=(((2-I)^(4+48*j):Int):ZMod m) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub 0 _ m).2 (by simpa [he] using hp)
  have hh : ((2:ZMod m)-(I:ZMod m))^(4+48*j)=0 := by simpa using hcast2.symm
  have E := root_eval (2:ZMod m) (-1) (I:ZMod m) hroot (4+48*j)
  have G := gp_cast m 2 (-1) (4+48*j)
  push_cast at G
  rw [← G] at E
  have Ez : ((u j).1:ZMod m)+(I:ZMod m)*((u j).2:ZMod m)=0 := by
    simpa [u,sub_eq_add_neg, mul_neg] using E.trans (by simpa [sub_eq_add_neg] using hh)
  have H : ((0:Int):ZMod m)=(((u j).1+I*(u j).2:Int):ZMod m) := by
    push_cast
    simpa using Ez.symm
  simpa [he] using (ZMod.intCast_eq_intCast_iff_dvd_sub 0 _ m).mp H

theorem u_phase7 (j : Nat) :
    ((u j).1:ZMod 7)=0 ∧ ((u j).2:ZMod 7)=4 := by
  have H := (gp_cast 7 2 (-1) (4+48*j)).trans (phase7 j).1
  exact ⟨congrArg Prod.fst H,congrArg Prod.snd H⟩

theorem u_norm_root_phase (j : Nat) (I a b : Int)
    (hr : M j ∣ I^2+1) (hI : (5:Int) ∣ 2-I)
    (hn : a^2+b^2=M j) (ha : M j ∣ a+I*b)
    (h7a : (a:ZMod 7)=0) (h7b : (b:ZMod 7)=4) :
    a=(u j).1 ∧ b=(u j).2 := by
  obtain ⟨A,B⟩ := u_phase7 j
  have ha7 : (7:Int) ∣ a-(u j).1 :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 7).mp (A.trans h7a.symm)
  have hb7 : (7:Int) ∣ b-(u j).2 :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 7).mp (B.trans h7b.symm)
  have hcop : IsCoprime (M j) 49 :=
    (cp_pow_right 49 5 (show IsCoprime (49:Int) 5 from ⟨-1,10,by decide⟩) (4+48*j)).symm
  exact lattice_norm_unique _ _ _ _ _ _ (by unfold M; positivity) hcop
    hn (unorm j) hr ha (uroot j I hr hI) ha7 hb7

-- Exact alternative zero test: once V^n and an appropriate root I
-- are available, U^n need not be evaluated to test the candidate.
theorem zero_iff_one_orbit (j : Nat) (I : Int)
    (hr : M j ∣ I^2+1) (hI : (5:Int) ∣ 2-I) :
    (orbit j).x+(orbit j).z= -(2+24*(j:Int)) ↔
    ∃ a b : Int, a^2+b^2=M j ∧ M j ∣ a+I*b ∧
      (a:ZMod 7)=0 ∧ (b:ZMod 7)=4 ∧
      aa (v j).1 (v j).2*a+bb (v j).1 (v j).2*b= -(2+24*(j:Int)) := by
  have H := (readout (u j).1 (u j).2 (v j).1 (v j).2).1
  change (orbit j).x+(orbit j).z=_ at H
  constructor
  · intro hz
    obtain ⟨A,B⟩ := u_phase7 j
    exact ⟨_,_,unorm j,uroot j I hr hI,A,B,H.symm.trans hz⟩
  · rintro ⟨a,b,hn,ha,A,B,hs⟩
    obtain ⟨h1,h2⟩ := u_norm_root_phase j I a b hr hI hn ha A B
    rw [h1,h2] at hs
    exact H.trans hs

#print axioms lattice_norm_unique
#print axioms root_eval
#print axioms unorm
#print axioms uroot
#print axioms u_phase7
#print axioms u_norm_root_phase
#print axioms zero_iff_one_orbit

end DOAMSingleOrbit

namespace DOAMSingleOrbit
open DOAMJacobianDyadic DOAMJointGrid
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem ac_norm (c d : Int) :
    (aa c d)^2+(cc c d)^2=1445*(c^2+d^2) := by
  unfold aa cc
  ring

-- The ratio C/A is the fixed branch of sqrt(-1), even though
-- A and C themselves depend on the orbit. No V^n is needed
-- to calculate the residue of the imaginary coordinate.
theorem root_ratio (j : Nat) (J : Int)
    (hr : L j ∣ J^2+1)
    (h13 : (J:ZMod 13)=5) (h17 : (J:ZMod 17)=4) :
    L j ∣ aa (v j).1 (v j).2*J-cc (v j).1 (v j).2 := by
  let A := aa (v j).1 (v j).2
  let C := cc (v j).1 (v j).2
  have hv13 := (gp_cast 13 3 2 (4+48*j)).trans (phase13 j).2
  have hv17 := (gp_cast 17 3 2 (4+48*j)).trans (phase17v j)
  have hc13 := congrArg Prod.fst hv13
  have hd13 := congrArg Prod.snd hv13
  have hc17 := congrArg Prod.fst hv17
  have hd17 := congrArg Prod.snd hv17
  change ((v j).1:ZMod 13)=11 at hc13
  change ((v j).2:ZMod 13)=3 at hd13
  change ((v j).1:ZMod 17)=0 at hc17
  change ((v j).2:ZMod 17)=1 at hd17
  have r13 : ((A*J+C:Int):ZMod 13)=11 := by
    unfold A C aa cc
    push_cast
    rw [hc13,hd13,h13]
    decide
  have r17 : ((A*J+C:Int):ZMod 17)=8 := by
    unfold A C aa cc
    push_cast
    rw [hc17,hd17,h17]
    decide
  have H13 := cp_residue 13 _ 11 6 (-5) r13 (by decide)
  have H17 := cp_residue 17 _ 8 (-2) 1 r17 (by decide)
  have hu : IsCoprime (A*J+C) (L j) :=
    H17.mul_right (cp_pow_right _ _ H13 (4+48*j))
  have H : A^2+C^2=85*L j := by
    unfold A C
    rw [ac_norm,vnorm]
    unfold L
    ring
  obtain ⟨q,hq⟩ := hr
  have hd : L j ∣ (A*J+C)*(A*J-C) := by
    refine ⟨A^2*q-85,?_⟩
    linear_combination A^2*hq-H
  exact hu.symm.dvd_of_dvd_mul_left hd

theorem zero_root_congruence (j : Nat) (J : Int)
    (hr : L j ∣ J^2+1)
    (h13 : (J:ZMod 13)=5) (h17 : (J:ZMod 17)=4)
    (hz : (orbit j).x+(orbit j).z= -(2+24*(j:Int))) :
    L j ∣ (orbit j).y-(orbit j).w+J*(2+24*(j:Int)) := by
  have H := (actual_inverse j).2
  rw [hz] at H
  obtain ⟨q,hq⟩ := root_ratio j J hr h13 h17
  have hd : L j ∣ aa (v j).1 (v j).2*
      ((orbit j).y-(orbit j).w+J*(2+24*(j:Int))) := by
    refine ⟨67*(u j).2+q*(2+24*(j:Int)),?_⟩
    unfold L at hq ⊢
    linear_combination -H+(2+24*(j:Int))*hq
  exact (aunit j).symm.dvd_of_dvd_mul_left hd

theorem zero_forces_root_candidate (j : Nat) (J t : Int)
    (hr : L j ∣ J^2+1)
    (h13 : (J:ZMod 13)=5) (h17 : (J:ZMod 17)=4)
    (hz : (orbit j).x+(orbit j).z= -(2+24*(j:Int)))
    (ht : -(39*radius j)≤t ∧ t≤39*radius j)
    (hc : L j ∣ t+J*(2+24*(j:Int))) :
    t=(orbit j).y-(orbit j).w := by
  obtain ⟨a,ha⟩ := hc
  obtain ⟨b,hb⟩ := root_ratio j J hr h13 h17
  apply zero_forces_imag j t hz ht
  refine ⟨aa (v j).1 (v j).2*a-b*(2+24*(j:Int)),?_⟩
  linear_combination aa (v j).1 (v j).2*ha-(2+24*(j:Int))*hb

#print axioms ac_norm
#print axioms root_ratio
#print axioms zero_root_congruence
#print axioms zero_forces_root_candidate

end DOAMSingleOrbit
