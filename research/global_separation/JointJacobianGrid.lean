import JacobianDyadic

/-! Common-angle stacked reconstruction. Both sums must be observed.
The scalar zero alone does not provide both imaginary observations. -/
namespace DOAMJointGrid
open DOAMJacobianDyadic
set_option autoImplicit false
set_option maxHeartbeats 2000000

structure Frame where
  x : Int
  y : Int
  z : Int
  w : Int

def orbit (j : Nat) : Frame :=
  let u := gp (2:Int) (-1) (4+48*j)
  let v := gp (3:Int) 2 (4+48*j)
  ⟨PX u.1 u.2 v.1 v.2,PY u.1 u.2 v.1 v.2,
   QX u.1 u.2 v.1 v.2,QY u.1 u.2 v.1 v.2⟩

def modulus (a b c : Nat) : Int := 5^a*7^b*13^c

theorem cp_residue (p : Nat) (v r A B : Int)
    (h : (v:ZMod p)=(r:ZMod p))
    (hbez : A*r+B*(p:Int)=1) : IsCoprime v (p:Int) := by
  have hd : (p:Int) ∣ v-r :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub r v p).mp h.symm
  obtain ⟨t,ht⟩ := hd
  refine ⟨A,B-A*t,?_⟩
  have e : v=r+(p:Int)*t := by omega
  rw [e]
  linear_combination hbez

theorem cp_modulus (v : Int) (a b c : Nat)
    (h5 : IsCoprime v 5) (h7 : IsCoprime v 7)
    (h13 : IsCoprime v 13) : IsCoprime v (modulus a b c) :=
  ( (cp_pow_right v 5 h5 a).mul_right (cp_pow_right v 7 h7 b)
    ).mul_right (cp_pow_right v 13 h13 c)

theorem cp_two (a b c : Nat) : IsCoprime (2:Int) (modulus a b c) := by
  apply cp_modulus
  · exact ⟨-2,1,by decide⟩
  · exact ⟨-3,1,by decide⟩
  · exact ⟨-6,1,by decide⟩

theorem residue_frame5 (j : Nat) :
    ((orbit j).x:ZMod 5)=2 ∧ ((orbit j).y:ZMod 5)=4 ∧
    ((orbit j).z:ZMod 5)=1 ∧ ((orbit j).w:ZMod 5)=2 := by
  obtain ⟨hu,hv⟩ := phase5 j
  obtain ⟨ha,hb,hc,hd⟩ := gate_coordinates 5 j 3 1 1 0 hu hv
  simp only [orbit,PX,PY,QX,QY,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,ha,hb,hc,hd]
  decide

theorem residue_frame7 (j : Nat) :
    ((orbit j).x:ZMod 7)=4 ∧ ((orbit j).y:ZMod 7)=0 ∧
    ((orbit j).z:ZMod 7)=2 ∧ ((orbit j).w:ZMod 7)=4 := by
  obtain ⟨hu,hv⟩ := phase7 j
  obtain ⟨ha,hb,hc,hd⟩ := gate_coordinates 7 j 0 4 0 1 hu hv
  simp only [orbit,PX,PY,QX,QY,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,ha,hb,hc,hd]
  decide

theorem residue_frame13 (j : Nat) :
    ((orbit j).x:ZMod 13)=12 ∧ ((orbit j).y:ZMod 13)=8 ∧
    ((orbit j).z:ZMod 13)=11 ∧ ((orbit j).w:ZMod 13)=10 := by
  obtain ⟨hu,hv⟩ := phase13 j
  obtain ⟨ha,hb,hc,hd⟩ := gate_coordinates 13 j 6 2 11 3 hu hv
  simp only [orbit,PX,PY,QX,QY,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,ha,hb,hc,hd]
  decide

theorem orbital_units (j a b c : Nat) :
    IsCoprime (orbit j).x (modulus a b c) ∧
    IsCoprime (orbit j).z (modulus a b c) ∧
    IsCoprime ((orbit j).x+(orbit j).z) (modulus a b c) := by
  obtain ⟨x5,y5,z5,w5⟩ := residue_frame5 j
  obtain ⟨x7,y7,z7,w7⟩ := residue_frame7 j
  obtain ⟨x13,y13,z13,w13⟩ := residue_frame13 j
  constructor
  · apply cp_modulus
    · exact cp_residue 5 _ 2 (-2) 1 x5 (by decide)
    · exact cp_residue 7 _ 4 2 (-1) x7 (by decide)
    · exact cp_residue 13 _ 12 (-1) 1 x13 (by decide)
  constructor
  · apply cp_modulus
    · exact cp_residue 5 _ 1 1 0 z5 (by decide)
    · exact cp_residue 7 _ 2 4 (-1) z7 (by decide)
    · exact cp_residue 13 _ 11 6 (-5) z13 (by decide)
  · apply cp_modulus
    · apply cp_residue 5 _ 3 2 (-1) _ (by decide)
      push_cast
      rw [x5,z5]
      decide
    · apply cp_residue 7 _ 6 (-1) 1 _ (by decide)
      push_cast
      rw [x7,z7]
      decide
    · apply cp_residue 13 _ 10 4 (-3) _ (by decide)
      push_cast
      rw [x13,z13]
      decide

-- Same angle of Q in both maps. The conjugate angle reverses.
-- Common real row (-y,-w), imaginary rows (x,z),(x,-z).
theorem stacked_inverse (x z M s t : Int)
    (h2 : IsCoprime M 2) (hx : IsCoprime M x)
    (hz : IsCoprime M z)
    (hp : M ∣ x*s+z*t) (hm : M ∣ x*s-z*t) :
    M ∣ s ∧ M ∣ t := by
  obtain ⟨a,ha⟩ := hp
  obtain ⟨b,hb⟩ := hm
  have hs : M ∣ 2*(x*s) := ⟨a+b,by linear_combination ha+hb⟩
  have ht : M ∣ 2*(z*t) := ⟨a-b,by linear_combination ha-hb⟩
  exact ⟨hx.dvd_of_dvd_mul_left (h2.dvd_of_dvd_mul_left hs),
    hz.dvd_of_dvd_mul_left (h2.dvd_of_dvd_mul_left ht)⟩

theorem actual_stacked_inverse (j a b c : Nat) (s t : Int)
    (hp : modulus a b c ∣ (orbit j).x*s+(orbit j).z*t)
    (hm : modulus a b c ∣ (orbit j).x*s-(orbit j).z*t) :
    modulus a b c ∣ s ∧ modulus a b c ∣ t := by
  obtain ⟨hx,hz,_⟩ := orbital_units j a b c
  exact stacked_inverse _ _ _ _ _ (cp_two a b c).symm hx.symm hz.symm hp hm

-- Exact finite differences, not a local linear approximation.
theorem sum_difference_recovery (y w Y W M : Int)
    (h2 : IsCoprime M 2)
    (hp : M ∣ y+w-(Y+W)) (hm : M ∣ y-w-(Y-W)) :
    M ∣ y-Y ∧ M ∣ w-W := by
  obtain ⟨a,ha⟩ := hp
  obtain ⟨b,hb⟩ := hm
  exact ⟨h2.dvd_of_dvd_mul_left ⟨a+b,by linear_combination ha+hb⟩,
    h2.dvd_of_dvd_mul_left ⟨a-b,by linear_combination ha-hb⟩⟩

theorem finite_inverse (P Q : Frame) (M : Int)
    (h2 : IsCoprime M 2) (hs : IsCoprime M (P.x+P.z))
    (hn1 : P.x^2+P.y^2=Q.x^2+Q.y^2)
    (hn2 : P.z^2+P.w^2=Q.z^2+Q.w^2)
    (hR : M ∣ P.x+P.z-(Q.x+Q.z))
    (hI : M ∣ P.y+P.w-(Q.y+Q.w))
    (hJ : M ∣ P.y-P.w-(Q.y-Q.w)) :
    M ∣ P.x-Q.x ∧ M ∣ P.y-Q.y ∧ M ∣ P.z-Q.z ∧ M ∣ P.w-Q.w := by
  obtain ⟨hy,hw⟩ := sum_difference_recovery _ _ _ _ M h2 hI hJ
  obtain ⟨r,hr⟩ := hR
  obtain ⟨v,hv⟩ := hy
  obtain ⟨w,hw'⟩ := hw
  have hd : M ∣ (P.x+P.z)*(P.x-P.z-(Q.x-Q.z)) := by
    refine ⟨-v*(P.y+Q.y)+w*(P.w+Q.w)-r*(Q.x-Q.z),?_⟩
    linear_combination hn1-hn2-(P.y+Q.y)*hv+(P.w+Q.w)*hw'-(Q.x-Q.z)*hr
  have he := hs.dvd_of_dvd_mul_left hd
  obtain ⟨t,ht⟩ := he
  refine ⟨h2.dvd_of_dvd_mul_left ⟨r+t,by linear_combination hr+ht⟩,
    ⟨v,hv⟩,h2.dvd_of_dvd_mul_left ⟨r-t,by linear_combination hr-ht⟩,⟨w,hw'⟩⟩

theorem actual_finite_inverse (j a b c : Nat) (Q : Frame)
    (hn1 : (orbit j).x^2+(orbit j).y^2=Q.x^2+Q.y^2)
    (hn2 : (orbit j).z^2+(orbit j).w^2=Q.z^2+Q.w^2)
    (hR : modulus a b c ∣ (orbit j).x+(orbit j).z-(Q.x+Q.z))
    (hI : modulus a b c ∣ (orbit j).y+(orbit j).w-(Q.y+Q.w))
    (hJ : modulus a b c ∣ (orbit j).y-(orbit j).w-(Q.y-Q.w)) :
    modulus a b c ∣ (orbit j).x-Q.x ∧ modulus a b c ∣ (orbit j).y-Q.y ∧
    modulus a b c ∣ (orbit j).z-Q.z ∧ modulus a b c ∣ (orbit j).w-Q.w :=
  finite_inverse _ _ _ (cp_two a b c).symm (orbital_units j a b c).2.2.symm
    hn1 hn2 hR hI hJ

-- Combine a common residue mod M and a dyadic (or any rational)
-- cell of width 1/q for coordinates normalized by R.
theorem modular_grid_cell (a b R q l M : Int)
    (hR : 0<R) (hq : 0<q) (hM : 0<M) (hsize : R≤q*M)
    (hmod : M ∣ a-b)
    (ha1 : l*R≤q*a) (ha2 : q*a<(l+1)*R)
    (hb1 : l*R≤q*b) (hb2 : q*b<(l+1)*R) : a=b := by
  obtain ⟨r,hr⟩ := hmod
  have hi : q*(a-b)<R := by nlinarith only [ha2,hb1]
  have hj : q*(b-a)<R := by nlinarith only [hb2,ha1]
  by_contra hn
  have hr0 : r≠0 := by intro h; rw [h] at hr; omega
  rcases lt_or_gt_of_ne hr0 with ht|ht
  · have H : 1≤ -r := by omega
    have H' := mul_le_mul_of_nonneg_left H (mul_pos hq hM).le
    nlinarith only [H',hj,hsize,show q*(b-a)=q*M*(-r) by linear_combination -q*hr]
  · have H : 1≤r := by omega
    have H' := mul_le_mul_of_nonneg_left H (mul_pos hq hM).le
    nlinarith only [H',hi,hsize,show q*(a-b)=q*M*r by linear_combination q*hr]

-- Scalar zero alone has a kernel even with all three primes.
theorem scalar_kernel (y w : Int) : -y*w-w*(-y)=0 := by ring

#print axioms cp_residue
#print axioms cp_modulus
#print axioms cp_two
#print axioms residue_frame5
#print axioms residue_frame7
#print axioms residue_frame13
#print axioms orbital_units
#print axioms stacked_inverse
#print axioms actual_stacked_inverse
#print axioms sum_difference_recovery
#print axioms finite_inverse
#print axioms actual_finite_inverse
#print axioms modular_grid_cell
#print axioms scalar_kernel

-- Every coordinate is bounded by the exact orbital norm radius.
theorem norm_readout13 (a b c d : Int) :
    (PX a b c d)^2+(PY a b c d)^2=1156*((a^2+b^2)*(c^2+d^2)) := by
  unfold PX PY
  ring

theorem norm_readout5 (a b c d : Int) :
    (QX a b c d)^2+(QY a b c d)^2=17*((a^2+b^2)*(c^2+d^2)) := by
  unfold QX QY
  ring

def radius (j : Nat) : Int := 65^(2+24*j)

theorem radius_pos (j : Nat) : 0<radius j := by unfold radius; positivity

theorem radius_square (j : Nat) :
    (5:Int)^(4+48*j)*13^(4+48*j)=(radius j)^2 := by
  unfold radius
  calc
    (5:Int)^(4+48*j)*13^(4+48*j) = (65:Int)^(4+48*j) := by rw [← mul_pow]; norm_num
    _ = ((65:Int)^(2+24*j))^2 := by rw [← pow_mul, show (2+24*j)*2=4+48*j by omega]

theorem orbit_norms (j : Nat) :
    (orbit j).x^2+(orbit j).y^2=1156*(radius j)^2 ∧
    (orbit j).z^2+(orbit j).w^2=17*(radius j)^2 := by
  have H := gp_norm (2:Int) (-1) (4+48*j)
  have J := gp_norm (3:Int) 2 (4+48*j)
  norm_num at H J
  constructor
  · change (PX _ _ _ _)^2+(PY _ _ _ _)^2=_
    rw [norm_readout13,H,J,radius_square]
  · change (QX _ _ _ _)^2+(QY _ _ _ _)^2=_
    rw [norm_readout5,H,J,radius_square]

theorem coord_bound (x y R K : Int) (hR : 0<R) (hK : 0≤K)
    (h : x^2+y^2≤(K*R)^2) : -(K*R)≤x ∧ x≤K*R := by
  have hKR : 0≤K*R := mul_nonneg hK hR.le
  constructor
  · by_contra hn
    have H : 0<(-x-K*R)*(-x+K*R) := mul_pos (by linarith) (by linarith)
    nlinarith only [H,h,sq_nonneg y]
  · by_contra hn
    have H : 0<(x-K*R)*(x+K*R) := mul_pos (by linarith) (by linarith)
    nlinarith only [H,h,sq_nonneg y]

theorem radius_bounds (P : Frame) (R : Int) (hR : 0<R)
    (hn1 : P.x^2+P.y^2=1156*R^2)
    (hn2 : P.z^2+P.w^2=17*R^2) :
    (-(34*R)≤P.x ∧ P.x≤34*R) ∧
    (-(34*R)≤P.y ∧ P.y≤34*R) ∧
    (-(5*R)≤P.z ∧ P.z≤5*R) ∧
    (-(5*R)≤P.w ∧ P.w≤5*R) := by
  refine ⟨coord_bound P.x P.y R 34 hR (by decide) (by nlinarith only [hn1]),
    coord_bound P.y P.x R 34 hR (by decide) (by nlinarith only [hn1]),
    coord_bound P.z P.w R 5 hR (by decide) (by nlinarith only [hn2,sq_nonneg R]),
    coord_bound P.w P.z R 5 hR (by decide) (by nlinarith only [hn2,sq_nonneg R])⟩

theorem bounded_dvd_eq (a b B M : Int)
    (ha : -B≤a ∧ a≤B) (hb : -B≤b ∧ b≤B)
    (hM : 0<M) (hsize : 2*B<M) (hd : M ∣ a-b) : a=b := by
  obtain ⟨t,ht⟩ := hd
  by_contra hn
  have ht0 : t≠0 := by intro h; rw [h] at ht; omega
  rcases lt_or_gt_of_ne ht0 with h|h
  · have H := mul_le_mul_of_nonneg_left (show t≤ -1 by omega) hM.le
    linarith [ha.1,hb.2]
  · have H := mul_le_mul_of_nonneg_left (show 1≤t by omega) hM.le
    linarith [ha.2,hb.1]

def halfModulus (j : Nat) : Int := modulus (2+24*j) 3 (2+24*j)

theorem halfModulus_eq (j : Nat) : halfModulus j=343*radius j := by
  unfold halfModulus modulus radius
  rw [show (7:Int)^3=343 by decide]
  rw [show (65:Int)^(2+24*j)=(5:Int)^(2+24*j)*13^(2+24*j) by rw [← mul_pow]; norm_num]
  ring

-- Unique whole frame from two complex observations at only half the
-- former 5/13 contact depth, plus a fixed factor 7^3.
theorem unique_frame (j : Nat) (Q : Frame)
    (hn1 : Q.x^2+Q.y^2=1156*(radius j)^2)
    (hn2 : Q.z^2+Q.w^2=17*(radius j)^2)
    (hR : halfModulus j ∣ (orbit j).x+(orbit j).z-(Q.x+Q.z))
    (hI : halfModulus j ∣ (orbit j).y+(orbit j).w-(Q.y+Q.w))
    (hJ : halfModulus j ∣ (orbit j).y-(orbit j).w-(Q.y-Q.w)) :
    (orbit j).x=Q.x ∧ (orbit j).y=Q.y ∧ (orbit j).z=Q.z ∧ (orbit j).w=Q.w := by
  have hpos := radius_pos j
  obtain ⟨hp1,hp2⟩ := orbit_norms j
  obtain ⟨hx,hy,hz,hw⟩ := actual_finite_inverse j (2+24*j) 3 (2+24*j) Q
    (hp1.trans hn1.symm) (hp2.trans hn2.symm) hR hI hJ
  obtain ⟨Bx,By,Bz,Bw⟩ := radius_bounds (orbit j) (radius j) hpos hp1 hp2
  obtain ⟨Cx,Cy,Cz,Cw⟩ := radius_bounds Q (radius j) hpos hn1 hn2
  have hM : 0<halfModulus j := by rw [halfModulus_eq]; positivity
  have h34 : 2*(34*radius j)<halfModulus j := by rw [halfModulus_eq]; linarith
  have h5 : 2*(5*radius j)<halfModulus j := by rw [halfModulus_eq]; linarith
  exact ⟨bounded_dvd_eq _ _ _ _ Bx Cx hM h34 hx,
    bounded_dvd_eq _ _ _ _ By Cy hM h34 hy,
    bounded_dvd_eq _ _ _ _ Bz Cz hM h5 hz,
    bounded_dvd_eq _ _ _ _ Bw Cw hM h5 hw⟩

-- Exact finite index test on the scalar, with the same modulus.
-- This is NOT a uniform non-divisibility theorem.
theorem scalar_exact_test (j : Nat) :
    (orbit j).x+(orbit j).z= -(2+24*(j:Int)) ↔
    halfModulus j ∣ (orbit j).x+(orbit j).z+(2+24*(j:Int)) := by
  constructor
  · intro h
    rw [h,neg_add_cancel]
    exact dvd_zero _
  · intro hd
    have hpos := radius_pos j
    obtain ⟨hp1,hp2⟩ := orbit_norms j
    obtain ⟨Bx,_,Bz,_⟩ := radius_bounds (orbit j) (radius j) hpos hp1 hp2
    have hK := target_growth (2+24*j)
    push_cast at hK
    change 2+24*(j:Int)<radius j at hK
    have hM : 0<halfModulus j := by rw [halfModulus_eq]; positivity
    have h39 : 2*(39*radius j)<halfModulus j := by rw [halfModulus_eq]; linarith
    have h1 : -(39*radius j)≤(orbit j).x+(orbit j).z ∧
        (orbit j).x+(orbit j).z≤39*radius j := by constructor <;> linarith [Bx.1,Bx.2,Bz.1,Bz.2]
    have h2 : -(39*radius j)≤ -(2+24*(j:Int)) ∧ -(2+24*(j:Int))≤39*radius j := by
      have hnon : 0≤(j:Int) := by positivity
      constructor <;> linarith
    exact bounded_dvd_eq _ _ _ _ h1 h2 hM h39 (by simpa only [sub_neg_eq_add] using hd)

#print axioms norm_readout13
#print axioms norm_readout5
#print axioms radius_pos
#print axioms radius_square
#print axioms orbit_norms
#print axioms coord_bound
#print axioms radius_bounds
#print axioms bounded_dvd_eq
#print axioms halfModulus_eq
#print axioms unique_frame
#print axioms scalar_exact_test

end DOAMJointGrid
