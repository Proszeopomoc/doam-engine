import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Exact intersection geometry for the weighted circles. No assumption
that a hypothetical zero is a tangency or forces a second lattice point. -/
namespace DOAMCircleContact

theorem radial_mod7 (j : Nat) :
    (65 : ZMod 7)^(4+48*j)=2 := by
  rw [pow_add,pow_mul,show (65:ZMod 7)^48=1 by decide,one_pow,mul_one]
  decide

theorem non_tangent (j : Nat) (x y z w : Int)
    (hp : x^2+y^2=1156*65^(4+48*j))
    (hq : z^2+w^2=17*65^(4+48*j)) :
    x*w-y*z ≠ 0 := by
  intro hz
  have H : (x*z+y*w)^2+(x*w-y*z)^2=(x^2+y^2)*(z^2+w^2) := by ring
  rw [hz,hp,hq] at H
  have E := congrArg (fun v : Int => (v : ZMod 7)) H
  push_cast at E
  rw [radial_mod7] at E
  norm_num at E
  have hs : ∀ a : ZMod 7, a^2 ≠ 5 := by decide
  apply hs ((x:ZMod 7)*(z:ZMod 7)+(y:ZMod 7)*(w:ZMod 7))
  exact E

theorem second_point_projection (M N q s t x y u v : Int)
    (hN : N ≠ 0)
    (hW : s^2+t^2=N*q)
    (hp : x^2+y^2=1156*M*N)
    (hq : (s-x)^2+(t-y)^2=17*M*N)
    (hu : u^2+v^2=1156*M*N)
    (hv : (s-u)^2+(t-v)^2=17*M*N)
    (hne : x ≠ u ∨ y ≠ v) :
    q*(x+u-s)=1139*M*s := by
  have e1 : 2*(s*x+t*y)=s^2+t^2+1139*M*N := by
    linear_combination hp-hq
  have e2 : 2*(s*u+t*v)=s^2+t^2+1139*M*N := by
    linear_combination hu-hv
  have e3 : s*(x-u)+t*(y-v)=0 := by
    linarith only [e1,e2]
  have e4 : (x+u)*(x-u)+(y+v)*(y-v)=0 := by
    linear_combination hp-hu
  have e5 : (s*(y+v)-t*(x+u))*(x-u)=0 := by
    linear_combination (y+v)*e3-t*e4
  have e6 : (s*(y+v)-t*(x+u))*(y-v)=0 := by
    linear_combination s*e4-(x+u)*e3
  have eD : s*(y+v)-t*(x+u)=0 := by
    rcases hne with hx|hy
    · exact (mul_eq_zero.mp e5).resolve_right (sub_ne_zero.mpr hx)
    · exact (mul_eq_zero.mp e6).resolve_right (sub_ne_zero.mpr hy)
  have eS : s*(x+u)+t*(y+v)=s^2+t^2+1139*M*N := by
    linarith only [e1,e2]
  have eP : (s^2+t^2)*(x+u-s)=1139*M*N*s := by
    linear_combination s*eS-t*eD
  rw [hW] at eP
  have eC : N*(q*(x+u-s)-1139*M*s)=0 := by
    linear_combination eP
  exact sub_eq_zero.mp ((mul_eq_zero.mp eC).resolve_left hN)

theorem second_point_dvd (M q s z : Int)
    (hbez : ∃ a b : Int, a*q+b*M=1)
    (he : q*z=1139*M*s) :
    q ∣ 1139*s := by
  obtain ⟨a,b,hab⟩ := hbez
  refine ⟨1139*s*a+b*z,?_⟩
  calc
    1139*s=(a*q+b*M)*(1139*s) := by rw [hab]; ring
    _=q*(1139*s*a+b*z) := by linear_combination -b*he

theorem unique_integer_point (M N q s t x y u v : Int)
    (hN : N ≠ 0) (hs : s ≠ 0)
    (hW : s^2+t^2=N*q)
    (hp : x^2+y^2=1156*M*N)
    (hq : (s-x)^2+(t-y)^2=17*M*N)
    (hu : u^2+v^2=1156*M*N)
    (hv : (s-u)^2+(t-v)^2=17*M*N)
    (hbez : ∃ a b : Int, a*q+b*M=1)
    (hsize : (1139*s).natAbs < q.natAbs) :
    x=u ∧ y=v := by
  by_contra h
  have hn : x ≠ u ∨ y ≠ v := by
    by_cases hx : x=u
    · exact Or.inr (fun hy => h ⟨hx,hy⟩)
    · exact Or.inl hx
  have he := second_point_projection M N q s t x y u v hN hW hp hq hu hv hn
  have hd := second_point_dvd M q s (x+u-s) hbez he
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hsize
  omega

theorem norm_margin (a b : Int) :
    841*(a^2+b^2) ≤ (38*a-b)^2+(30*b-a)^2 := by
  nlinarith [sq_nonneg (2*a-b),sq_nonneg a,sq_nonneg b]

theorem norm_bez_five (a b : Int)
    (ha : ∃ x : Int, a=3+5*x)
    (hb : ∃ y : Int, b=1+5*y) :
    ∃ r t : Int, r*((38*a-b)^2+(30*b-a)^2)+t*5=1 := by
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  let v := 2699+8534*x+1394*y+7225*x^2+4505*y^2-680*x*y
  refine ⟨2,-(2*v+1),?_⟩
  dsimp [v]
  ring

theorem bez_power (q : Int) (n : Nat)
    (h : ∃ a b : Int, a*q+b*5=1) :
    ∃ a b : Int, a*q+b*5^n=1 := by
  induction n with
  | zero => exact ⟨0,1,by ring⟩
  | succ n ih =>
    obtain ⟨a,b,ha⟩ := h
    obtain ⟨c,d,hc⟩ := ih
    refine ⟨a*c*q+a*d*5^n+b*5*c,b*d,?_⟩
    rw [pow_succ]
    calc
      _=(a*q+b*5)*(c*q+d*5^n) := by ring
      _=1 := by rw [ha,hc]; ring

theorem five_growth (n : Nat) : (n:Int)+1 ≤ 5^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    push_cast
    omega

-- On n=2*k the cofactor size already exceeds 1139*k.
-- The exact Gaussian power norms and phase residues instantiate this.
theorem gate_unique_point (k : Nat) (hk : 0<k)
    (a b t x y u v : Int)
    (hn : a^2+b^2=5^(2*k))
    (ha : ∃ r : Int, a=3+5*r)
    (hb : ∃ r : Int, b=1+5*r)
    (hw : (-(k:Int))^2+t^2=13^(2*k)*((38*a-b)^2+(30*b-a)^2))
    (hp : x^2+y^2=1156*5^(2*k)*13^(2*k))
    (hq : (-(k:Int)-x)^2+(t-y)^2=17*5^(2*k)*13^(2*k))
    (hu : u^2+v^2=1156*5^(2*k)*13^(2*k))
    (hv : (-(k:Int)-u)^2+(t-v)^2=17*5^(2*k)*13^(2*k)) :
    x=u ∧ y=v := by
  let q := (38*a-b)^2+(30*b-a)^2
  have hq0 : 841*5^(2*k)≤q := by
    simpa [q,hn] using norm_margin a b
  have hpow := five_growth (2*k)
  have hlarge : 1139*(k:Int)<q := by
    push_cast at hpow
    linarith only [hq0,hpow,show 0≤(k:Int) by positivity]
  apply unique_integer_point (5^(2*k)) (13^(2*k)) q (-(k:Int)) t x y u v
  · positivity
  · omega
  · exact hw
  · exact hp
  · exact hq
  · exact hu
  · exact hv
  · exact bez_power q (2*k) (norm_bez_five a b ha hb)
  · have hqpos : 0≤q := by linarith
    have hpos : 0 ≤ 1139*(k:Int) := by positivity
    have H : ((1139*(-(k:Int))).natAbs:Int)=1139*(k:Int) := by
      rw [show 1139*(-(k:Int))=-(1139*(k:Int)) by ring,Int.natAbs_neg,Int.natAbs_of_nonneg hpos]
    have J : (q.natAbs:Int)=q := Int.natAbs_of_nonneg hqpos
    have K : ((1139*(-(k:Int))).natAbs:Int)<(q.natAbs:Int) := by rw [H,J]; exact hlarge
    exact_mod_cast K

#print axioms radial_mod7
#print axioms non_tangent
#print axioms second_point_projection
#print axioms second_point_dvd
#print axioms unique_integer_point
#print axioms norm_margin
#print axioms norm_bez_five
#print axioms bez_power
#print axioms five_growth
#print axioms gate_unique_point

-- Exact coordinate recurrence of (2-i)^n.
def uCoord : Nat → Int × Int
  | 0 => (1,0)
  | n+1 =>
    let p := uCoord n
    (2*p.1+p.2,2*p.2-p.1)

def uResidue : Nat → ZMod 5 × ZMod 5
  | 0 => (1,0)
  | n+1 =>
    let p := uResidue n
    (2*p.1+p.2,2*p.2-p.1)

theorem u_coord_norm (n : Nat) :
    (uCoord n).1^2+(uCoord n).2^2=5^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [uCoord, pow_succ (5:Int) n]
    linear_combination 5*ih

theorem u_coord_cast (n : Nat) :
    (((uCoord n).1:ZMod 5),((uCoord n).2:ZMod 5))=uResidue n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h1 := congrArg Prod.fst ih
    have h2 := congrArg Prod.snd ih
    change ((uCoord n).1 : ZMod 5) = (uResidue n).1 at h1
    change ((uCoord n).2 : ZMod 5) = (uResidue n).2 at h2
    simp only [uCoord,uResidue,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,h1,h2]

theorem u_residue_period (n : Nat) : uResidue (n+1+4)=uResidue (n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n+1+1+4=n+1+4+1 by omega]
    change (2*(uResidue (n+1+4)).1+(uResidue (n+1+4)).2,
      2*(uResidue (n+1+4)).2-(uResidue (n+1+4)).1) =
      (2*(uResidue (n+1)).1+(uResidue (n+1)).2,
      2*(uResidue (n+1)).2-(uResidue (n+1)).1)
    rw [ih]

theorem u_residue_multiple (n m : Nat) : uResidue (n+1+4*m)=uResidue (n+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show n+1+4*(m+1)=n+4*m+1+4 by omega,
      u_residue_period,show n+4*m+1=n+1+4*m by omega,ih]

theorem u_gate_residue (j : Nat) : uResidue (4+48*j)=(3,1) := by
  rw [show 4+48*j=3+1+4*(12*j) by omega,u_residue_multiple]
  decide

theorem u_gate_coordinates (j : Nat) :
    (∃ r : Int, (uCoord (4+48*j)).1=3+5*r) ∧
    (∃ r : Int, (uCoord (4+48*j)).2=1+5*r) := by
  have H := u_coord_cast (4+48*j)
  rw [u_gate_residue] at H
  have h1 : (((uCoord (4+48*j)).1 : Int):ZMod 5)=3 := congrArg Prod.fst H
  have h2 : (((uCoord (4+48*j)).2 : Int):ZMod 5)=1 := congrArg Prod.snd H
  have E1 : (5:Int) ∣ (uCoord (4+48*j)).1-3 := by
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub 3 _ 5).mp (by simpa using h1.symm)
  have E2 : (5:Int) ∣ (uCoord (4+48*j)).2-1 := by
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub 1 _ 5).mp (by simpa using h2.symm)
  obtain ⟨r,hr⟩ := E1
  obtain ⟨s,hs⟩ := E2
  exact ⟨⟨r,by omega⟩,⟨s,by omega⟩⟩

#print axioms u_coord_norm
#print axioms u_coord_cast
#print axioms u_residue_period
#print axioms u_residue_multiple
#print axioms u_gate_residue
#print axioms u_gate_coordinates

end DOAMCircleContact
