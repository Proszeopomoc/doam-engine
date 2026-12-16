import OCO13ExactAnalytic
namespace DOAMHard13ContactGap
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

def ca13 (I : Int) : Int := 34*(A I)^4
def cb13 (I : Int) : Int := (4+I)*(B I)^4
def da13 (I : Int) : Int := (A I)^48-1
def db13 (I : Int) : Int := (B I)^48-1
def mc13 (I : Int) (m : Nat) : Int := ca13 I*(da13 I)^m+cb13 I*(db13 I)^m

theorem mahler_branch (I : Int) (hi : (13:Int) ∣ I-5) (hr : (13:Int)^2 ∣ I^2+1) :
    ∃ a b : Int, da13 I=13*(4+13*a) ∧ db13 I=13*(3+13*b) ∧
      (ca13 I:ZMod 13)=11 ∧ (cb13 I:ZMod 13)=9 := by
  have H := oco13_branch_compatible I 70 2 hi (by decide) hr (by decide)
  have HI := (ZMod.intCast_eq_intCast_iff_dvd_sub 70 I 169).2 (by simpa using H)
  have hI : (I:ZMod 169)=70 := by simpa using HI.symm
  have hD : (da13 I:ZMod 169)=52 := by
    unfold da13 A
    push_cast
    rw [hI]
    decide
  have hE : (db13 I:ZMod 169)=39 := by
    unfold db13 B
    push_cast
    rw [hI]
    decide
  obtain ⟨a,ha⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub 52 (da13 I) 169).1 (by simpa using hD.symm)
  obtain ⟨b,hb⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub 39 (db13 I) 169).1 (by simpa using hE.symm)
  have H5 := (ZMod.intCast_eq_intCast_iff_dvd_sub 5 I 13).2 hi
  have h5 : (I:ZMod 13)=5 := by simpa using H5.symm
  refine ⟨a,b,by omega,by omega,?_,?_⟩
  · unfold ca13 A
    push_cast
    rw [h5]
    decide
  · unfold cb13 B
    push_cast
    rw [h5]
    decide

theorem mahler_unit_pattern (m : Nat) : (11:ZMod 13)*4^m+9*3^m ≠ 0 := by
  have H := Nat.mod_add_div m 6
  have E : m=m%6+6*(m/6) := H.symm
  have h4 : (4:ZMod 13)^m=4^(m%6) := by
    conv_lhs => rw [E]
    simp only [pow_add,pow_mul,show (4:ZMod 13)^6=1 by decide,one_pow,mul_one]
  have h3 : (3:ZMod 13)^m=3^(m%6) := by
    conv_lhs => rw [E]
    simp only [pow_add,pow_mul,show (3:ZMod 13)^6=1 by decide,one_pow,mul_one]
  rw [h4,h3]
  have h : m%6<6 := Nat.mod_lt _ (by decide)
  interval_cases (m%6) <;> decide

theorem mahler_exact (I : Int) (m : Nat) (hi : (13:Int) ∣ I-5) (hr : (13:Int)^2 ∣ I^2+1) :
    (13:Int)^m ∣ mc13 I m ∧ ¬ (13:Int)^(m+1) ∣ mc13 I m := by
  obtain ⟨a,b,ha,hb,hc,hd⟩ := mahler_branch I hi hr
  let q := ca13 I*(4+13*a)^m+cb13 I*(3+13*b)^m
  have E : mc13 I m=13^m*q := by
    unfold mc13 q
    rw [ha,hb,mul_pow,mul_pow]
    ring
  have Hq : ¬ (13:Int) ∣ q := by
    intro H
    have HZ := (ZMod.intCast_zmod_eq_zero_iff_dvd q 13).2 (by exact_mod_cast H)
    dsimp [q] at HZ
    push_cast at HZ
    rw [hc,hd] at HZ
    exact mahler_unit_pattern m (by simpa only [show (13:ZMod 13)=0 by decide,zero_mul,add_zero] using HZ)
  refine ⟨⟨q,E⟩,?_⟩
  rintro ⟨t,ht⟩
  rw [E,pow_succ] at ht
  have H : (13:Int)^m*q=13^m*(13*t) := by linear_combination ht
  exact Hq ⟨t,mul_left_cancel₀ (show (13:Int)^m≠0 by positivity) H⟩

def forward13 : Nat → (Nat → Int) → Nat → Int
  | 0,f,j => f j
  | m+1,f,j => forward13 m f (j+1)-forward13 m f j

theorem forward_exp (I : Int) (m j : Nat) :
    forward13 (m+2) (F I) j = ca13 I*((A I)^48)^j*(da13 I)^(m+2)+cb13 I*((B I)^48)^j*(db13 I)^(m+2) := by
  induction m generalizing j with
  | zero =>
    simp only [forward13,F,n,ca13,cb13,da13,db13,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    simp only [show ∀ j : Nat, 4+48*(j+1)=4+48*j+48 by omega,pow_add,pow_mul]
    ring
  | succ m ih =>
    change forward13 (m+2) (F I) (j+1)-forward13 (m+2) (F I) j = _
    rw [ih,ih]
    simp only [pow_succ, Nat.succ_eq_add_one]
    unfold da13 db13
    ring

-- Exact statement for the finite differences of the original unit readout.
theorem forward_exact (I : Int) (m : Nat) (hi : (13:Int) ∣ I-5) (hr : (13:Int)^2 ∣ I^2+1) :
    (13:Int)^(m+2) ∣ forward13 (m+2) (F I) 0 ∧
      ¬ (13:Int)^(m+3) ∣ forward13 (m+2) (F I) 0 := by
  rw [forward_exp]
  simpa only [pow_zero,mul_one,mc13,Nat.add_assoc] using mahler_exact I (m+2) hi hr

-- A constant shift changes the root but preserves every positive difference.
theorem forward_shift (f : Nat → Int) (c : Int) (m j : Nat) :
    forward13 (m+1) (fun k => f k-c) j = forward13 (m+1) f j := by
  induction m generalizing j with
  | zero => simp [forward13]
  | succ m ih =>
    change forward13 (m+1) (fun k => f k-c) (j+1)-forward13 (m+1) (fun k => f k-c) j = _
    rw [ih,ih]
    rfl

theorem mahler_pattern_not_separator (I : Int) (r : Nat) (hi : (13:Int) ∣ I-5) (hr : (13:Int)^2 ∣ I^2+1) :
    ∃ f : Nat → Int, f r=0 ∧ ∀ m : Nat,
      (13:Int)^(m+2) ∣ forward13 (m+2) f 0 ∧ ¬ (13:Int)^(m+3) ∣ forward13 (m+2) f 0 := by
  refine ⟨fun k => F I k-F I r,by simp,?_⟩
  intro m
  rw [show m+2=(m+1)+1 by omega,forward_shift]
  exact forward_exact I m hi hr

#print axioms forward_exact
#print axioms forward_shift
#print axioms mahler_pattern_not_separator
#print axioms mahler_branch
#print axioms mahler_unit_pattern
#print axioms mahler_exact
#print axioms forward_exp
end DOAMHard13ContactGap
