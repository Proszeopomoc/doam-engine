import Mathlib.Algebra.CharP.Frobenius
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Tactic.Ring

namespace DOAMContactBridge
open Polynomial
set_option autoImplicit false
noncomputable section

-- The cyclic quotient ring is a commutative ring of characteristic p.
-- The four terms occur in Frobenius-swapped pairs.
theorem paired_frobenius {R : Type*} [CommRing R] (p : Nat) [ExpChar R p]
    (a b c d x y z w : R)
    (ha : a^p=b) (hb : b^p=a) (hc : c^p=d) (hd : d^p=c)
    (hx : x^p=y) (hy : y^p=x) (hz : z^p=w) (hw : w^p=z) :
    (a*x+b*y+c*z+d*w)^p=a*x+b*y+c*z+d*w := by
  change frobenius R p (a*x+b*y+c*z+d*w)=_
  simp only [map_add,map_mul,frobenius_def,ha,hb,hc,hd,hx,hy,hz,hw]
  ring

-- Reduction of the divided defect, with the exact kernel condition visible.
theorem defect_in_kernel {R Q : Type*} [CommRing R] [CommRing Q]
    (f : R →+* Q) (p : Nat) (D : R)
    (hker : ∀ x : R, f x=0 ↔ (p:R)∣x)
    (hfixed : (f D)^p=f D) : (p:R)∣D^p-D := by
  apply (hker _).mp
  rw [map_sub,map_pow,hfixed,sub_self]

theorem inverse_power_pair {R : Type*} [CommRing R] (p S u : Nat) (z : R)
    (hS : z^S=1) (hd : S∣p+1) (hu : u≤S) :
    (z^u)^p=z^(S-u) := by
  have h : z^(p+1)=1 := by
    obtain ⟨k,hk⟩ := hd
    rw [hk,pow_mul,hS,one_pow]
  have h1 : (z^u)^p*z^u=1 := by rw [←pow_succ,←pow_mul,mul_comm u (p+1),pow_mul,h,one_pow]
  have h2 : z^(S-u)*z^u=1 := by rw [←pow_add,show S-u+u=S by omega,hS]
  calc
    (z^u)^p = (z^u)^p*1 := by simp
    _ = (z^u)^p*(z^(S-u)*z^u) := by rw [h2]
    _ = ((z^u)^p*z^u)*z^(S-u) := by ring
    _ = z^(S-u) := by rw [h1,one_mul]

variable {F : Type*} [Field F] [DecidableEq F]

theorem scale_phase (a D : F) (G : Nat) [NeZero G]
    (ha : IsPrimitiveRoot a G) :
    D^G=(-1:F)^G ↔ ∃ t : Nat, t<G ∧ a^t*D=-1 := by
  constructor
  · intro h
    have hD : D≠0 := by intro h0; rw [h0,zero_pow (NeZero.ne G)] at h; exact (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h.symm
    have hpow : ((-1:F)/D)^G=1 := by rw [div_pow,←h,div_self (pow_ne_zero _ hD)]
    obtain ⟨t,ht,he⟩ := ha.eq_pow_of_pow_eq_one hpow
    refine ⟨t,ht,?_⟩
    rw [he,div_mul_cancel₀ _ hD]
  · rintro ⟨t,ht,h⟩
    have he := congrArg (fun x : F => x^G) h
    rw [mul_pow,←pow_mul,mul_comm t G,pow_mul,ha.pow_eq_one,one_pow,one_mul] at he
    exact he

theorem scale_unique (a D : F) (G t v : Nat) (ha : IsPrimitiveRoot a G)
    (ht : t<G) (hv : v<G) (hD : D≠0) (h1 : a^t*D=-1) (h2 : a^v*D=-1) : t=v := by
  have h : a^t=a^v := mul_right_cancel₀ hD (h1.trans h2.symm)
  exact ha.pow_inj ht hv h

def H (S : Nat) (W K : Polynomial F) : Polynomial F :=
  EuclideanDomain.gcd (X^S-1) (EuclideanDomain.gcd W K)

theorem degree_count (S : Nat) (W K : Polynomial F) (g : F)
    (hs : 0<S) (hg : IsPrimitiveRoot g S) :
    (H S W K).natDegree=(H S W K).roots.toFinset.card := by
  have hn : (X^S-1 : Polynomial F)≠0 := by
    exact by simpa using (X_pow_sub_C_ne_zero hs (1:F))
  have hd : H S W K ∣ (X^S-1 : Polynomial F) := EuclideanDomain.gcd_dvd_left _ _
  have hc : (X^S-1 : Polynomial F).roots.card=S := by
    simpa [Polynomial.nthRoots] using hg.card_nthRoots_one
  have hdeg : (X^S-1 : Polynomial F).natDegree=S := by
    simpa using (natDegree_X_pow_sub_C (R:=F) (n:=S) (r:=1))
  have hsplit : (X^S-1 : Polynomial F).Splits := splits_iff_card_roots.mpr (hc.trans hdeg.symm)
  have hd' : (H S W K).Splits := hsplit.of_dvd hn hd
  have hnd : (H S W K).roots.Nodup := by
    apply Multiset.nodup_of_le (roots.le_of_dvd hn hd)
    simpa [Polynomial.nthRoots] using hg.nthRoots_one_nodup
  rw [hd'.natDegree_eq_card_roots,Multiset.toFinset_card_of_nodup hnd]

#print axioms paired_frobenius
#print axioms defect_in_kernel
#print axioms inverse_power_pair
#print axioms scale_phase
#print axioms scale_unique
#print axioms degree_count
end
end DOAMContactBridge
namespace DOAMContactBridge
open Polynomial
set_option autoImplicit false
noncomputable section

theorem gaussian_i_frobenius {R : Type*} [CommRing R] (p : Nat) (i : R)
    (hi : i^2 = -1) (hp : p%4=3) : i^p = -i := by
  have h4 : i^4=1 := by rw [show (4:Nat)=2*2 by decide,pow_mul,hi]; ring
  have h3 : i^3 = -i := by rw [show (3:Nat)=2+1 by decide,pow_add,hi,pow_one]; ring
  have hn : p=4*(p/4)+3 := by omega
  calc
    i^p = i^(4*(p/4)+3) := congrArg (fun n : Nat => i^n) hn
    _ = -i := by rw [pow_add,pow_mul,h4,one_pow,one_mul,h3]

theorem gaussian_coeff_frobenius {R : Type*} [CommRing R] (p : Nat) [ExpChar R p]
    (i : R) (a b : Int) (hi : i^2 = -1) (hp : p%4=3) :
    ((a:R)+(b:R)*i)^p=(a:R)-(b:R)*i := by
  change frobenius R p ((a:R)+(b:R)*i)=_
  simp only [map_add,map_mul,map_intCast,frobenius_def,gaussian_i_frobenius p i hi hp]
  ring

theorem cyclic_readout_fixed {R : Type*} [CommRing R] (p S u v : Nat) [ExpChar R p]
    (i z q : R) (hi : i^2 = -1) (hp : p%4=3) (hz : z^S=1) (hd : S ∣ p+1)
    (hu : u≤S) (hv : v≤S) (hq : q^p=q) :
    (q*((126242+68544*i)*z^u+(126242-68544*i)*z^(S-u)+
      (-11884+12737*i)*z^v+(-11884-12737*i)*z^(S-v)))^p =
    q*((126242+68544*i)*z^u+(126242-68544*i)*z^(S-u)+
      (-11884+12737*i)*z^v+(-11884-12737*i)*z^(S-v)) := by
  rw [mul_pow,hq]
  congr 1
  apply paired_frobenius p
  · simpa using gaussian_coeff_frobenius p i 126242 68544 hi hp
  · simpa [sub_eq_add_neg] using gaussian_coeff_frobenius p i 126242 (-68544) hi hp
  · simpa using gaussian_coeff_frobenius p i (-11884) 12737 hi hp
  · simpa [sub_eq_add_neg] using gaussian_coeff_frobenius p i (-11884) (-12737) hi hp
  · exact inverse_power_pair p S u z hz hd hu
  · rw [inverse_power_pair p S (S-u) z hz hd (by omega),show S-(S-u)=u by omega]
  · exact inverse_power_pair p S v z hz hd hv
  · rw [inverse_power_pair p S (S-v) z hz hd (by omega),show S-(S-v)=v by omega]

variable {F : Type*} [Field F]

theorem angular_scale_equiv (R g D : F) (S G w r : Nat) [NeZero G]
    (ha : IsPrimitiveRoot (R^S) G) (hw : R^G=g^w) :
    D^G*(g^r)^w=(-1:F)^G ↔ ∃ t : Nat, t<G ∧ R^(r+S*t)*D=-1 := by
  have E : (R^r*D)^G=D^G*(g^r)^w := by
    rw [mul_pow,←pow_mul,mul_comm r G,pow_mul,hw,←pow_mul,mul_comm w r,pow_mul,mul_comm]
  classical
  rw [←E,scale_phase (R^S) (R^r*D) G ha]
  constructor <;> rintro ⟨t,ht,h⟩ <;> refine ⟨t,ht,?_⟩
  · rw [pow_add,pow_mul]
    calc
      _ = (R^S)^t*(R^r*D) := by ring
      _ = -1 := h
  · rw [pow_add,pow_mul] at h
    calc
      _ = R^r*(R^S)^t*D := by ring
      _ = -1 := h

#print axioms gaussian_i_frobenius
#print axioms gaussian_coeff_frobenius
#print axioms cyclic_readout_fixed
#print axioms angular_scale_equiv
end
end DOAMContactBridge
namespace DOAMContactBridge
open Polynomial
set_option autoImplicit false
noncomputable section
variable {F : Type*} [Field F] [DecidableEq F]

theorem degree_bound (S : Nat) (W K : Polynomial F) (hs : 0<S) :
    (H S W K).natDegree ≤ S := by
  have hn : (X^S-1 : Polynomial F)≠0 := by
    simpa using (X_pow_sub_C_ne_zero hs (1:F))
  have hd : H S W K ∣ (X^S-1 : Polynomial F) := EuclideanDomain.gcd_dvd_left _ _
  have hdeg : (X^S-1 : Polynomial F).natDegree=S := by
    simpa using (natDegree_X_pow_sub_C (R:=F) (n:=S) (r:=1))
  exact (natDegree_le_of_dvd hd hn).trans_eq hdeg

theorem degree_zero_iff_empty (S : Nat) (W K : Polynomial F) (g : F)
    (hs : 0<S) (hg : IsPrimitiveRoot g S) :
    (H S W K).natDegree=0 ↔ (H S W K).roots.toFinset=∅ := by
  rw [degree_count S W K g hs hg, Finset.card_eq_zero]

#print axioms degree_bound
#print axioms degree_zero_iff_empty
end
end DOAMContactBridge
