import FinitePrefixCore
import Mathlib.Tactic
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Fintype.Card

/-! A structural obstruction to finite congruence certificates.
The goal is NOT zero-freeness: it is that every positive modulus has
arbitrarily large modular zeros. The original integer sequence is used.
All proofs are kernel checked; no native_decide or added axioms. -/

namespace DOAMLocalGlobal
open GlobalSeparation
set_option maxHeartbeats 1000000
abbrev GI := Zsqrtd (-1)

def toGI (a : G) : GI := ⟨a.re,a.im⟩

theorem toGI_mul (a b : G) : toGI (mul a b) = toGI a * toGI b := by
  ext <;> simp [toGI,mul,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring

theorem toGI_gp (a : G) (n : ℕ) : toGI (gp a n) = (toGI a)^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [gp,toGI_mul,ih,pow_succ]

theorem scalar_frobenius2 (p : ℕ) (hp : p.Prime) (a : ℤ) :
    (p:ℤ) ∣ a^(p^2)-a := by
  letI : Fact p.Prime := ⟨hp⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  exact sub_eq_zero.mpr (ZMod.pow_card_pow (n:=2) (a:ZMod p))

theorem gaussian_frobenius2 (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (z : GI) :
    (p:GI) ∣ z^(p^2)-z := by
  let i : GI := ⟨0,1⟩
  have hi : i^4=1 := by decide
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two h2
  have hk2 : p^2=4*(k*k+k)+1 := by rw [hk]; ring
  have hip : i^(p^2)=i := by rw [hk2,pow_add,pow_mul,hi,one_pow,one_mul,pow_one]
  rcases z with ⟨a,b⟩
  have hz : (⟨a,b⟩:GI) = (a:GI)+i*(b:GI) := Zsqrtd.decompose
  obtain ⟨A,hA⟩ := scalar_frobenius2 p hp a
  obtain ⟨B,hB⟩ := scalar_frobenius2 p hp b
  have ha := congrArg (Int.castRingHom GI) hA
  have hb := congrArg (Int.castRingHom GI) hB
  simp only [map_sub,map_pow,map_mul,map_intCast,Int.cast_natCast] at ha hb
  obtain ⟨c,hc⟩ := exists_add_pow_prime_pow_eq hp (a:GI) (i*(b:GI)) 2
  refine ⟨(A:GI)+i*(B:GI)+(a:GI)*(i*(b:GI))*c,?_⟩
  rw [hz,hc,mul_pow,hip]
  linear_combination ha + i*hb

-- One prime-power lift, valid also for nonunits.
theorem gaussian_pow_lift (p k : ℕ) (hp : p.Prime) (hk : 0<k)
    (a b : GI) (h : (p:GI)^k ∣ a-b) :
    (p:GI)^(k+1) ∣ a^p-b^p := by
  obtain ⟨c,hc⟩ := h
  let x := (p:GI)^k*c
  have hx : x+b=a := by dsimp [x]; linear_combination -hc
  have he : k+1≤k*p := by
    calc
      k+1 ≤ k+k := by omega
      _ = k*2 := by omega
      _ ≤ k*p := Nat.mul_le_mul_left k hp.two_le
  have h1 : (p:GI)^(k+1) ∣ x^p := by
    dsimp [x]
    rw [mul_pow,← pow_mul]
    exact (pow_dvd_pow _ he).trans (dvd_mul_right _ _)
  have h2 : (p:GI)^(k+1) ∣ (p:GI)*x := by
    refine ⟨c,?_⟩
    dsimp [x]
    rw [pow_succ]
    ring
  have H := hp.dvd_add_pow_sub_pow_of_dvd h1 h2
  rw [hx] at H
  exact H

theorem gaussian_lift_iter (p : ℕ) (hp : p.Prime) (a b : GI)
    (h : (p:GI) ∣ a-b) (j : ℕ) :
    (p:GI)^(j+1) ∣ a^(p^j)-b^(p^j) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [pow_succ p,pow_mul,pow_mul]
    exact gaussian_pow_lift p (j+1) hp (by omega) _ _ ih

-- Extend a single exact modular return to every later index and shift.
theorem eventual_power_period (a m : GI) (n0 D : ℕ)
    (h : m ∣ a^(n0+D)-a^n0) (n d : ℕ)
    (hn : n0≤n) (hd : D ∣ d) :
    m ∣ a^(n+d)-a^n := by
  have step (v : ℕ) (hv : n0≤v) : m ∣ a^(v+D)-a^v := by
    obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hv
    rw [hs,show n0+s+D=n0+D+s by omega,pow_add,pow_add,← sub_mul]
    exact dvd_mul_of_dvd_left h _
  obtain ⟨t,ht⟩ := hd
  rw [ht]
  induction t with
  | zero => simp
  | succ t ih =>
    have H := step (n+D*t) (by omega)
    rw [Nat.mul_succ,← Nat.add_assoc]
    convert dvd_add H ih using 1 <;> ring

theorem gaussian_odd_period (p j n d : ℕ) (hp : p.Prime) (h2 : p ≠ 2)
    (a : GI) (hn : p^j≤n) (hd : p^j*(p^2-1) ∣ d) :
    (p:GI)^(j+1) ∣ a^(n+d)-a^n := by
  have H := gaussian_lift_iter p hp (a^(p^2)) a (gaussian_frobenius2 p hp h2 a) j
  have he : p^2*p^j=p^j+p^j*(p^2-1) := by
    have H0 : p^2-1+1=p^2 := Nat.sub_add_cancel (by positivity)
    calc
      p^2*p^j=(p^2-1+1)*p^j := by rw [H0]
      _=p^j+p^j*(p^2-1) := by ring
  rw [← pow_mul,he] at H
  exact eventual_power_period a _ _ _ H n d hn hd

theorem gaussian_two_period (a : GI) (ha : (2:GI) ∣ a^2-1)
    (j n d : ℕ) (hj : 0<j) (hd : 2^j ∣ d) :
    (2:GI)^j ∣ a^(n+d)-a^n := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 1≤j by omega)
  have he : j=k+1 := by omega
  have H := gaussian_lift_iter 2 (by decide) (a^2) 1 ha k
  rw [← pow_mul,one_pow,show 2*2^k=2^(k+1) by rw [pow_succ]; ring] at H
  rw [he] at hd ⊢
  exact eventual_power_period a _ 0 (2^(k+1)) (by simpa using H) n d (by omega) hd

-- The two Gaussian powers make up the EXACT integer correction.
-- It is even, which is essential at the ramified prime 2.
theorem correction_twice (m n d : ℕ)
    (ha : (m:GI) ∣ (toGI ⟨8,1⟩)^(n+d)-(toGI ⟨8,1⟩)^n)
    (hb : (m:GI) ∣ (toGI ⟨-4,7⟩)^(n+d)-(toGI ⟨-4,7⟩)^n) :
    (2*(m:ℤ)) ∣ hard (n+d)-hard n-(d:ℤ) := by
  rw [← toGI_gp,← toGI_gp] at ha hb
  have hA := (Zsqrtd.intCast_dvd (m:ℤ) _).mp (by simpa only [Int.cast_natCast] using ha)
  have hB := (Zsqrtd.intCast_dvd (m:ℤ) _).mp (by simpa only [Int.cast_natCast] using hb)
  obtain ⟨x,hx⟩ := hA.1
  obtain ⟨y,hy⟩ := hB.1
  obtain ⟨z,hz⟩ := hB.2
  simp only [Zsqrtd.re_sub,Zsqrtd.im_sub,toGI] at hx hy hz
  refine ⟨34*x+4*y-z,?_⟩
  simp only [hard,GlobalSeparation.mul]
  push_cast
  linear_combination 68*hx+8*hy-2*hz

theorem odd_correction_period (p j n d : ℕ) (hp : p.Prime) (h2 : p ≠ 2)
    (hn : p^j≤n) (hd : p^j*(p^2-1) ∣ d) :
    ((p^(j+1):ℕ):ℤ) ∣ hard (n+d)-hard n-(d:ℤ) := by
  have ha := gaussian_odd_period p j n d hp h2 (toGI ⟨8,1⟩) hn hd
  have hb := gaussian_odd_period p j n d hp h2 (toGI ⟨-4,7⟩) hn hd
  have H := correction_twice (p^(j+1)) n d
    (by simpa only [Nat.cast_pow] using ha) (by simpa only [Nat.cast_pow] using hb)
  exact (show ((p^(j+1):ℕ):ℤ) ∣ 2*((p^(j+1):ℕ):ℤ) by exact dvd_mul_left _ _).trans H

theorem two_correction_period (j n d : ℕ) (hd : 2^j ∣ d) :
    ((2^(j+1):ℕ):ℤ) ∣ hard (n+d)-hard n-(d:ℤ) := by
  have ha : (2:GI) ∣ (toGI ⟨8,1⟩)^2-1 := ⟨⟨31,8⟩,by decide⟩
  have hb : (2:GI) ∣ (toGI ⟨-4,7⟩)^2-1 := ⟨⟨-17,-28⟩,by decide⟩
  have HA : ((2^j:ℕ):GI) ∣ (toGI ⟨8,1⟩)^(n+d)-(toGI ⟨8,1⟩)^n := by
    by_cases hj : j=0
    · simp [hj]
    · simpa only [Nat.cast_pow,Nat.cast_ofNat] using gaussian_two_period _ ha j n d (by omega) hd
  have HB : ((2^j:ℕ):GI) ∣ (toGI ⟨-4,7⟩)^(n+d)-(toGI ⟨-4,7⟩)^n := by
    by_cases hj : j=0
    · simp [hj]
    · simpa only [Nat.cast_pow,Nat.cast_ofNat] using gaussian_two_period _ hb j n d (by omega) hd
  have H := correction_twice (2^j) n d HA HB
  simpa only [pow_succ, Nat.cast_mul,Nat.cast_ofNat,mul_comm] using H

-- Odd prime period factors are strictly smaller than the prime.
theorem odd_period_factor_lt (p q : ℕ) (hp : p.Prime) (h2 : p≠2)
    (hq : q.Prime) (hd : q ∣ p^2-1) : q<p := by
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two h2
  have hp3 : 3≤p := by have := hp.two_le; omega
  have he : p^2-1=(p-1)*2*(k+1) := by
    rw [hk,show 2*k+1-1=2*k by omega]
    have H : (2*k+1)^2=(2*k)*2*(k+1)+1 := by ring
    omega
  rw [he] at hd
  rcases hq.dvd_mul.mp hd with h|h
  · rcases hq.dvd_mul.mp h with h|h
    · have := Nat.le_of_dvd (show 0<p-1 by omega) h
      omega
    · have := Nat.le_of_dvd (by decide : 0<(2:ℕ)) h
      omega
  · have := Nat.le_of_dvd (show 0<k+1 by omega) h
    omega

theorem odd_period_dvd_factorial_cube (P p : ℕ) (hp : p.Prime)
    (h2 : p≠2) (hpP : p≤P) : p^2-1 ∣ P.factorial^3 := by
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two h2
  have hp3 : 3≤p := by have := hp.two_le; omega
  have he : p^2-1=(p-1)*2*(k+1) := by
    rw [hk,show 2*k+1-1=2*k by omega]
    have H : (2*k+1)^2=(2*k)*2*(k+1)+1 := by ring
    omega
  rw [he,show P.factorial^3=P.factorial*P.factorial*P.factorial by ring]
  exact Nat.mul_dvd_mul (Nat.mul_dvd_mul
    (Nat.dvd_factorial (by omega) (by omega))
    (Nat.dvd_factorial (by decide) (by omega)))
    (Nat.dvd_factorial (by omega) (by omega))

-- Triangularity: equality of outputs modulo the factorial cube forces
-- equality of indices modulo the cube. Work through primes in order,
-- and within a prime through its successive powers.
theorem hard_difference_injective (P n d : ℕ)
    (hn : P.factorial^3≤n)
    (h : ((P.factorial^3:ℕ):ℤ) ∣ hard (n+d)-hard n) :
    P.factorial^3 ∣ d := by
  let M := P.factorial^3
  have hM : 0<M := by dsimp [M]; positivity
  have H : ∀ p : ℕ, p.Prime → ∀ k : ℕ, p^k ∣ M → p^k ∣ d := by
    intro p
    induction p using Nat.strongRecOn with
    | ind p ih =>
      intro hp k
      induction k with
      | zero => simp
      | succ j ihj =>
        intro hpk
        have hpM : p ∣ M := (show p ∣ p^(j+1) by rw [pow_succ]; exact dvd_mul_left _ _).trans hpk
        have hpP : p≤P := hp.dvd_factorial.mp (hp.dvd_of_dvd_pow hpM)
        have hjM : p^j ∣ M := (pow_dvd_pow _ (Nat.le_succ j)).trans hpk
        have hjd := ihj hjM
        have hjn : p^j≤n := (Nat.le_of_dvd hM hjM).trans hn
        have hcast : ((p^(j+1):ℕ):ℤ) ∣ (M:ℤ) := by exact_mod_cast hpk
        have hdiff := hcast.trans h
        have hc : ((p^(j+1):ℕ):ℤ) ∣ hard (n+d)-hard n-(d:ℤ) := by
          by_cases h2 : p=2
          · subst p
            exact two_correction_period j n d hjd
          · have hperM : p^2-1 ∣ M := odd_period_dvd_factorial_cube P p hp h2 hpP
            have hperd : p^2-1 ∣ d := by
              apply (Nat.dvd_iff_prime_pow_dvd_dvd d (p^2-1)).mpr
              intro q l hq hql
              by_cases hl : l=0
              · simp [hl]
              · have hqper : q ∣ p^2-1 :=
                  (show q ∣ q^l from dvd_pow_self q hl).trans hql
                exact ih q (odd_period_factor_lt p q hp h2 hq hqper) hq l (hql.trans hperM)
            have hnot : ¬ p ∣ p^2-1 := by
              intro hh
              exact (lt_irrefl p) (odd_period_factor_lt p p hp h2 hp hh)
            have hcop : Nat.Coprime (p^2-1) (p^j) := hp.coprime_pow_of_not_dvd hnot
            exact odd_correction_period p j n d hp h2 hjn
              (hcop.symm.mul_dvd_of_dvd_of_dvd hjd hperd)
        have Hd := dvd_sub hdiff hc
        rw [show hard (n+d)-hard n-(hard (n+d)-hard n-(d:ℤ))=(d:ℤ) by ring] at Hd
        exact_mod_cast Hd
  exact (Nat.dvd_iff_prime_pow_dvd_dvd d M).mpr H

-- A finite injection Fin M → Fin M is a permutation, hence hits zero.
-- No exhaustive scan over the factorial cube is needed for this proof.
theorem hard_modular_permutation (P T : ℕ) (hT : P.factorial^3≤T) :
    ∃ r : ℕ, r<P.factorial^3 ∧
      ((P.factorial^3:ℕ):ℤ) ∣ hard (T+r) := by
  let M := P.factorial^3
  have hM : 0<M := by dsimp [M]; positivity
  letI : NeZero M := ⟨hM.ne'⟩
  let f (r : Fin M) : Fin M :=
    ⟨(hard (T+r.val):ZMod M).val,ZMod.val_lt _⟩
  have aux (a b : Fin M) (hab : a.val≤b.val) (hf : f a=f b) : a=b := by
    have hEq := congrArg (fun r : Fin M => (r.val:ZMod M)) hf
    change (((hard (T+a.val):ZMod M).val):ZMod M) =
      (((hard (T+b.val):ZMod M).val):ZMod M) at hEq
    rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at hEq
    let d := b.val-a.val
    have he : T+a.val+d=T+b.val := by dsimp [d]; omega
    have hd : (M:ℤ) ∣ hard (T+a.val+d)-hard (T+a.val) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      rw [Int.cast_sub,he,hEq,sub_self]
    have hD : M ∣ d := hard_difference_injective P (T+a.val) d (by omega) hd
    have hd0 : d=0 := by
      by_contra hne
      have hh := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hD
      have hb := b.isLt
      dsimp [d] at hh
      omega
    apply Fin.ext
    dsimp [d] at hd0
    omega
  have hf : Function.Injective f := by
    intro a b h
    rcases le_total a.val b.val with hab|hba
    · exact aux a b hab h
    · exact (aux b a hba h.symm).symm
  obtain ⟨r,hr⟩ := Finite.surjective_of_injective hf ⟨0,hM⟩
  have hv := congrArg Fin.val hr
  change (hard (T+r.val):ZMod M).val=0 at hv
  have hz : (hard (T+r.val):ZMod M)=0 := by
    rw [← ZMod.natCast_zmod_val (hard (T+r.val):ZMod M),hv]
    simp
  exact ⟨r.val,r.isLt,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz⟩

-- The target result: no finite modulus can certify zero-freeness here.
theorem hard_every_modulus_arbitrarily_large (m N : ℕ) (hm : 0<m) :
    ∃ n : ℕ, N≤n ∧ (m:ℤ) ∣ hard n := by
  let M := m.factorial^3
  obtain ⟨r,_,hr⟩ := hard_modular_permutation m (N+M) (by dsimp [M]; omega)
  have hd : m ∣ M := (Nat.dvd_factorial hm (le_refl m)).trans
    (by dsimp [M]; rw [show m.factorial^3=m.factorial*m.factorial^2 by ring]; exact dvd_mul_right _ _)
  have hd' : (m:ℤ) ∣ (M:ℤ) := by exact_mod_cast hd
  exact ⟨N+M+r,by omega,hd'.trans hr⟩

end DOAMLocalGlobal
#print axioms DOAMLocalGlobal.toGI_mul
#print axioms DOAMLocalGlobal.toGI_gp
#print axioms DOAMLocalGlobal.scalar_frobenius2
#print axioms DOAMLocalGlobal.gaussian_frobenius2
#print axioms DOAMLocalGlobal.gaussian_pow_lift
#print axioms DOAMLocalGlobal.gaussian_lift_iter
#print axioms DOAMLocalGlobal.eventual_power_period
#print axioms DOAMLocalGlobal.gaussian_odd_period
#print axioms DOAMLocalGlobal.gaussian_two_period
#print axioms DOAMLocalGlobal.correction_twice
#print axioms DOAMLocalGlobal.odd_correction_period
#print axioms DOAMLocalGlobal.two_correction_period
#print axioms DOAMLocalGlobal.odd_period_factor_lt
#print axioms DOAMLocalGlobal.odd_period_dvd_factorial_cube
#print axioms DOAMLocalGlobal.hard_difference_injective
#print axioms DOAMLocalGlobal.hard_modular_permutation
#print axioms DOAMLocalGlobal.hard_every_modulus_arbitrarily_large
