import AngularFermatBridge
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! Discharge the angular seeds uniformly for all large primes.
Only elementary Frobenius and Bezout; no finite-table assumptions. -/
namespace DOAMUniversalAngular
open DOAMLift
set_option maxHeartbeats 10000000

def ev {F : Type*} [Field F] (i : F) (a : G) : F :=
  (a.re : F) + (a.im : F)*i

theorem ev_mul {F : Type*} [Field F] (i : F) (hi : i^2 = -1)
    (a b : G) : ev i (mul a b) = ev i a * ev i b := by
  simp only [ev,mul,Int.cast_add,Int.cast_sub,Int.cast_mul]
  linear_combination -((a.im:F)*(b.im:F))*hi

theorem ev_gp {F : Type*} [Field F] (i : F) (hi : i^2 = -1)
    (a : G) (n : Nat) : ev i (gp a n) = (ev i a)^n := by
  induction n with
  | zero => simp [gp,one,ev]
  | succ n ih => rw [gp_succ,ev_mul i hi,ih,pow_succ]

theorem scalar_from_two_evals {F : Type*} [Field F] (p : Nat) [CharP F p]
    (i : F) (hi : i ≠ 0) (h2 : (2:F)≠0)
    (a : G) (s : Int) (h : ev i a = (s:F))
    (h' : ev (-i) a = (s:F)) : Cong (p:Int) a ⟨s,0⟩ := by
  have hre : (a.re:F)-(s:F)=0 := by
    simp only [ev] at h h'
    apply (mul_eq_zero.mp (show (2:F)*((a.re:F)-(s:F))=0 by
      linear_combination h+h')).resolve_left h2
  have him : (a.im:F)=0 := by
    simp only [ev] at h h'
    have H : (2:F)*i*(a.im:F)=0 := by linear_combination h-h'
    exact (mul_eq_zero.mp H).resolve_left (mul_ne_zero h2 hi)
  have hr : (p:Int) ∣ a.re-s :=
    (CharP.intCast_eq_zero_iff F p _).mp (by push_cast; exact hre)
  have hj : (p:Int) ∣ a.im := (CharP.intCast_eq_zero_iff F p _).mp him
  obtain ⟨x,hx⟩ := hr
  obtain ⟨y,hy⟩ := hj
  exact ⟨x,y,by dsimp; omega,by dsimp; omega⟩

theorem norm_seed_eval {F : Type*} [Field F] (p : Nat) [ExpChar F p]
    (hp : 1<p) (i : F) (hi : i^2 = -1) (b : Bool)
    (hf : frobenius F p i = if b then -i else i)
    (a : G) (ha : a.re*a.re+a.im*a.im=65)
    (h65 : (65:F)≠0) :
    ev i (gp a (48*(if b then p+1 else p-1))) =
      ((if b then (65:Int)^48 else 1 : Int) : F) := by
  have hnorm : ev i a * ev (-i) a = (65:F) := by
    have H := congrArg (fun z : Int => (z:F)) ha
    push_cast at H
    simp only [ev]
    linear_combination H-((a.im:F)^2)*hi
  have hne : ev i a ≠ 0 := by
    intro H
    rw [H,zero_mul] at hnorm
    exact h65 hnorm.symm
  have hpow : (ev i a)^p = ev (if b then -i else i) a := by
    change frobenius F p (ev i a) = _
    simp only [ev,map_add,map_mul,map_intCast,hf]
  rw [ev_gp i hi]
  cases b
  · simp only [Bool.false_eq_true,if_false] at hpow ⊢
    have H : (ev i a)^(p-1)=1 := by
      apply mul_right_cancel₀ hne
      rw [one_mul,← pow_succ,show p-1+1=p by omega,hpow]
    rw [Nat.mul_comm 48 (p-1),pow_mul,H,one_pow]
    simp
  · simp only [if_true] at hpow ⊢
    have H : (ev i a)^(p+1)=(65:F) := by
      rw [pow_succ,hpow,_root_.mul_comm,hnorm]
    rw [Nat.mul_comm 48 (p+1),pow_mul,H]
    norm_num

-- Direct finite-field seed, not a hypothesis about the actual zero.
theorem universal_seed (p : Nat) (hp : Nat.Prime p) (hbig : 997<p) :
    ∃ S : Nat, 0<S ∧ (S=p-1 ∨ S=p+1) ∧ ∃ s : Int,
      Cong (p:Int) (gp ⟨8,1⟩ (48*S)) ⟨s,0⟩ ∧
      Cong (p:Int) (gp ⟨-4,7⟩ (48*S)) ⟨s,0⟩ ∧
      (p:Int) ∣ s^(p-1)-1 := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  let F := AlgebraicClosure (ZMod p)
  letI : CharP F p := charP_of_injective_algebraMap
    (algebraMap (ZMod p) F).injective p
  have noSmall (c : Nat) (hc : 0<c) (hl : c<p) : (c:F)≠0 := by
    intro H
    have H' : ((c:Int):F)=0 := by simpa only [Int.cast_natCast] using H
    have hd := (CharP.intCast_eq_zero_iff F p _).mp H'
    exact (not_le_of_gt hl) (Nat.le_of_dvd hc (Int.ofNat_dvd.mp hd))
  have h2 : (2:F)≠0 := by simpa using noSmall 2 (by decide) (by omega : 2<p)
  have h65 : (65:F)≠0 := by simpa using noSmall 65 (by decide) (by omega : 65<p)
  obtain ⟨i,hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1:F) (by decide : 0<(2:Nat))
  have hne : i≠0 := by intro H; rw [H,zero_pow (by decide : (2:Nat)≠0)] at hi; exact (neg_ne_zero.mpr one_ne_zero) hi.symm
  let f := frobenius F p
  have hf : (f i)^2 = -1 := by rw [← map_pow,hi,map_neg,map_one]
  have H : (f i-i)*(f i+i)=0 := by
    calc
      _ = (f i)^2-i^2 := by ring
      _ = 0 := by rw [hf,hi,sub_self]
  obtain ⟨b,hb⟩ : ∃ b : Bool, f i = if b then -i else i := by
    rcases mul_eq_zero.mp H with H|H
    · exact ⟨false,sub_eq_zero.mp H⟩
    · refine ⟨true,?_⟩
      change f i = -i
      linear_combination H
  have hi' : (-i)^2 = -1 := by rw [neg_sq,hi]
  have hb' : f (-i) = if b then -(-i) else -i := by
    rw [map_neg,hb]; cases b <;> simp
  let S := if b then p+1 else p-1
  let s : Int := if b then 65^48 else 1
  have seed (a : G) (ha : a.re*a.re+a.im*a.im=65) :
      Cong (p:Int) (gp a (48*S)) ⟨s,0⟩ := by
    apply scalar_from_two_evals p i hne h2
    · exact norm_seed_eval p (by omega) i hi b hb a ha h65
    · exact norm_seed_eval p (by omega) (-i) hi' b hb' a ha h65
  have hs : (p:Int) ∣ s^(p-1)-1 := by
    apply (CharP.intCast_eq_zero_iff (ZMod p) p _).mp
    push_cast
    apply sub_eq_zero.mpr
    apply ZMod.pow_card_sub_one_eq_one
    have h65z : (65:ZMod p)≠0 := by
      intro H
      have H' : ((65:Int):ZMod p)=0 := by exact_mod_cast H
      have hd := (CharP.intCast_eq_zero_iff (ZMod p) p _).mp H'
      exact (not_le_of_gt (show 65<p by omega))
        (Nat.le_of_dvd (by decide : 0<65) (Int.ofNat_dvd.mp hd))
    by_cases hb0 : b = true
    · have hss : s=(65:Int)^48 := if_pos hb0
      rw [hss,Int.cast_pow]
      exact pow_ne_zero 48 (by exact_mod_cast h65z)
    · have hss : s=1 := if_neg hb0
      rw [hss,Int.cast_one]
      exact one_ne_zero
  exact ⟨S,by dsimp [S]; cases b <;> simp <;> omega,
    by dsimp [S]; cases b <;> simp,s,
    seed ⟨8,1⟩ (by decide),seed ⟨-4,7⟩ (by decide),hs⟩

theorem universal_bezout (p e : Nat) (hp : Nat.Prime p) (hbig : 997<p) :
    ∃ a b : Int, a*(12*(4:Int)^(p-1))+b*(p:Int)^(e+1)=1 := by
  have h12 : p.Coprime 12 := hp.coprime_iff_not_dvd.mpr
    (fun h => (not_le_of_gt (show 12<p by omega)) (Nat.le_of_dvd (by decide) h))
  have h4 : p.Coprime 4 := hp.coprime_iff_not_dvd.mpr
    (fun h => (not_le_of_gt (show 4<p by omega)) (Nat.le_of_dvd (by decide) h))
  have hc : (12*4^(p-1)).Coprime (p^(e+1)) :=
    (h12.mul_right (h4.pow_right _)).symm.pow_right _
  have H := Nat.gcd_eq_gcd_ab (12*4^(p-1)) (p^(e+1))
  rw [show Nat.gcd (12*4^(p-1)) (p^(e+1))=1 from hc] at H
  push_cast at H
  exact ⟨Nat.gcdA (12*4^(p-1)) (p^(e+1)),
    Nat.gcdB (12*4^(p-1)) (p^(e+1)),by linear_combination -H⟩

theorem hard_all_large_primes (p e j : Nat) (hp : Nat.Prime p)
    (hbig : 997<p) (he : 0<e) (hj : p^e ∣ j)
    (hn : ¬ p^(e+1) ∣ j)
    (hz : GlobalSeparation.hard (4+48*j)=0) :
    ∃ r : Nat, r<(p+1)*p^e ∧ p^e ∣ r ∧
      (p:Int)^(e+1) ∣
        (DOAMAngularBridge.correction (4+48*r))^(p-1)-4^(p-1)*(1-12*(j:Int)) ∧
      (p:Int)^e ∣ (DOAMAngularBridge.correction (4+48*r))^(p-1)-4^(p-1) ∧
      ¬ (p:Int)^(e+1) ∣ (DOAMAngularBridge.correction (4+48*r))^(p-1)-4^(p-1) := by
  obtain ⟨S,hS,hSp,s,ha,hb,hs⟩ := universal_seed p hp hbig
  have hodd : p%2=1 := by
    letI : Fact (Nat.Prime p) := ⟨hp⟩
    exact (hp.mod_two_eq_one_iff_ne_two).mpr (by omega)
  obtain ⟨r,hr,hd,hf,hv,hnv⟩ :=
    DOAMAngularBridge.hard_angular_exact_depth p e S j (by omega) hodd he hS hj hn
      s ha hb hs (universal_bezout p e hp hbig) hz
  have hSle : S≤p+1 := by rcases hSp with h|h <;> omega
  exact ⟨r,lt_of_lt_of_le hr (Nat.mul_le_mul_right _ hSle),hd,hf,hv,hnv⟩

end DOAMUniversalAngular

#print axioms DOAMUniversalAngular.ev_mul
#print axioms DOAMUniversalAngular.ev_gp
#print axioms DOAMUniversalAngular.scalar_from_two_evals
#print axioms DOAMUniversalAngular.norm_seed_eval
#print axioms DOAMUniversalAngular.universal_seed
#print axioms DOAMUniversalAngular.universal_bezout
#print axioms DOAMUniversalAngular.hard_all_large_primes
