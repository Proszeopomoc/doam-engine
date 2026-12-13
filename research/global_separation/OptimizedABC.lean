import EffectiveABCAdapter
import UpperTightCore

set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

namespace DOAMOptimizedABC

open GlobalSeparation
open DOAMEffectiveABC

-- Keep the previously verified bridge unchanged. Expose the sharper
-- inequalities before the old choice of eta = 1/10.
theorem sharper_triple (k : Nat) (hk : 1024 ≤ k) (hz : hard (2*k)=0) :
    ∃ a b c : Nat, 0<a ∧ 0<b ∧ a+b=c ∧ a.gcd b=1 ∧
      4^(2*k)≤c ∧ 65^(2*k)≤c*k^2 ∧
      abcRad (a*b*c)≤771147*k*65^k*5^(2*k) := by
  let laws := actualRadicalLaws
  obtain ⟨w,N,C,hw,hC,hCN,hNlo,hNhi,hClo,hChi,hwb⟩ :=
    norm_bounds_at_zero k hk hz
  obtain ⟨a,b,c,d,ha,hb,hab,hcop,hd,hdle,hda,hdb,hdc⟩ :=
    primitive_triple k w C (by omega) hw hC
  have hc : 0<c := by omega
  have hN : 0<N := by
    have H := Nat.pow_pos (a:=5) (n:=2*k) (by decide)
    omega
  have hCpos : 0<C := by
    have H := Nat.pow_pos (a:=13) (n:=2*k) (by decide)
    rw [hCN]
    exact Nat.mul_pos H hN
  have Hheight : 65^(2*k)≤c*k^2 := by
    have H := Nat.mul_le_mul_left c hdle
    rw [hdc] at H
    have I : 65^(2*k)≤841*65^(2*k) := by omega
    simpa [Nat.pow_succ] using (Nat.le_trans I (Nat.le_trans hClo H))
  have hdvd : a*b*c ∣ (k*k)*(w*w)*C := by
    refine ⟨d*d*d,?_⟩
    rw [← hda,← hdb,← hdc]
    grind
  have Hkw : 0<k*k := Nat.mul_pos (by omega) (by omega)
  have Hww : 0<w*w := Nat.mul_pos hw hw
  have HradC : abcRad C ≤ 13*N := by
    rw [hCN]
    have H := laws.mul_le (13^(2*k)) N (Nat.pow_pos (by decide)) hN
    exact Nat.le_trans H (Nat.mul_le_mul (laws.thirteen_pow_le _) (laws.self_le N hN))
  have Hrad : abcRad (a*b*c) ≤ 771147*k*65^k*5^(2*k) := by
    calc
      _ ≤ abcRad ((k*k)*(w*w)*C) := laws.dvd_le _ _ (Nat.mul_pos (Nat.mul_pos Hkw Hww) hCpos) hdvd
      _ ≤ abcRad ((k*k)*(w*w))*abcRad C := laws.mul_le _ _ (Nat.mul_pos Hkw Hww) hCpos
      _ ≤ (abcRad (k*k)*abcRad (w*w))*abcRad C :=
        Nat.mul_le_mul_right _ (laws.mul_le _ _ Hkw Hww)
      _ ≤ (k*w)*(13*N) :=
        Nat.mul_le_mul (Nat.mul_le_mul (laws.square_le k (by omega)) (laws.square_le w hw)) HradC
      _ ≤ (k*(39*65^k))*(13*(1521*5^(2*k))) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hwb) (Nat.mul_le_mul_left _ hNhi)
      _ = _ := by grind
  exact ⟨a,b,c,ha,hb,hab,hcop,height_at_zero k c Hheight,Hheight,Hrad⟩

-- Exact integer certificate for the tiny but positive exponential margin.
set_option exponentiation.threshold 6000 in
theorem numeric_margin : 2*5^5000 < (65:Nat)^1928 := by decide

theorem log_margin : (1/4:ℝ) < 964*Real.log 65-2500*Real.log 5 := by
  have h : (2:ℝ)*5^5000 < 65^1928 := by exact_mod_cast numeric_margin
  have hh := Real.log_lt_log (show (0:ℝ)<2*5^5000 by positivity) h
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) (by positivity),
      Real.log_pow,Real.log_pow] at hh
  norm_num at hh
  have h2 := Real.log_two_gt_d9
  linarith

theorem log_k_bound (k : Nat) (hk : 1048576≤k) :
    Real.log (k:ℝ) ≤ 20+(k:ℝ)/1048576 := by
  have hp : (0:ℝ)<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have hh := Real.log_le_sub_one_of_pos (show (0:ℝ)<(k:ℝ)/1048576 by positivity)
  rw [Real.log_div (ne_of_gt hp) (by norm_num)] at hh
  have hK : Real.log (1048576:ℝ) = 20*Real.log 2 := by
    rw [show (1048576:ℝ)=2^20 by norm_num,Real.log_pow]
    norm_num
  have h2 := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  rw [hK] at hh
  linarith

theorem log_constant_bound : Real.log (771147:ℝ) ≤ 20 := by
  have hh := Real.log_le_log (by norm_num : (0:ℝ)<771147)
    (show (771147:ℝ)≤2^20 by norm_num)
  rw [Real.log_pow] at hh
  norm_num at hh
  have h2 := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  linarith

theorem improved_log_gap (k c R : Nat) (hk : 1048576≤k)
    (hc : 0<c) (hRpos : 0<R)
    (hheight : 65^(2*k)≤c*k^2)
    (hR : R≤771147*k*65^k*5^(2*k)) :
    Real.log (R:ℝ) < (1107/1250:ℝ)*Real.log (c:ℝ) := by
  have hkpos : (0:ℝ)<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have hcpos : (0:ℝ)<(c:ℝ) := by exact_mod_cast hc
  have hrpos : (0:ℝ)<(R:ℝ) := by exact_mod_cast hRpos
  have hh : (65:ℝ)^(2*k) ≤ (c:ℝ)*(k:ℝ)^2 := by exact_mod_cast hheight
  have hr : (R:ℝ) ≤ 771147*(k:ℝ)*65^k*5^(2*k) := by exact_mod_cast hR
  have hl := Real.log_le_log (show (0:ℝ)<65^(2*k) by positivity) hh
  rw [Real.log_pow,Real.log_mul (ne_of_gt hcpos) (by positivity),Real.log_pow] at hl
  have hu := Real.log_le_log hrpos hr
  rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (ne_of_gt hkpos),
      Real.log_pow,Real.log_pow] at hu
  push_cast at hl hu
  norm_num at hl hu
  have hkR : (1048576:ℝ)≤(k:ℝ) := by exact_mod_cast hk
  have hklog := log_k_bound k hk
  have hpoly : 3464*Real.log (k:ℝ)+1250*Real.log 771147 < (k:ℝ)/4 := by
    linarith [log_constant_bound]
  have hm := mul_lt_mul_of_pos_left log_margin hkpos
  linarith

noncomputable def Hopt : Nat :=
  OAI.NumberTheory.ABC.Effective.heightThreshold (143/1250:ℝ)

theorem hard_optimized_upper (n : Nat) (hn : max 2097152 Hopt≤n) :
    hard n ≠ 0 := by
  intro hz
  have he := zero_even n hz
  let k := n/2
  have hn2 : n=2*k := by dsimp [k]; omega
  have hk : 1048576≤k := by omega
  have hz2 : hard (2*k)=0 := by rw [← hn2]; exact hz
  obtain ⟨a,b,c,ha,hb,hab,hcop,hheight,hheight2,hR⟩ :=
    sharper_triple k (by omega) hz2
  have hc : 0<c := by omega
  have hr : 0<abcRad (a*b*c) := by
    rw [show abcRad (a*b*c) = UniqueFactorizationMonoid.radical (a*b*c) by
      exact (Nat.radical_eq_prod_primeFactors (n := a*b*c)).symm]
    exact Nat.radical_pos _
  have gap := improved_log_gap k c (abcRad (a*b*c)) hk hc hr hheight2 hR
  have hnH : Hopt≤2*k := by omega
  have hpow : 4^Hopt≤4^(2*k) := by
    obtain ⟨j,hj⟩ : ∃ j : Nat, 2*k=Hopt+j := ⟨2*k-Hopt,by omega⟩
    rw [hj,Nat.pow_add]
    have J : 1≤4^j := Nat.one_le_pow _ _ (by decide)
    simpa using Nat.mul_le_mul_left (4^Hopt) J
  have hp : (4:ℝ)^Hopt≤(c:ℝ) := by exact_mod_cast (Nat.le_trans hpow hheight)
  have h4 : 1≤Real.log (4:ℝ) := by
    rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow]
    have h2 := Real.log_two_gt_d9
    norm_num at *
    linarith
  have hlog : (Hopt:ℝ)≤Real.log c := by
    calc
      _ ≤ (Hopt:ℝ)*Real.log 4 := by
        simpa using mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg Hopt : (0:ℝ)≤Hopt)
      _ = Real.log ((4:ℝ)^Hopt) := by rw [Real.log_pow]
      _ ≤ _ := Real.log_le_log (by positivity) hp
  have habc := OAI.NumberTheory.ABC.Effective.log_radical_bound
    (143/1250:ℝ) (by norm_num) (by norm_num) a b c ha hb hab hcop hlog
  norm_num at habc
  linarith

end DOAMOptimizedABC
#print axioms DOAMOptimizedABC.sharper_triple
#print axioms DOAMOptimizedABC.numeric_margin
#print axioms DOAMOptimizedABC.improved_log_gap
#print axioms DOAMOptimizedABC.hard_optimized_upper

namespace DOAMOptimizedABC
open GlobalSeparation DOAMEffectiveABC

noncomputable def Htight : Nat :=
  OAI.NumberTheory.ABC.Effective.heightThreshold (80/699:ℝ)

theorem integerThresholdTight (a b c : Nat) (ha : 0<a) (hb : 0<b)
    (hadd : a+b=c) (hcop : a.gcd b=1) (hh : 4^Htight≤c) :
    c^619 < (abcRad (a*b*c))^699 := by
  have hc : 0<(c:ℝ) := by exact_mod_cast (show 0<c by omega)
  have hr : 0<(abcRad (a*b*c):ℝ) := by
    rw [show abcRad (a*b*c) = UniqueFactorizationMonoid.radical (a*b*c) by
      exact (Nat.radical_eq_prod_primeFactors (n := a*b*c)).symm]
    exact_mod_cast Nat.radical_pos (a*b*c)
  have hp : (4:ℝ)^Htight≤(c:ℝ) := by exact_mod_cast hh
  have h4 : 1≤Real.log 4 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    have h2 := Real.log_two_gt_d9
    norm_num at *
    linarith
  have hlog : (Htight:ℝ)≤Real.log c := by
    calc
      _ ≤ (Htight:ℝ)*Real.log 4 := by
        simpa using mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg Htight : (0:ℝ)≤Htight)
      _ = Real.log ((4:ℝ)^Htight) := by rw [Real.log_pow]
      _ ≤ _ := Real.log_le_log (by positivity) hp
  have habc := OAI.NumberTheory.ABC.Effective.log_radical_bound
    (80/699:ℝ) (by norm_num) (by norm_num) a b c ha hb hadd hcop hlog
  by_contra hn
  have hle : (abcRad (a*b*c):ℝ)^699 ≤ (c:ℝ)^619 := by
    exact_mod_cast (Nat.le_of_not_gt hn)
  have hlogs := Real.log_le_log (pow_pos hr _) hle
  rw [Real.log_pow,Real.log_pow] at hlogs
  norm_num at habc hlogs
  linarith

theorem hard_tight_upper (n : Nat) (hn : max 2147483648 Htight≤n) :
    hard n ≠ 0 :=
  DOAMUpperTight.hard_upper_from_tight_abc abcRad actualRadicalLaws Htight
    integerThresholdTight n hn

end DOAMOptimizedABC
#print axioms DOAMOptimizedABC.integerThresholdTight
#print axioms DOAMOptimizedABC.hard_tight_upper
