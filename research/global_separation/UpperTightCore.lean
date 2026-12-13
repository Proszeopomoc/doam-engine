import HardABCBridge
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
namespace DOAMUpperTight
open GlobalSeparation

set_option exponentiation.threshold 6000 in
theorem ratio_margin : 2001*5^1398 < (2000:Nat)*65^539 := by decide

set_option exponentiation.threshold 6000 in
theorem block_margin : 2*2000^2000 ≤ (2001:Nat)^2000 := by decide

theorem dyadic_absorb (b : Nat) (hb : 30≤b) :
    2000*(13980+1937*(b+1)+1)≤2^b := by
  obtain ⟨j,hj⟩ : ∃ j : Nat, b=30+j := ⟨b-30,by omega⟩
  subst b
  clear hb
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 30+(j+1)=(30+j)+1 by omega,Nat.pow_succ]
    omega

theorem polynomial_absorb (k : Nat) (hk : 1073741824≤k) :
    771147^699*k^1937 < (2:Nat)^(k/2000) := by
  have hn : k≠0 := by omega
  let b := k.log2
  have hb : 30≤b := (Nat.le_log2 hn).mpr (by exact hk)
  have hlo : 2^b≤k := (Nat.le_log2 hn).mp (Nat.le_refl b)
  have hhi : k<2^(b+1) := (Nat.log2_lt hn).mp (by omega)
  have H := Nat.le_trans (dyadic_absorb b hb) hlo
  have ht : 13980+1937*(b+1)+1≤k/2000 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<2000)).mpr
    simpa [Nat.mul_comm] using H
  have C : 771147^699 ≤ (2:Nat)^13980 := by
    have H := Nat.pow_le_pow_left (by decide : 771147≤(2:Nat)^20) 699
    rw [← Nat.pow_mul] at H
    exact H
  have K : k^1937 ≤ (2:Nat)^((b+1)*1937) := by
    have H := Nat.pow_le_pow_left (Nat.le_of_lt hhi) 1937
    rw [← Nat.pow_mul] at H
    exact H
  calc
    _ ≤ 2^13980*2^((b+1)*1937) := Nat.mul_le_mul C K
    _ = 2^(13980+(b+1)*1937) := by rw [Nat.pow_add]
    _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)

theorem block_growth (k : Nat) : 2000^k*2^(k/2000)≤(2001:Nat)^k := by
  let t := k/2000
  let s := k%2000
  have h : k=2000*t+s := (Nat.div_add_mod k 2000).symm
  have H := Nat.pow_le_pow_left block_margin t
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul] at H
  have P := Nat.pow_le_pow_left (by decide : 2000≤2001) s
  calc
    _ = (2^t*2000^(2000*t))*2000^s := by
      change 2000^k*2^t=_
      conv => lhs; lhs; rw [h,Nat.pow_add]
      ac_rfl
    _ ≤ 2001^(2000*t)*2001^s := Nat.mul_le_mul H P
    _ = _ := by rw [← Nat.pow_add,← h]

theorem exponential_margin (k : Nat) (hk : 1073741824≤k) :
    771147^699*k^1937*(5^1398)^k < (65^539)^k := by
  have F := Nat.pow_lt_pow_left ratio_margin (show k≠0 by omega)
  rw [Nat.mul_pow,Nat.mul_pow] at F
  have B := Nat.mul_le_mul_right ((5^1398)^k) (block_growth k)
  have H : 2000^k*(2^(k/2000)*(5^1398)^k)<2000^k*(65^539)^k := by
    rw [← Nat.mul_assoc]
    exact Nat.lt_of_le_of_lt B F
  have G := Nat.lt_of_mul_lt_mul_left H
  have A := Nat.mul_lt_mul_of_pos_right (polynomial_absorb k hk)
    (show 0<(5^1398)^k by exact Nat.pow_pos (Nat.pow_pos (by decide)))
  exact Nat.lt_trans A G

theorem radical_gap_tight (k c R : Nat) (hk : 1073741824≤k)
    (hc : 65^(2*k)≤c*k^2) (hR : R≤771147*k*65^k*5^(2*k)) :
    R^699<c^619 := by
  have P : R^699*k^1238 ≤
      (771147^699*k^1937*(5^1398)^k)*(65^k)^699 := by
    have H := Nat.mul_le_mul_right (k^1238) (Nat.pow_le_pow_left hR 699)
    rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow] at H
    have E : ((5:Nat)^(2*k))^699 = (5^1398)^k := by
      rw [← Nat.pow_mul,← Nat.pow_mul]
      congr 1
      omega
    rw [E] at H
    have J : k^699*k^1238=k^1937 := by rw [← Nat.pow_add]
    calc
      _ ≤ _ := H
      _ = _ := by rw [← J]; ac_rfl
  have G := Nat.mul_lt_mul_of_pos_right (exponential_margin k hk)
      (Nat.pow_pos (Nat.pow_pos (by decide : 0<(65:Nat))) : 0<(65^k)^699)
  have E : (65^539)^k*(65^k)^699=(65^(2*k))^619 := by
    rw [← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add,← Nat.pow_mul]
    congr 1
    omega
  rw [E] at G
  have C := Nat.pow_le_pow_left hc 619
  rw [Nat.mul_pow] at C
  have F : (k^2)^619=k^1238 := by rw [← Nat.pow_mul]
  rw [F] at C
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt P G) C)

end DOAMUpperTight
#print axioms DOAMUpperTight.ratio_margin
#print axioms DOAMUpperTight.block_margin
#print axioms DOAMUpperTight.polynomial_absorb
#print axioms DOAMUpperTight.exponential_margin
#print axioms DOAMUpperTight.radical_gap_tight

namespace DOAMUpperTight
open GlobalSeparation

theorem sharper_triple (rad : Nat → Nat) (laws : RadicalLaws rad) (k : Nat) (hk : 1024 ≤ k) (hz : hard (2*k)=0) :
    ∃ a b c : Nat, 0<a ∧ 0<b ∧ a+b=c ∧ a.gcd b=1 ∧
      4^(2*k)≤c ∧ 65^(2*k)≤c*k^2 ∧
      rad (a*b*c)≤771147*k*65^k*5^(2*k) := by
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
  have HradC : rad C ≤ 13*N := by
    rw [hCN]
    have H := laws.mul_le (13^(2*k)) N (Nat.pow_pos (by decide)) hN
    exact Nat.le_trans H (Nat.mul_le_mul (laws.thirteen_pow_le _) (laws.self_le N hN))
  have Hrad : rad (a*b*c) ≤ 771147*k*65^k*5^(2*k) := by
    calc
      _ ≤ rad ((k*k)*(w*w)*C) := laws.dvd_le _ _ (Nat.mul_pos (Nat.mul_pos Hkw Hww) hCpos) hdvd
      _ ≤ rad ((k*k)*(w*w))*rad C := laws.mul_le _ _ (Nat.mul_pos Hkw Hww) hCpos
      _ ≤ (rad (k*k)*rad (w*w))*rad C :=
        Nat.mul_le_mul_right _ (laws.mul_le _ _ Hkw Hww)
      _ ≤ (k*w)*(13*N) :=
        Nat.mul_le_mul (Nat.mul_le_mul (laws.square_le k (by omega)) (laws.square_le w hw)) HradC
      _ ≤ (k*(39*65^k))*(13*(1521*5^(2*k))) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hwb) (Nat.mul_le_mul_left _ hNhi)
      _ = _ := by grind
  exact ⟨a,b,c,ha,hb,hab,hcop,height_at_zero k c Hheight,Hheight,Hrad⟩

theorem hard_upper_from_tight_abc (rad : Nat → Nat) (laws : RadicalLaws rad) (H : Nat)
    (abc : ∀ a b c : Nat, 0<a → 0<b → a+b=c → a.gcd b=1 →
      4^H≤c → c^619<(rad (a*b*c))^699)
    (n : Nat) (hn : max 2147483648 H≤n) : hard n ≠ 0 := by
  intro hz
  have he := zero_even n hz
  let k := n/2
  have hn2 : n=2*k := by dsimp [k]; omega
  have hk : 1073741824≤k := by omega
  have hz2 : hard (2*k)=0 := by rw [← hn2]; exact hz
  obtain ⟨a,b,c,ha,hb,hab,hcop,hheight,hheight2,hR⟩ :=
    sharper_triple rad laws k (by omega) hz2
  have gap := radical_gap_tight k c (rad (a*b*c)) hk hheight2 hR
  have Hle : H≤2*k := by omega
  have hp : 4^H≤4^(2*k) := Nat.pow_le_pow_right (by decide) Hle
  exact Nat.lt_asymm gap (abc a b c ha hb hab hcop (Nat.le_trans hp hheight))

end DOAMUpperTight
#print axioms DOAMUpperTight.sharper_triple
#print axioms DOAMUpperTight.hard_upper_from_tight_abc
