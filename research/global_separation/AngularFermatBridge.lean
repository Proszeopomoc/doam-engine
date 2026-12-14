import ArchiveCRTCore
import FastModCore

/-! Finite angular-scale bridge for the actual New Hard recurrence.
Uses the previously proved Gaussian lifting and exact original readout.
No p-adic analytic limits and no extra axioms. -/
namespace DOAMAngularBridge
open DOAMLift
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

def correction (n : Nat) : Int :=
  68*(gp ⟨8,1⟩ n).re+8*(gp ⟨-4,7⟩ n).re-2*(gp ⟨-4,7⟩ n).im

theorem hard_correction (n : Nat) :
    GlobalSeparation.hard n=(n:Int)+correction n := by
  rw [← DOAMArchiveCRT.hard_readout]
  unfold DOAMPrimeLift.readout correction
  grind

theorem lifted_scalar_shift (p e S k : Nat) (hp : 0<p)
    (a : G) (s : Int) (h : Cong (p:Int) (gp a S) ⟨s,0⟩) :
    Cong ((p:Int)^(e+1)) (gp a (S*p^e*k)) ⟨s^(p^e*k),0⟩ := by
  have H := lift_powers p hp _ _ h e
  rw [← gp_multiple, DOAMArchiveCRT.scalar_gp] at H
  have J := cong_pow _ _ _ H k
  rw [← gp_multiple, DOAMArchiveCRT.scalar_gp, ← Int.pow_mul] at J
  exact J

theorem angular_shift_correction (p e S k n : Nat) (hp : 0<p)
    (s : Int)
    (ha : Cong (p:Int) (gp ⟨8,1⟩ S) ⟨s,0⟩)
    (hb : Cong (p:Int) (gp ⟨-4,7⟩ S) ⟨s,0⟩) :
    (p:Int)^(e+1) ∣ correction (n+S*p^e*k)-s^(p^e*k)*correction n := by
  have A := lifted_scalar_shift p e S k hp _ s ha
  have B := lifted_scalar_shift p e S k hp _ s hb
  have H := cong_mul _ _ _ _ _ (cong_refl _ (gp ⟨8,1⟩ n)) A
  have J := cong_mul _ _ _ _ _ (cong_refl _ (gp ⟨-4,7⟩ n)) B
  rw [← gp_add] at H J
  obtain ⟨x,y,hx,hy⟩ := H
  obtain ⟨z,w,hz,hw⟩ := J
  simp only [mul, Int.mul_zero, Int.sub_zero, Int.add_zero] at hx hy hz hw
  refine ⟨68*x+8*z-2*w,?_⟩
  unfold correction
  rw [hx,hz,hw]
  grind

theorem angular_zero_bridge (p e S k n : Nat) (hp : 0<p)
    (s : Int)
    (ha : Cong (p:Int) (gp ⟨8,1⟩ S) ⟨s,0⟩)
    (hb : Cong (p:Int) (gp ⟨-4,7⟩ S) ⟨s,0⟩)
    (hz : GlobalSeparation.hard (n+S*p^e*k)=0) :
    (p:Int)^(e+1) ∣ ((n+S*p^e*k:Nat):Int)+s^(p^e*k)*correction n := by
  obtain ⟨v,hv⟩ := angular_shift_correction p e S k n hp s ha hb
  rw [hard_correction] at hz
  exact ⟨-v,by grind⟩

-- A first-order scalar expansion derived from the existing Gaussian proof.
theorem scalar_first_order (q z : Int) (n : Nat) (hn : 0<n) :
    ∃ v : Int, (1+q*z)^n=1+(n:Int)*q*z+q*q*v := by
  obtain ⟨v,w,hv,hw⟩ := pow_linear_delta ⟨1,0⟩ ⟨z,0⟩ q (n-1)
  have he : n-1+1=n := by omega
  simp only [Int.mul_zero,Int.add_zero,DOAMArchiveCRT.scalar_gp,
    Int.one_pow,mul,Int.one_mul,Int.zero_mul,Int.sub_zero] at hv
  rw [he] at hv
  exact ⟨v,hv⟩

theorem scalar_scale_fermat (p e k : Nat) (hp : 0<p) (s : Int)
    (h : (p:Int) ∣ s^(p-1)-1) :
    (p:Int)^(e+1) ∣ (s^(p^e*k))^(p-1)-1 := by
  obtain ⟨z,hz⟩ := h
  have h0 : Cong (p:Int) ⟨s^(p-1),0⟩ one :=
    ⟨z,0,by simp [one]; grind,by simp [one]⟩
  have H := lift_powers p hp _ _ h0 e
  rw [DOAMArchiveCRT.scalar_gp,gp_one] at H
  have J := cong_pow _ _ _ H k
  rw [DOAMArchiveCRT.scalar_gp,gp_one] at J
  obtain ⟨w,v,hw,hv⟩ := J
  have he : (((s^(p-1))^(p^e))^k)=(s^(p^e*k))^(p-1) := by
    simp only [← Int.pow_mul]
    rw [show (p-1)*p^e*k=p^e*k*(p-1) by ac_rfl]
  simp only [one] at hw
  rw [he] at hw
  exact ⟨w,by grind⟩

-- No division by 4 and no normalized p-adic element are needed.
-- This is the exact scaled Fermat quotient modulo p^(e+1).
theorem scaled_fermat_from_product (p e : Nat) (hp : 2≤p)
    (hodd : p%2=1) (he : 0<e) (j R D c : Int)
    (hj : (p:Int)^e ∣ j)
    (hR : (p:Int)^(e+1) ∣ R^(p-1)-1)
    (hz : (p:Int)^(e+1) ∣ R*D+c*(1+12*j)) :
    (p:Int)^(e+1) ∣ D^(p-1)-c^(p-1)*(1-12*j) := by
  let q : Int := (p:Int)^e
  let m : Int := (p:Int)^(e+1)
  have hm : m=(p:Int)*q := by dsimp [m,q]; rw [Int.pow_succ]; grind
  have hq : q=(p:Int)*(p:Int)^(e-1) := by
    dsimp [q]
    have h : e-1+1=e := by omega
    calc
      (p:Int)^e = (p:Int)^(e-1+1) := by rw [h]
      _ = (p:Int)*(p:Int)^(e-1) := by rw [Int.pow_succ]; grind
  obtain ⟨t,ht⟩ := hj
  change j=q*t at ht
  obtain ⟨v,hv⟩ := scalar_first_order q (12*t) (p-1) (by omega)
  have hc : ((p-1:Nat):Int)=(p:Int)-1 := by omega
  have hlin : (1+12*j)^(p-1)=1-12*j+m*(12*t+(p:Int)^(e-1)*v) := by
    have H : 1+12*j=1+q*(12*t) := by rw [ht]; grind
    rw [H,hv,hc]
    grind
  obtain ⟨w,hw⟩ := hR
  change R^(p-1)-1=m*w at hw
  obtain ⟨z,hz⟩ := hz
  change R*D+c*(1+12*j)=m*z at hz
  have hcong : Cong m ⟨R*D,0⟩ ⟨-(c*(1+12*j)),0⟩ :=
    ⟨z,0,by grind,by simp⟩
  have H := cong_pow _ _ _ hcong (p-1)
  rw [DOAMArchiveCRT.scalar_gp,DOAMArchiveCRT.scalar_gp] at H
  obtain ⟨a,b,ha,hb⟩ := H
  have hsign : (-(c*(1+12*j)))^(p-1)=(c*(1+12*j))^(p-1) := by
    have hh : p-1=2*(p/2) := by omega
    rw [hh,Int.pow_mul,Int.pow_mul]
    have H2 : (-(c*(1+12*j)))^2=(c*(1+12*j))^2 := by
      simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]
      grind
    rw [H2]
  simp only at ha
  rw [hsign,Int.mul_pow,Int.mul_pow,hlin] at ha
  change m ∣ D^(p-1)-c^(p-1)*(1-12*j)
  refine ⟨c^(p-1)*(12*t+(p:Int)^(e-1)*v)+a-w*D^(p-1),?_⟩
  grind

-- Integration with the exact original sequence, not an arbitrary sum.
-- S is an angular period in the j coordinate; r is any representative
-- such that the actual j differs by S*p^e*k.
theorem hard_angular_fermat (p e S k r j : Nat) (hp : 2≤p)
    (hodd : p%2=1) (he : 0<e)
    (hindex : j=r+S*p^e*k) (hj : p^e ∣ j)
    (s : Int)
    (ha : Cong (p:Int) (gp ⟨8,1⟩ (48*S)) ⟨s,0⟩)
    (hb : Cong (p:Int) (gp ⟨-4,7⟩ (48*S)) ⟨s,0⟩)
    (hs : (p:Int) ∣ s^(p-1)-1)
    (hz : GlobalSeparation.hard (4+48*j)=0) :
    (p:Int)^(e+1) ∣
      (correction (4+48*r))^(p-1)-4^(p-1)*(1-12*(j:Int)) := by
  have Hn : 4+48*j=(4+48*r)+(48*S)*p^e*k := by rw [hindex]; grind
  have hz' : GlobalSeparation.hard ((4+48*r)+(48*S)*p^e*k)=0 := by
    rw [← Hn]; exact hz
  have H := angular_zero_bridge p e (48*S) k (4+48*r) (by omega) s ha hb hz'
  rw [← Hn] at H
  have H' : (p:Int)^(e+1) ∣ s^(p^e*k)*correction (4+48*r)+4*(1+12*(j:Int)) := by
    obtain ⟨v,hv⟩ := H
    refine ⟨v,?_⟩
    push_cast at hv
    grind
  have hj' : (p:Int)^e ∣ (j:Int) := by
    have H := Int.ofNat_dvd.mpr hj
    simpa only [Int.natCast_pow] using H
  exact scaled_fermat_from_product p e hp hodd he (j:Int)
    (s^(p^e*k)) (correction (4+48*r)) 4 hj'
    (scalar_scale_fermat p e k (by omega) s hs) H'


-- Exact depth without invoking a p-adic valuation function.
-- The explicit Bezout witness is the ordinary invertibility of 12*4^(p-1)
-- modulo p^(e+1), automatic for primes p>3.
theorem scaled_fermat_exact_depth (p e : Nat) (j T : Int)
    (hj : (p:Int)^e ∣ j) (hn : ¬ (p:Int)^(e+1) ∣ j)
    (hunit : ∃ a b : Int,
      a*(12*(4:Int)^(p-1))+b*(p:Int)^(e+1)=1)
    (hf : (p:Int)^(e+1) ∣ T^(p-1)-4^(p-1)*(1-12*j)) :
    (p:Int)^e ∣ T^(p-1)-4^(p-1) ∧
      ¬ (p:Int)^(e+1) ∣ T^(p-1)-4^(p-1) := by
  let q : Int := (p:Int)^e
  let m : Int := (p:Int)^(e+1)
  let K : Int := 4^(p-1)
  let F : Int := T^(p-1)-K
  have hm : m=q*(p:Int) := by dsimp [m,q]; rw [Int.pow_succ]
  obtain ⟨t,ht⟩ := hj
  change j=q*t at ht
  obtain ⟨z,hz⟩ := hf
  have hf' : F+12*K*j=m*z := by dsimp [F,K,m]; grind
  change q ∣ F ∧ ¬ m ∣ F
  refine ⟨⟨(p:Int)*z-12*K*t,by grind⟩,?_⟩
  intro H
  obtain ⟨w,hw⟩ := H
  obtain ⟨a,b,hab⟩ := hunit
  change a*(12*K)+b*m=1 at hab
  apply hn
  change m ∣ j
  exact ⟨a*(z-w)+b*j,by grind⟩

-- Use the remainder of j/p^e modulo the angular period. This is
-- an actual bounded representative, with no search over full indices.
theorem hard_angular_small_representative
    (p e S j : Nat) (hp : 2≤p) (hodd : p%2=1)
    (he : 0<e) (hS : 0<S) (hj : p^e ∣ j)
    (s : Int)
    (ha : Cong (p:Int) (gp ⟨8,1⟩ (48*S)) ⟨s,0⟩)
    (hb : Cong (p:Int) (gp ⟨-4,7⟩ (48*S)) ⟨s,0⟩)
    (hs : (p:Int) ∣ s^(p-1)-1)
    (hz : GlobalSeparation.hard (4+48*j)=0) :
    ∃ r : Nat, r<S*p^e ∧ p^e ∣ r ∧
      (p:Int)^(e+1) ∣
        (correction (4+48*r))^(p-1)-4^(p-1)*(1-12*(j:Int)) := by
  obtain ⟨t,ht⟩ := hj
  let r := p^e*(t%S)
  let k := t/S
  have H := Nat.mod_add_div t S
  have hi : j=r+S*p^e*k := by dsimp [r,k]; grind
  have hpos : 0<p^e := Nat.pow_pos (by omega)
  have hr : r<S*p^e := by
    have Hlt := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt t hS) hpos
    simpa [r,Nat.mul_comm] using Hlt
  exact ⟨r,hr,⟨t%S,rfl⟩,
    hard_angular_fermat p e S k r j hp hodd he hi ⟨t,ht⟩ s ha hb hs hz⟩

theorem hard_angular_exact_depth
    (p e S j : Nat) (hp : 2≤p) (hodd : p%2=1)
    (he : 0<e) (hS : 0<S) (hj : p^e ∣ j)
    (hn : ¬ p^(e+1) ∣ j)
    (s : Int)
    (ha : Cong (p:Int) (gp ⟨8,1⟩ (48*S)) ⟨s,0⟩)
    (hb : Cong (p:Int) (gp ⟨-4,7⟩ (48*S)) ⟨s,0⟩)
    (hs : (p:Int) ∣ s^(p-1)-1)
    (hunit : ∃ a b : Int,
      a*(12*(4:Int)^(p-1))+b*(p:Int)^(e+1)=1)
    (hz : GlobalSeparation.hard (4+48*j)=0) :
    ∃ r : Nat, r<S*p^e ∧ p^e ∣ r ∧
      (p:Int)^(e+1) ∣
        (correction (4+48*r))^(p-1)-4^(p-1)*(1-12*(j:Int)) ∧
      (p:Int)^e ∣ (correction (4+48*r))^(p-1)-4^(p-1) ∧
      ¬ (p:Int)^(e+1) ∣ (correction (4+48*r))^(p-1)-4^(p-1) := by
  obtain ⟨r,hr,hd,hf⟩ :=
    hard_angular_small_representative p e S j hp hodd he hS hj s ha hb hs hz
  have hj' : (p:Int)^e ∣ (j:Int) := by
    have H := Int.ofNat_dvd.mpr hj
    simpa only [Int.natCast_pow] using H
  have hn' : ¬ (p:Int)^(e+1) ∣ (j:Int) := by
    intro H
    apply hn
    apply Int.ofNat_dvd.mp
    simpa only [Int.natCast_pow] using H
  exact ⟨r,hr,hd,hf,scaled_fermat_exact_depth p e (j:Int)
    (correction (4+48*r)) hj' hn' hunit hf⟩


-- Coprimality removes the p-power from the exponent. It does NOT
-- imply that the remaining cofactor is divisible or not divisible by d.
theorem order_cancel_prime_power (p d t e : Nat)
    (hc : Nat.Coprime d p) : d ∣ p^e*t ↔ d ∣ t := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.pow_succ, show p^e*p*t=p*(p^e*t) by ac_rfl]
    constructor
    · intro h
      exact ih.mp (hc.dvd_of_dvd_mul_left h)
    · intro h
      obtain ⟨k,hk⟩ := ih.mpr h
      exact ⟨p*k,by rw [hk]; ac_rfl⟩

def orderAuditReadout (q : Int) (n : Nat) : Int :=
  ((n:Int)+68*(DOAMFastMod.fastG q ⟨8,1⟩ n).re+
    2*(GlobalSeparation.mul ⟨4,1⟩ (DOAMFastMod.fastG q ⟨-4,7⟩ n)).re)%q

theorem order_audit_readout_correct (q : Int) (n : Nat) :
    orderAuditReadout q n=GlobalSeparation.hard n%q := by
  rw [← DOAMFinitePrefix.mhard_correct]
  simp only [orderAuditReadout,DOAMFinitePrefix.mhard,DOAMFastMod.fastG_correct,
    DOAMFinitePrefix.mgp_correct]

-- The counterexample concerns LOCAL congruences, NOT an actual zero.
-- p=10007, theta=(-5+12*i)/13 represented by (5388,3080).
theorem order_suggestion_local_witness :
    let j : Nat := 11426053302681203335
    j%10007=0 ∧ j%100140049=93095121 ∧
    j%1300=435 ∧ j%7=2 ∧ j%17=12 ∧
    GlobalSeparation.hard (4+48*j)%100140049=0 ∧
    DOAMFastMod.fastG 10007 ⟨5388,3080⟩ (48*j)=⟨3992,7851⟩ := by
  dsimp only
  rw [← order_audit_readout_correct]
  decide +kernel

theorem order_suggestion_theta_coordinates :
    (13*5388:Int)%10007=(-5:Int)%10007 ∧
    (13*3080:Int)%10007=(12:Int)%10007 ∧
    (5388^2+3080^2:Int)%10007=1 ∧
    DOAMFastMod.fastG 10007 ⟨5388,3080⟩ 139=⟨1,0⟩ ∧
    (⟨5388,3080⟩:GlobalSeparation.G)≠⟨1,0⟩ := by decide +kernel

-- Elementary trial-division certificates for the two primes used.
-- This statement checks all divisors through floor(sqrt(p)).
theorem order_suggestion_trial_division :
    (List.range 101).all (fun n => decide (n<2 ∨ 10007%n≠0))=true ∧
    (List.range 12).all (fun n => decide (n<2 ∨ 139%n≠0))=true ∧
    (100:Nat)^2<10007 ∧ 10007<101^2 ∧
    (11:Nat)^2<139 ∧ 139<12^2 := by decide +kernel

end DOAMAngularBridge

#print axioms DOAMAngularBridge.hard_correction
#print axioms DOAMAngularBridge.lifted_scalar_shift
#print axioms DOAMAngularBridge.angular_shift_correction
#print axioms DOAMAngularBridge.angular_zero_bridge
#print axioms DOAMAngularBridge.scalar_first_order
#print axioms DOAMAngularBridge.scalar_scale_fermat
#print axioms DOAMAngularBridge.scaled_fermat_from_product
#print axioms DOAMAngularBridge.hard_angular_fermat

#print axioms DOAMAngularBridge.scaled_fermat_exact_depth
#print axioms DOAMAngularBridge.hard_angular_small_representative
#print axioms DOAMAngularBridge.hard_angular_exact_depth

#print axioms DOAMAngularBridge.order_cancel_prime_power
#print axioms DOAMAngularBridge.order_audit_readout_correct
#print axioms DOAMAngularBridge.order_suggestion_local_witness
#print axioms DOAMAngularBridge.order_suggestion_theta_coordinates
#print axioms DOAMAngularBridge.order_suggestion_trial_division
