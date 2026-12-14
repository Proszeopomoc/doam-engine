import ArchiveCRTCore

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

end DOAMAngularBridge

#print axioms DOAMAngularBridge.hard_correction
#print axioms DOAMAngularBridge.lifted_scalar_shift
#print axioms DOAMAngularBridge.angular_shift_correction
#print axioms DOAMAngularBridge.angular_zero_bridge
#print axioms DOAMAngularBridge.scalar_first_order
#print axioms DOAMAngularBridge.scalar_scale_fermat
#print axioms DOAMAngularBridge.scaled_fermat_from_product
#print axioms DOAMAngularBridge.hard_angular_fermat
