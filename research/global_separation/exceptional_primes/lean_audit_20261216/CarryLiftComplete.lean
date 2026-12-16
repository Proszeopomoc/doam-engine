import JacobianDyadic
import Mathlib.NumberTheory.Basic
import Mathlib.NumberTheory.Zsqrtd.Basic

namespace DOAMCarryLift
open DOAMJacobianDyadic
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
abbrev G := Zsqrtd (-1)
def A : G := ⟨8,1⟩
def B : G := ⟨-4,7⟩
def F (j : Nat) : Int := (4+48*j:Nat)+68*(A^(4+48*j)).re + 8*(B^(4+48*j)).re-2*(B^(4+48*j)).im

theorem gp_bridge (a b : Int) (n : Nat) :
  ((⟨a,b⟩ : G)^n).re=(gp a b n).1 ∧ ((⟨a,b⟩ : G)^n).im=(gp a b n).2 := by
  induction n with
  | zero => simp [gp]
  | succ n ih =>
    rw [pow_succ]
    constructor <;> simp [gp,Zsqrtd.re_mul,Zsqrtd.im_mul,ih.1,ih.2] <;> ring

theorem F_bridge (j : Nat) : F j = (4+48*j:Nat)+68*(gp (8:Int) 1 (4+48*j)).1+8*(gp (-4:Int) 7 (4+48*j)).1-2*(gp (-4:Int) 7 (4+48*j)).2 := by
  unfold F A B
  rw [(gp_bridge 8 1 _).1,(gp_bridge (-4) 7 _).1,(gp_bridge (-4) 7 _).2]

theorem component_dvd (m : Nat) (z : G) (hz : (m:G) ∣ z) :
    (m:Int) ∣ z.re ∧ (m:Int) ∣ z.im := by
  obtain ⟨w,hw⟩ := hz
  constructor
  · refine ⟨w.re,?_⟩
    rw [hw]
    simp [Zsqrtd.re_mul]
  · refine ⟨w.im,?_⟩
    rw [hw]
    simp [Zsqrtd.im_mul]

theorem pow_shift (a : G) (p T h d n : Nat) (hp : (p:G) ∣ a^(48*T)-1) :
    (p^(h+1):G) ∣ a^(n+48*T*p^h*d)-a^n := by
  have H := dvd_sub_pow_of_dvd_sub (R:=G) (p:=p) (a:=a^(48*T)) (b:=1) hp h
  simp only [one_pow] at H
  have H' : (p^(h+1):G) ∣ ((a^(48*T))^(p^h))^d-1 := by
    induction d with
    | zero => simp
    | succ d ih =>
      have E : ((a^(48*T))^(p^h))^(d+1)-1 = (((a^(48*T))^(p^h))^d-1)*((a^(48*T))^(p^h)) + (((a^(48*T))^(p^h))-1) := by
        rw [pow_succ]
        ring
      rw [E]
      exact dvd_add (dvd_mul_of_dvd_left ih _) H
  have E : a^(n+48*T*p^h*d)-a^n = a^n * (((a^(48*T))^(p^h))^d-1) := by
    rw [pow_add a n (48*T*p^h*d), pow_mul a (48*T*p^h) d, pow_mul a (48*T) (p^h)]
    ring
  rw [E]
  exact dvd_mul_of_dvd_right H' _

theorem shift (p T h d j : Nat) (ha : (p:G) ∣ A^(48*T)-1) (hb : (p:G) ∣ B^(48*T)-1) :
    (p:Int)^(h+1) ∣ F (j+T*p^h*d)-F j-(48*T*p^h*d:Nat) := by
  have Hn : 4+48*(j+T*p^h*d)=4+48*j+48*T*p^h*d := by ring
  have HA := component_dvd (p^(h+1)) _ (by simpa only [Nat.cast_pow] using pow_shift A p T h d (4+48*j) ha)
  have HB := component_dvd (p^(h+1)) _ (by simpa only [Nat.cast_pow] using pow_shift B p T h d (4+48*j) hb)
  have HA' : (p:Int)^(h+1) ∣ (A^(4+48*(j+T*p^h*d))).re-(A^(4+48*j)).re := by
    rw [Hn]; simpa using HA.1
  have HB' : (p:Int)^(h+1) ∣ (B^(4+48*(j+T*p^h*d))).re-(B^(4+48*j)).re := by
    rw [Hn]; simpa using HB.1
  have HC' : (p:Int)^(h+1) ∣ (B^(4+48*(j+T*p^h*d))).im-(B^(4+48*j)).im := by
    rw [Hn]; simpa using HB.2
  unfold F
  have E : (p:Int)^(h+1) ∣ 68*((A^(4+48*(j+T*p^h*d))).re-(A^(4+48*j)).re)+8*((B^(4+48*(j+T*p^h*d))).re-(B^(4+48*j)).re)-2*((B^(4+48*(j+T*p^h*d))).im-(B^(4+48*j)).im) := dvd_sub (dvd_add (dvd_mul_of_dvd_right HA' _) (dvd_mul_of_dvd_right HB' _)) (dvd_mul_of_dvd_right HC' _)
  convert E using 1 <;> push_cast <;> ring

#print axioms gp_bridge
#print axioms F_bridge
#print axioms component_dvd
#print axioms pow_shift
#print axioms shift
end DOAMCarryLift

namespace DOAMLiftDigit
set_option maxHeartbeats 2000000

theorem digit_exists (p a b v : Int) (hp : 0 < p) (hinv : p ∣ a*v-1) :
    ∃ d : Int, 0 ≤ d ∧ d < p ∧ p ∣ b+a*d := by
  let d := (-b*v)%p
  refine ⟨d,Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ hp,?_⟩
  obtain ⟨q,hq⟩ := hinv
  have hd : p ∣ (-b*v)-d := by
    apply Int.dvd_of_emod_eq_zero
    dsimp [d]
    rw [Int.sub_emod, Int.emod_emod, sub_self, Int.zero_emod]
  obtain ⟨r,hr⟩ := hd
  refine ⟨-b*q-a*r,?_⟩
  calc
    b+a*d = b+a*(-b*v)-a*(p*r) := by rw [←hr]; ring
    _ = p*(-b*q-a*r) := by nlinarith [congrArg (fun x : Int => b*x) hq]

#print axioms digit_exists
end DOAMLiftDigit

namespace DOAMCarryLift

theorem lift_exists (p T h j : Nat) (hp : 0 < p)
    (ha : (p:G) ∣ A^(48*T)-1) (hb : (p:G) ∣ B^(48*T)-1)
    (hz : (p:Int)^h ∣ F j) (v : Int) (hi : (p:Int) ∣ (48*T:Nat)*v-1) :
    Exists fun d : Nat => d < p ∧ (p:Int)^(h+1) ∣ F (j+T*p^h*d) := by
  obtain ⟨ b,hb0 ⟩ := hz
  obtain ⟨ d,hd0,hdp,hdv ⟩ := DOAMLiftDigit.digit_exists (p:Int) (48*T:Nat) b v (by exact_mod_cast hp) hi
  let k := d.toNat
  have hk : (k:Int)=d := Int.toNat_of_nonneg hd0
  have hkp : k<p := by omega
  refine ⟨ k,hkp,?_ ⟩
  have hs := shift p T h k j ha hb
  obtain ⟨ c,hc ⟩ := hdv
  have hlin : (p:Int)^(h+1) ∣ F j+(48*T*p^h*k:Nat) := by
    refine ⟨ c,?_ ⟩
    rw [hb0, pow_succ]
    push_cast
    have H : b+(48*(T:Int))* (k:Int)=(p:Int)*c := by
      rw [hk]
      push_cast at hc
      exact hc
    linear_combination (p:Int)^h * H
  have H := dvd_add hs hlin
  convert H using 1 <;> ring

#print axioms lift_exists
end DOAMCarryLift
namespace DOAMCarryLift

theorem lift_all (p T h j : Nat) (hp : 0 < p)
    (ha : (p:G) ∣ A^(48*T)-1) (hb : (p:G) ∣ B^(48*T)-1)
    (hz : (p:Int)^h ∣ F j) (v : Int) (hi : (p:Int) ∣ (48*T:Nat)*v-1)
    (r : Nat) : ∃ t : Nat, (p:Int)^(h+r) ∣ F (j+T*p^h*t) := by
  induction r with
  | zero => exact ⟨0, by simpa using hz⟩
  | succ r ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨d, hd, hn⟩ := lift_exists p T (h+r) (j+T*p^h*t) hp ha hb ht v hi
    refine ⟨t+p^r*d, ?_⟩
    have he : j+T*p^h*(t+p^r*d) = (j+T*p^h*t)+T*p^(h+r)*d := by rw [pow_add]; ring
    rw [he]
    exact hn

#print axioms lift_all
end DOAMCarryLift
