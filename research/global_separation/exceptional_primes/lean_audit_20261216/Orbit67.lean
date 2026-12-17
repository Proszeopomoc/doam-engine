import ZeroExclusion
namespace Orbit67
open GlobalSeparation DOAMFinitePrefix ZeroPhase PhaseBridge
set_option maxHeartbeats 3000000
theorem forced (n : Nat) (hz : hard n=0) : n%67=19 := by
 have h := (zero_phase n hz).1
 have h120 : n%120=4 := (Nat.mod_mod_of_dvd n (show 120 ∣ 240 by decide)).symm.trans (by rw [h])
 have h16 : n%16=4 := (Nat.mod_mod_of_dvd n (show 16 ∣ 240 by decide)).symm.trans (by rw [h])
 have h24 : n%24=4 := (Nat.mod_mod_of_dvd n (show 24 ∣ 240 by decide)).symm.trans (by rw [h])
 have r11 := fromOffset n 11 488 7 (by decide)
   (force n hz 11 120 4 488 (by decide) h120 (by native_decide) (by native_decide) (by native_decide)) (by native_decide)
 have r17 := fromOffset n 17 542 2 (by decide)
   (force n hz 17 16 4 542 (by decide) h16 (by native_decide) (by native_decide) (by native_decide)) (by native_decide)
 have h264 := joinRes n 24 11 4 7 264 172 h24 r11 (by decide) (by decide) (by decide) (by native_decide)
 have h4488 := joinRes n 264 17 172 2 4488 172 h264 r17 (by decide) (by decide) (by decide) (by native_decide)
 exact fromOffset n 67 1120 19 (by decide)
   (force n hz 67 4488 172 1120 (by decide) h4488 (by native_decide) (by native_decide) (by native_decide)) (by native_decide)

theorem old_fails : PhaseBridge.audit 1002857 = false := by native_decide
def good (p _d i : Nat) (x y : G) : Bool :=
 value p x y != 0 || (4+240*i)%67 != 19
def run (p d : Nat) (s t : G) (k : Nat) (x y : G) : Nat → Bool
 | 0 => decide (x=state p a 0) && decide (y=state p b 0)
 | r+1 => if good p d k x y then
    run p d s t (k+1) (advance p x s) (advance p y t) r else false

def pass (p d k r : Nat) :=
 run p d (mgp p a 240) (mgp p b 240) k (state p a k) (state p b k) r = true
theorem sound (p d k r : Nat) (h : pass p d k r) :
 (state p a (k+r)=state p a 0 ∧ state p b (k+r)=state p b 0) ∧
 ∀ i, k ≤ i → i<k+r → good p d i (state p a i) (state p b i)=true := by
 induction r generalizing k with
 | zero =>
   simp [pass,run] at h
   exact ⟨h,by intros; omega⟩
 | succ r ih =>
   simp only [pass,run,advance_eq] at h
   split at h
   next g =>
     have t := ih (k+1) h
     rw [show k+r.succ=k+1+r by omega]
     refine ⟨t.1,?_⟩
     intro i lo hi
     by_cases e : k=i
     · subst i; exact g
     exact t.2 i (by omega) hi
   next => contradiction


theorem fresh : pass 1002857 125357 0 125357 := by unfold pass; native_decide
theorem excluded (w : Nat) (hz : hard (4+240*w)=0) : ¬ 1002857 ∣ w := by
 intro hd
 have S := sound _ _ _ _ fresh
 rw [Nat.zero_add] at S
 have g := S.2 (w%125357) (Nat.zero_le _) (Nat.mod_lt _ (by decide))
 have v := hit _ w hz hd
 rw [cycle _ _ w a S.1.1,cycle _ _ w b S.1.2] at v
 have h : (4+240*(w%125357))%67=19 := by
   rw [Nat.add_mod,Nat.mul_mod,Nat.mod_mod_of_dvd _ (show 67 ∣ 125357 by decide),← Nat.mul_mod,← Nat.add_mod]
   exact forced _ hz
 simp [good,v,h] at g
#print axioms excluded
end Orbit67