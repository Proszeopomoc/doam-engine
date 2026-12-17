import PhaseBridge
namespace PhaseBridge
open GlobalSeparation DOAMFinitePrefix ZeroPhase
set_option maxHeartbeats 3000000
theorem advance_eq (p : Nat) (z : G) (k : Nat) :
 advance p (state p z k) (mgp p z 240) = state p z (k+1) := by
 have comm (u v : G) : mul u v = mul v u := by apply geq <;> simp [mul] <;> grind
 have plus (m n : Nat) : gp z (m+n)=mul (gp z m) (gp z n) := by
   induction n with
   | zero => apply geq <;> simp [gp,mul]
   | succ n ih =>
     rw [Nat.add_succ,gp,ih,gp]
     apply geq <;> simp [mul] <;> grind
 unfold advance state
 simp only [mgp_correct]
 rw [Nat.mul_succ,← Nat.add_assoc,plus (4+240*k) 240,modG_mul,comm,modG_mul,comm]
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

theorem cycle (p d w : Nat) (z : G) (h : state p z d=state p z 0) :
 state p z w=state p z (w%d) := by
 have mv (k : Nat) : state p z (k+d)=state p z k := by
   induction k with
   | zero => simpa using h
   | succ k ih => rw [Nat.succ_add,← advance_eq,ih,advance_eq]
 have t (j : Nat) : state p z (w%d+d*j)=state p z (w%d) := by
   induction j with
   | zero => simp
   | succ j ih => rw [Nat.mul_succ,← Nat.add_assoc,mv,ih]
 simpa only [Nat.mod_add_div] using t (w/d)

theorem hit (p w : Nat) (hz : hard (4+240*w)=0) (hd : p ∣ w) :
 value p (state p a w) (state p b w)=0 := by
 have H := mhard_correct p (4+240*w)
 rw [hz,Int.zero_emod] at H
 obtain ⟨j,hj⟩ := hd
 unfold mhard at H
 rw [Int.natCast_add,Int.natCast_mul] at H
 have E : (240:Int)*w=(p:Int)*(240*j) := by rw [hj,Int.natCast_mul]; grind
 change ((4+(240:Int)*w)+68*(state p a w).re+2*(mul ⟨4,1⟩ (state p b w)).re)%(p:Int)=0 at H
 rw [E,show ∀ x y : Int, 4+(p:Int)*(240*j)+x+y=4+x+y+(p:Int)*(240*j) from by intros; omega,
     Int.add_mul_emod_self_left] at H
 exact H

theorem compat (d w : Nat) (hz : hard (4+240*w)=0) :
 (4+240*(w%d))%(d.gcd 749)=157684%(d.gcd 749) := by
 obtain ⟨_,h7,h107⟩ := zero_phase _ hz
 have H := joinRes _ 7 107 2 73 749 (157684%749) h7 h107 (by decide) (by decide) (by decide) (by native_decide)
 have K := congrArg (fun x => x%(d.gcd 749)) H
 simp only [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right d 749)] at K
 rw [← K,Nat.add_mod,Nat.mul_mod,Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left d 749)]
 exact (by rw [← Nat.mul_mod,← Nat.add_mod])

theorem exclude_audited (p w : Nat) (hz : hard (4+240*w)=0) (hd : p ∣ w)
    (least : ∀ q : Nat, 1<q → q<p → ¬ q ∣ w) (H : audit p = true) : False := by
 simp only [audit,Bool.and_eq_true,decide_eq_true_eq] at H
 let d := PhaseAudit.width p
 have hd0 : 0<d := H.1.2.1
 have hdp : d<p := H.1.2.2
 have U : Nat.gcd (w%d) d=1 := by
   rw [← Nat.gcd_rec]
   have pos := Nat.gcd_pos_of_pos_left w hd0
   have le := Nat.le_of_dvd hd0 (Nat.gcd_dvd_left d w)
   apply Classical.byContradiction
   intro hn
   exact least (Nat.gcd d w) (by omega) (by omega) (Nat.gcd_dvd_right d w)
 have S := sound p d 0 d H.2
 rw [Nat.zero_add] at S
 have g := S.2 (w%d) (Nat.zero_le _) (Nat.mod_lt _ hd0)
 have v := hit p w hz hd
 rw [cycle p d w a S.1.1,cycle p d w b S.1.2] at v
 simp [good,v,U,compat d w hz] at g

theorem zero_excludes_list (n : Nat) (hz : hard n=0) :
 ∃ w : Nat, n=4+240*w ∧ ∀ p : Nat, p ∣ w →
   (∀ q : Nat, 1<q → q<p → ¬ q ∣ w) → p ∉ PhaseAudit.primes := by
 have h := (zero_phase n hz).1
 have e := Nat.mod_add_div n 240
 rw [h] at e
 refine ⟨n/240,e.symm,?_⟩
 intro p hp least
 intro member
 exact exclude_audited p (n/240) (by rw [e]; exact hz) hp least (List.all_eq_true.mp tested p member)
#print axioms zero_excludes_list
end PhaseBridge