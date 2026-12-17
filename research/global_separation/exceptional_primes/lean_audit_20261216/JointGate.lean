import JointPause
namespace Joint42
open GlobalSeparation ZeroPhase OrbitFormula
theorem coprime65 (k : Nat) : Nat.Coprime 65 (M k) := by
 induction k with
 | zero => decide
 | succ k ih => exact Nat.Coprime.mul_right (by decide : Nat.Coprime 65 42) ih
theorem jump_residues (k : Nat) (ne : r (k+1)≠r k) :
 r (k+1)%65 ≠ r k%65 := by
 obtain ⟨d,lo,hi,e⟩ := jump_size k ne
 intro h
 rw [e,Nat.add_mod] at h
 have hm := Nat.mod_lt (r k) (by decide : 0<65)
 have hd := Nat.mod_lt (M k*d) (by decide : 0<65)
 have z : (M k*d)%65=0 := by omega
 have dvd := (coprime65 k).dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero z)
 exact (by have := Nat.le_of_dvd lo dvd; omega)
def allowed (x : Nat) : Bool := x%65==19 && x%107==73
theorem necessary (x : Nat) (hz : hard x=0) : allowed x=true := by
 have a := base65 x hz (base48 x hz)
 have b := (zero_phase x hz).2.2
 simp [allowed,a,b]
theorem gate (k : Nat) (miss : allowed (r k)=false) :
 ∃ j, k≤j ∧ j≤max k (cut (r k)) ∧ r (j+1)≠r j := by
 apply Classical.byContradiction
 intro hn
 let b := max k (cut (r k))
 have pause (j : Nat) (lo : k≤j) (hi : j≤b+1) : r j=r k := by
   induction j with
   | zero => rw [show k=0 by omega]
   | succ j ih =>
     by_cases e : k=j+1
     · rw [e]
     have t : r (j+1)=r j := Classical.byContradiction (fun f => hn ⟨j,by omega,by omega,f⟩)
     exact t.trans (ih (by omega) (by omega))
 have h := pause (b+1) (by dsimp [b]; omega) (by omega)
 have z := crossing (b+1) (by rw [h]; dsimp [b]; omega)
 rw [h] at z
 have := necessary _ z
 simp_all

def checkFrom (k x : Nat) : Nat → Bool
 | 0 => !allowed x
 | t+1 => !allowed x && checkFrom (k+1) (F (M (k+1)) x).toNat t
theorem scan_sound (k t : Nat) (h : checkFrom k (r k) t=true) :
 ∀ i, k≤i → i≤k+t → allowed (r i)=false := by
 induction t generalizing k with
 | zero => simp [checkFrom] at h; intro i a b; rw [show i=k by omega]; exact h
 | succ t ih =>
   simp [checkFrom] at h
   intro i a b
   by_cases e : i=k
   · simpa [e] using h.1
   exact ih (k+1) h.2 i (by omega) (by omega)
theorem first240 (k : Nat) (hk : k≤240) : allowed (r k)=false :=
 scan_sound 0 240 (by native_decide) k (Nat.zero_le _) hk
#print axioms jump_residues
#print axioms gate
#print axioms first240
end Joint42