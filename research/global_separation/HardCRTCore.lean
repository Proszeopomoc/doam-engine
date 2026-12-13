import HardABCBridge
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
namespace GlobalSeparation

-- A generic recurrence period certificate: only the six initial
-- differences need be checked. The correction by n is included.
theorem hard_shift_dvd (M : Int) (L : Nat)
    (base : ∀ j : Nat, j < 6 → M ∣ hard (j+L)-hard j) (n : Nat) :
    M ∣ hard (n+L)-hard n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n<6
    · exact base n h
    · let j := n-6
      have hj : n=j+6 := by dsimp [j]; omega
      have h0 := ih j (by omega)
      have h1 := ih (j+1) (by omega)
      have h2 := ih (j+2) (by omega)
      have h3 := ih (j+3) (by omega)
      have h4 := ih (j+4) (by omega)
      have h5 := ih (j+5) (by omega)
      obtain ⟨a0,e0⟩ := h0
      obtain ⟨a1,e1⟩ := h1
      obtain ⟨a2,e2⟩ := h2
      obtain ⟨a3,e3⟩ := h3
      obtain ⟨a4,e4⟩ := h4
      obtain ⟨a5,e5⟩ := h5
      refine ⟨10*a5-19*a4+532*a3-5267*a2+8970*a1-4225*a0,?_⟩
      rw [hj,show j+6+L=j+L+6 by omega,hard_recurrence (j+L),hard_recurrence j]
      rw [show j+L+5=j+5+L by omega,show j+L+4=j+4+L by omega,
          show j+L+3=j+3+L by omega,show j+L+2=j+2+L by omega,
          show j+L+1=j+1+L by omega]
      grind

theorem hard_period_dvd (M : Int) (L : Nat)
    (base : ∀ j : Nat, j < 6 → M ∣ hard (j+L)-hard j) (r t : Nat) :
    M ∣ hard (r+t*L)-hard r := by
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := hard_shift_dvd M L base (r+t*L)
    refine ⟨a+b,?_⟩
    rw [Nat.succ_mul,← Nat.add_assoc]
    grind

theorem period_reduce_zero (M : Int) (L n : Nat)
    (base : ∀ j : Nat, j < 6 → M ∣ hard (j+L)-hard j) (hz : hard n=0) :
    M ∣ hard (n%L) := by
  have H := hard_period_dvd M L base (n%L) (n/L)
  have he : n%L+n/L*L=n := by
    rw [Nat.mul_comm]
    exact Nat.mod_add_div n L
  rw [he,hz] at H
  obtain ⟨t,ht⟩ := H
  exact ⟨-t,by grind⟩

theorem hard_base48 (j : Nat) (hj : j<6) : (48:Int) ∣ hard (j+48)-hard j := by
  have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases h with h|h|h|h|h|h <;> subst j <;> decide

-- A finite residue table checked by the kernel, not native_decide.
theorem hard_gate48_table : ∀ j : Fin 48, (48:Int) ∣ hard j.val → j.val=4 := by decide

theorem hard_gate48 (n : Nat) (hz : hard n=0) : n%48=4 := by
  have H := period_reduce_zero 48 48 n hard_base48 hz
  exact hard_gate48_table ⟨n%48,Nat.mod_lt _ (by decide)⟩ H

end GlobalSeparation
#print axioms GlobalSeparation.hard_shift_dvd
#print axioms GlobalSeparation.hard_period_dvd
#print axioms GlobalSeparation.hard_gate48
