import Lean

namespace HarmonicFactorBridge
set_option maxHeartbeats 4000000
abbrev G := Int × Int

def gm (x y : G) : G :=
  (x.1*y.1-x.2*y.2, x.1*y.2+x.2*y.1)

def gp (x : G) : Nat → G
  | 0 => (1,0)
  | n+1 => gm (gp x n) x

theorem gm_assoc (x y z : G) : gm (gm x y) z = gm x (gm y z) := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  rcases z with ⟨e,f⟩
  apply Prod.ext <;> simp [gm] <;> grind

theorem gm_one (x : G) : gm (1,0) x = x := by
  rcases x with ⟨a,b⟩
  simp [gm]

theorem gm_one_right (x : G) : gm x (1,0) = x := by
  rcases x with ⟨a,b⟩
  simp [gm]

theorem gp_add (x : G) (m n : Nat) :
    gp x (m+n) = gm (gp x m) (gp x n) := by
  induction n with
  | zero => simp [gp,gm_one_right]
  | succ n ih =>
    rw [Nat.add_succ]
    simp only [gp,ih,gm_assoc]

def A : G := (8,1)
def B : G := (-4,7)
def CA : G := (126242,68544)
def CB : G := (-11884,12737)

theorem base_coefficients :
    gm (34,0) (gp A 4)=CA ∧ gm (4,1) (gp B 4)=CB := by decide

def hard (n : Nat) : Int :=
  (n:Int)+68*(gp A n).1+8*(gp B n).1-2*(gp B n).2

def contact (j : Nat) : Int :=
  2+(gm CA (gp A (48*j))).1+(gm CB (gp B (48*j))).1

theorem original_bridge (j : Nat) :
    hard (4+48*j)=2*(contact j+24*(j:Int)) := by
  unfold hard contact
  rw [gp_add A 4 (48*j),gp_add B 4 (48*j)]
  rw [←base_coefficients.1,←base_coefficients.2]
  rw [gm_assoc,gm_assoc]
  simp [gm]
  omega

theorem exact_zero_contact (j : Nat) :
    hard (4+48*j)=0 ↔ contact j = -24*(j:Int) := by
  rw [original_bridge]
  omega

theorem cancel24 (m x v : Int) (hi : m ∣ 24*v-1) :
    (m ∣ 24*x) ↔ (m ∣ x) := by
  constructor
  · intro hx
    obtain ⟨k,hk⟩ := hi
    obtain ⟨l,hl⟩ := hx
    refine ⟨v*l-k*x,?_⟩
    grind
  · intro hx
    obtain ⟨k,hk⟩ := hx
    exact ⟨24*k,by grind⟩

theorem prime_power_contact (j : Nat) (p : Int) (e : Nat) (v : Int)
    (hz : hard (4+48*j)=0) (hi : p^e ∣ 24*v-1) :
    (p^e ∣ contact j) ↔ (p^e ∣ (j:Int)) := by
  have H := (exact_zero_contact j).mp hz
  rw [H]
  constructor
  · intro h
    obtain ⟨k,hk⟩ := h
    have H2 : p^e ∣ 24*(j:Int) := ⟨-k,by grind⟩
    exact (cancel24 (p^e) (j:Int) v hi).mp H2
  · intro h
    obtain ⟨k,hk⟩ := h
    exact ⟨-24*k,by grind⟩

-- Pure lattice elimination: a second row yields a determinant relation,
-- but is not by itself a second independent contact equation.
theorem determinant_constraints (m a b c d u v : Int)
    (h1 : m ∣ a*u+b*v) (h2 : m ∣ c*u+d*v) :
    m ∣ (a*d-b*c)*u ∧ m ∣ (a*d-b*c)*v := by
  obtain ⟨k,hk⟩ := h1
  obtain ⟨l,hl⟩ := h2
  constructor
  · exact ⟨d*k-b*l,by grind⟩
  · exact ⟨a*l-c*k,by grind⟩

#print axioms gm_assoc
#print axioms gm_one
#print axioms gm_one_right
#print axioms gp_add
#print axioms base_coefficients
#print axioms original_bridge
#print axioms exact_zero_contact
#print axioms cancel24
#print axioms prime_power_contact
#print axioms determinant_constraints
end HarmonicFactorBridge
