import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Four-term ABC bridge. No external four-term theorem imported.
The number-field height/radical inequalities remain explicit
premises of the real arithmetic endgame. -/
namespace DOAMFourABC
set_option autoImplicit false
set_option maxRecDepth 10000

theorem phase13 (j : Nat) :
    (3 : ZMod 13)^(4+48*j)=3 ∧
    (5 : ZMod 13)^(4+48*j)=1 ∧
    (0 : ZMod 13)^(4+48*j)=0 := by
  constructor
  · rw [pow_add,pow_mul,show (3:ZMod 13)^48=1 by decide,one_pow,mul_one]
    decide
  constructor
  · rw [pow_add,pow_mul,show (5:ZMod 13)^48=1 by decide,one_pow,mul_one]
    decide
  · exact zero_pow (by omega)

-- Order: index, conjugate A term, B term, grouped W.
-- Both split embeddings at 13, with index residue 6.
theorem grouped_residues (j : Nat) :
    let n := 4+48*j
    (34*(3:ZMod 13)^n=11) ∧ (9*(5:ZMod 13)^n=9) ∧
    (34*(0:ZMod 13)^n+(-1)*(0:ZMod 13)^n=0) ∧
    (34*(3:ZMod 13)^n+9*(5:ZMod 13)^n=7) := by
  obtain ⟨h1,h2,h3⟩ := phase13 j
  dsimp
  rw [h1,h2,h3]
  decide

def mask (b : Bool) (x : ZMod 13) := if b then x else 0

theorem no_proper_mask :
    ∀ a b c d : Bool,
      mask a 6+mask b 11+mask c 9+mask d 0=0 →
      mask a 6+mask b 0+mask c 0+mask d 7=0 →
      (a=false ∧ b=false ∧ c=false ∧ d=false) ∨
      (a=true ∧ b=true ∧ c=true ∧ d=true) := by decide

-- The grouping also follows directly from the original sum.
theorem four_term_sum {K : Type*} [CommRing K]
    (n t1 t2 t3 t4 : K) (h : n+t1+t2+t3+t4=0) :
    t2+t3+(t1+t4)+n=0 := by
  calc
    _=n+t1+t2+t3+t4 := by ring
    _=0 := h

-- Affine chart of four-term plane: (1,a,b,-1-a-b).
theorem normalized_chart {K : Type*} [Field K] [CharZero K]
    (n t1 t2 t3 t4 : K) (ht : t2≠0)
    (hprod : t1*t2=68*t3*t4)
    (hsum : n+t1+t2+t3+t4=0) :
    let x := 68*t3/t2
    let y := 68*t4/t2
    t3/t2=x/68 ∧ (t1+t4)/t2=(x+1)*y/68 ∧
    n/t2= -1-x/68-(x+1)*y/68 := by
  dsimp
  have H : t1/t2=68*(t3/t2)*(t4/t2) := by
    field_simp
    linear_combination hprod
  have E : (t1+t4)/t2=(68*t3/t2+1)*(68*t4/t2)/68 := by
    rw [add_div,H]
    ring
  refine ⟨by ring,E,?_⟩
  rw [← E]
  field_simp
  linear_combination hsum

theorem chart_inverse {K : Type*} [Field K] [CharZero K]
    (x y : K) (hx : x+1≠0) :
    68*(x/68)=x ∧ 68*((x+1)*y/68)/(68*(x/68)+1)=y := by
  constructor
  · ring
  · field_simp

theorem linear_cut_pullback {K : Type*} [Field K] [CharZero K]
    (A B C x y : K) :
    68*(A+B*(x/68)+C*((x+1)*y/68))=
      68*A+B*x+C*y+C*x*y := by ring

#print axioms phase13
#print axioms grouped_residues
#print axioms no_proper_mask
#print axioms four_term_sum
#print axioms normalized_chart
#print axioms chart_inverse
#print axioms linear_cut_pullback
end DOAMFourABC
