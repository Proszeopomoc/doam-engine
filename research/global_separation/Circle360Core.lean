import Lean
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
namespace DOAMCircle360
abbrev G := Nat × Nat
def mul (a b : G) : G :=
  ((a.1*b.1+361-a.2*b.2)%19,(a.1*b.2+a.2*b.1)%19)
def gp (a : G) : Nat → G
  | 0 => (1,0)
  | n+1 => mul (gp a n) a
def g : G := (1,3)
theorem generator_checks :
    gp g 360=(1,0) ∧ gp g 180≠(1,0) ∧ gp g 120≠(1,0) ∧ gp g 72≠(1,0) := by decide
theorem quarter_turn : gp g 90=(0,1) := by decide
theorem root_positions :
    gp g 87=(8,1) ∧ gp g 213=(8,18) ∧
    gp g 339=(4,7) ∧ gp g 321=(4,12) := by decide
theorem phases244 :
    gp (8,1) 244=gp g 348 ∧ gp (8,18) 244=gp g 132 ∧
    gp (4,7) 244=gp g 276 ∧ gp (4,12) 244=gp g 204 := by decide
theorem relative_return : gp (8,1) 10=gp (4,7) 10 := by decide
theorem correction244 :
    (68*(gp (8,1) 244).1+2*(mul (4,18) (gp (4,7) 244)).1)%19=13 := by decide
end DOAMCircle360
#print axioms DOAMCircle360.generator_checks
#print axioms DOAMCircle360.phases244
#print axioms DOAMCircle360.relative_return
#print axioms DOAMCircle360.correction244
