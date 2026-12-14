import Lean

/-! Exact finite arithmetic underlying the all-order Mann obstruction.
This module is independent of the Galois and archive audits.
It does not formalize Mann's theorem or cyclotomic irreducibility. -/
namespace DOAMMannArithmetic

def values : List Int := [-2,-1,0,1,2]

def checkCombinations : Bool :=
  values.all fun a =>
    values.all fun b =>
      values.all fun c =>
        values.all fun d =>
          decide (4+126242*a+68544*b+11884*c+12737*d ≠ 0)

theorem finite_combinations_nonzero : checkCombinations = true := by
  decide +kernel

structure Coord where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int
  c6 : Int
  c7 : Int
  deriving DecidableEq

def oneCoord : Coord := ⟨1,0,0,0,0,0,0,0⟩

-- Multiplication by X modulo Phi_30 = X^8+X^7-X^5-X^4-X^3+X+1.
def timesX (v : Coord) : Coord :=
  ⟨-v.c7,v.c0-v.c7,v.c1,v.c2+v.c7,v.c3+v.c7,v.c4+v.c7,v.c5,v.c6-v.c7⟩

def powerCoord : Nat → Coord
  | 0 => oneCoord
  | n+1 => timesX (powerCoord n)

def coordinates (v : Coord) : List Int :=
  [v.c0,v.c1,v.c2,v.c3,v.c4,v.c5,v.c6,v.c7]

def checkRootCoordinates : Bool :=
  (List.range 30).all fun k =>
    (coordinates (powerCoord k)).all fun c => decide (-1 ≤ c ∧ c ≤ 1)

theorem finite_root_coordinates_bounded : checkRootCoordinates = true := by
  decide +kernel

theorem finite_root_period : powerCoord 30 = oneCoord := by
  decide +kernel

theorem norm_margin : (4+2*34*65^2+2*5*65^2 : Nat)=329554 ∧ 329554<330000 := by
  decide +kernel

theorem large_prime_square_margin : (330000:Nat)<998^2 := by decide

theorem cofactor_budget_constants :
    (82*65^2:Nat)<2^19 ∧ (65:Nat)^24<2^145 ∧
    19*50+145*250=37200 ∧ 4+48*250<2^14 ∧ 37214<37767 := by
  decide +kernel

end DOAMMannArithmetic

#print axioms DOAMMannArithmetic.finite_combinations_nonzero
#print axioms DOAMMannArithmetic.finite_root_coordinates_bounded
#print axioms DOAMMannArithmetic.finite_root_period
#print axioms DOAMMannArithmetic.norm_margin
#print axioms DOAMMannArithmetic.large_prime_square_margin
#print axioms DOAMMannArithmetic.cofactor_budget_constants
