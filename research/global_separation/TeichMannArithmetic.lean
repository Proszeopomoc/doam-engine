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


-- Exact arithmetic only. The prime caps are derived in the separately
-- recorded angular/scale phase certificates, not assumed as a theorem here.
def angular10000Product : Nat :=
  ([5, 59, 107, 127, 149, 163, 167, 179, 227, 263, 263, 283,
  331, 347, 359, 367, 383, 419, 439, 443, 463, 487, 499, 523,
  563, 571, 587, 607, 619, 631, 643, 683, 691, 719, 739, 743,
  773, 787, 823, 827, 839, 859, 863, 887, 907, 947, 967, 983,
  997, 1031, 1049, 1063, 1091, 1103, 1109, 1123, 1163, 1187, 1223, 1279,
  1283, 1291, 1303, 1307, 1319, 1367, 1423, 1439, 1447, 1451, 1459, 1487,
  1511, 1523, 1543, 1559, 1571, 1579, 1583, 1607, 1619, 1627, 1663, 1669,
  1723, 1747, 1759, 1783, 1787, 1811, 1823, 1831, 1867, 1879, 1907, 1931,
  1979, 1987, 2003, 2011, 2027, 2039, 2063, 2083, 2087, 2099, 2111, 2131,
  2179, 2203, 2207, 2243, 2251, 2267, 2339, 2347, 2371, 2383, 2399, 2411,
  2423, 2447, 2459, 2467, 2503, 2531, 2539, 2543, 2579, 2591, 2659, 2663,
  2671, 2683, 2699, 2707, 2711, 2713, 2731, 2767, 2791, 2803, 2819, 2843,
  2851, 2879, 2887, 2903, 2927, 2957, 2963, 2971, 3011, 3019, 3023, 3067,
  3079, 3083, 3163, 3167, 3187, 3191, 3203, 3229, 3259, 3271, 3299, 3307,
  3319, 3323, 3343, 3347, 3371, 3391, 3407, 3463, 3467, 3491, 3527, 3539,
  3547, 3559, 3583, 3607, 3623, 3631, 3643, 3659, 3659, 3671, 3677, 3691,
  3727, 3739, 3767, 3779, 3803, 3847, 3863, 3907, 3917, 3919, 3923, 3931,
  3943, 3947, 3967, 4003, 4007, 4019, 4027, 4051, 4079, 4091, 4099, 4111,
  4127, 4139, 4157, 4211, 4219, 4231, 4243, 4259, 4271, 4327, 4337, 4339,
  4363, 4373, 4391, 4409, 4423, 4447, 4451, 4463, 4483, 4507, 4517, 4519,
  4547, 4567, 4583, 4597, 4603, 4639, 4643, 4651, 4663, 4703, 4723, 4751,
  4783, 4787, 4793, 4799, 4871, 4903, 4919, 4931, 4943, 4951, 4967, 4973,
  4987, 5003, 5023, 5051, 5059, 5087, 5107, 5119, 5147, 5171, 5179, 5189,
  5227, 5231, 5323, 5347, 5351, 5387, 5387, 5419, 5431, 5443, 5471, 5479,
  5483, 5503, 5507, 5519, 5527, 5531, 5563, 5591, 5623, 5639, 5647, 5651,
  5659, 5683, 5743, 5783, 5791, 5807, 5827, 5839, 5843, 5851, 5867, 5879,
  5897, 5903, 5923, 5927, 5939, 5987, 6007, 6011, 6037, 6043, 6047, 6067,
  6079, 6091, 6131, 6143, 6151, 6163, 6197, 6199, 6203, 6211, 6247, 6263,
  6269, 6287, 6311, 6323, 6343, 6359, 6367, 6379, 6427, 6451, 6491, 6547,
  6563, 6571, 6599, 6607, 6619, 6659, 6679, 6691, 6703, 6719, 6763, 6779,
  6791, 6803, 6823, 6827, 6829, 6863, 6871, 6883, 6899, 6907, 6911, 6947,
  6959, 6967, 6983, 6991, 7027, 7039, 7043, 7079, 7103, 7127, 7159, 7187,
  7207, 7211, 7219, 7243, 7247, 7283, 7307, 7331, 7351, 7411, 7451, 7457,
  7459, 7487, 7499, 7507, 7523, 7547, 7559, 7583, 7591, 7603, 7607, 7639,
  7643, 7687, 7691, 7699, 7703, 7723, 7727, 7759, 7823, 7867, 7879, 7883,
  7907, 7919, 7927, 7963, 8011, 8039, 8069, 8087, 8089, 8123, 8147, 8167,
  8171, 8179, 8219, 8231, 8243, 8263, 8287, 8291, 8311, 8363, 8387, 8419,
  8423, 8431, 8443, 8447, 8467, 8527, 8539, 8543, 8563, 8573, 8599, 8623,
  8627, 8629, 8647, 8663, 8699, 8707, 8719, 8731, 8747, 8779, 8783, 8803,
  8807, 8819, 8831, 8863, 8867, 8887, 8923, 8951, 8963, 8971, 8999, 9007,
  9011, 9029, 9043, 9059, 9067, 9091, 9103, 9109, 9133, 9187, 9203, 9227,
  9239, 9319, 9323, 9343, 9371, 9391, 9403, 9419, 9431, 9463, 9467, 9479,
  9511, 9539, 9547, 9551, 9587, 9619, 9623, 9643, 9679, 9719, 9739, 9743,
  9767, 9787, 9803, 9811, 9839, 9851, 9859, 9871, 9883, 9887, 9907, 9923,
  9931, 9967, 9973] : List Nat).foldl (fun x y => x*y) 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
set_option exponentiation.threshold 10000 in
theorem angular10000_bit_budget :
    2^6319 ≤ angular10000Product ∧ angular10000Product < 2^6320 ∧
    2^6324 ≤ 4+48*angular10000Product ∧
    4+48*angular10000Product < 2^6325 := by decide +kernel

end DOAMMannArithmetic

#print axioms DOAMMannArithmetic.finite_combinations_nonzero
#print axioms DOAMMannArithmetic.finite_root_coordinates_bounded
#print axioms DOAMMannArithmetic.finite_root_period
#print axioms DOAMMannArithmetic.norm_margin
#print axioms DOAMMannArithmetic.large_prime_square_margin
#print axioms DOAMMannArithmetic.cofactor_budget_constants

#print axioms DOAMMannArithmetic.angular10000_bit_budget
