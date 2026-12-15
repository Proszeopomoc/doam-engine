import ToricVojtaConfigDiag
import OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Validity

namespace DOAMVojtaClockDiag
open OAI.NumberTheory.EffectiveVojta.HerbrandSearch
open DOAMVojtaConfigDiag

def bitlen (n : Nat) : Nat := if n = 0 then 0 else n.log2 + 1

-- Guard the next operation BEFORE allocating a large natural number.
-- Check the actual clock's zero and successor syntax.
#eval do
  let c := runtimeConfig.clock
  match c.z, c.tick with
  | .con k, .un j (.var 0) =>
    IO.println s!"CLOCK_SHAPE con={k} un={j} var=0"
    let mut x := c.num Herbrand.ground 0
    IO.println s!"CLOCK_BITS 0 {bitlen x}"
    for i in [:12] do
      if bitlen x > 1000000 then
        IO.println "CLOCK_STOP_BEFORE_LARGE_ALLOCATION"
        break
      let y := c.tick.eval Herbrand.ground [x]
      if y != Herbrand.term [1,j] [x] then
        throw (IO.userError "unexpected successor")
      IO.println s!"CLOCK_BITS {i+1} {bitlen y}"
      x := y
    IO.println "CLOCK_DIAGNOSTIC_PASS"
  | _, _ => throw (IO.userError "unexpected clock shape")
end DOAMVojtaClockDiag
