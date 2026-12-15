import OAI.NumberTheory.EffectiveVojta.ProofSearchAlgorithms
import ToricVojtaInput

namespace DOAMVojtaEncodingDiag
open OAI.NumberTheory.EffectiveVojta
set_option synthInstance.maxSize 1000
set_option maxHeartbeats 0

def bitlen (n : Nat) : Nat := if n = 0 then 0 else n.log2 + 1

-- No rendering of large integers; only their exact binary lengths.
#eval do
  let query := Algorithm.issue DOAMToricVojtaInput.input (0,-1)
  let answer : Algorithm.Answer := (DOAMToricVojtaInput.trialCut,0)
  IO.println s!"INPUT_BITS {bitlen (Encodable.encode DOAMToricVojtaInput.input)}"
  IO.println s!"QUERY_BITS {bitlen (Encodable.encode query)}"
  IO.println s!"ANSWER_BITS {bitlen (Encodable.encode answer)}"
  IO.println s!"INDEX_BITS {bitlen (Encodable.encode (answer, (0 : Nat)))}"
  IO.println "ENCODING_PASS"
end DOAMVojtaEncodingDiag
