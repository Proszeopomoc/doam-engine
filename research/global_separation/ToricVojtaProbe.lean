import OAI.NumberTheory.EffectiveVojta.Main
import OAI.NumberTheory.EffectiveVojta.Extraction.ConstructorTree
import ToricVojtaInput

/-! Bounded attempt, never an assertion of Problem.Encoded.
The direct stage probes bypass enumeration of unrelated candidate outputs,
but use exactly the upstream Config.step and answer encoding. -/
namespace DOAMToricVojtaProbe
open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.ManySortedModel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def runtimeConfig : Config := explicit_value% config

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem config_checked : runtimeConfig = config := by explicit_rfl

set_option synthInstance.maxSize 1000 in
def probe : IO Unit := do
  let input := DOAMToricVojtaInput.input
  let answer : Algorithm.Answer := (DOAMToricVojtaInput.trialCut,0)
  for stage in [:1] do
    let idx := Encodable.encode (answer,stage)
    match Algorithm.prescribeStep runtimeConfig.step (input,-1) idx with
    | some e =>
      IO.FS.writeFile "toric_negative_control_accepted.txt" (reprStr e)
      throw (IO.userError "NEGATIVE_CONTROL_STAGE_ACCEPTED: inconsistent with arithmetic point test")
    | none => IO.println s!"NEGATIVE_CONTROL_NO_CERTIFICATE stage {stage}"
  IO.println "NO_NEGATIVE_CONTROL_CERTIFICATE_IN_1_STAGE"
  for idx in [:16] do
    match Algorithm.prescribeStep runtimeConfig.step (input,-1) idx with
    | some e =>
      IO.FS.writeFile "toric_accepted_cut.txt" (reprStr e)
      IO.println s!"CANDIDATE_CUT at step {idx}"
      return
    | none => pure ()
  IO.println "NO_CANDIDATE_IN_16_STEPS"

#print axioms config_checked
#print axioms OAI.NumberTheory.EffectiveVojta.algorithms_correct
#print axioms OAI.NumberTheory.EffectiveVojta.prescribed_correct
#eval probe

end DOAMToricVojtaProbe
