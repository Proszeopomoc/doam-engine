import OAI.NumberTheory.EffectiveVojta.Main
import OAI.NumberTheory.EffectiveVojta.Extraction.ConstructorTree

namespace DOAMVojtaConfigDiag
open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.ManySortedModel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def runtimeConfig : Config := explicit_value% config

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem config_checked : runtimeConfig = config := by explicit_rfl

#print axioms config_checked
#print axioms OAI.NumberTheory.EffectiveVojta.algorithms_correct
#print axioms OAI.NumberTheory.EffectiveVojta.prescribed_correct
#eval IO.println "CONFIG_EXTRACTION_PASS"
end DOAMVojtaConfigDiag
