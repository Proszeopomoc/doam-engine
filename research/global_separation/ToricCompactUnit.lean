import ToricCompactResolution

/-! Bounded unit-resolution certificate generator.
Failure to generate a proof is inconclusive; the independent checker is
the only acceptance criterion. No claim of full SAT completeness. -/
namespace DOAMCompactUnit
open DOAMCompactResolution

def findStep (db : CNF) : Option Step := Id.run do
  for i in [:db.length] do
    match db[i]? with
    | some [l] =>
      for j in [:db.length] do
        let s : Step := if l.positive then ⟨i,j,l.atom⟩ else ⟨j,i,l.atom⟩
        match db[s.left]?, db[s.right]? with
        | some c, some d =>
          match resolve s.pivot c d with
          | some r =>
            if !(db.any (fun x => x == r)) then
              return some s
          | none => pure ()
        | _, _ => pure ()
    | _ => pure ()
  return none

def generate (db : CNF) : Nat → Option (List Step)
  | 0 => if db.any List.isEmpty then some [] else none
  | fuel+1 =>
    if db.any List.isEmpty then some []
    else do
      let s ← findStep db
      let out ← advance db s
      let rest ← generate out fuel
      pure (s :: rest)

def verifiedGenerate (db : CNF) (fuel : Nat) : Option (List Step) := do
  let ss ← generate db fuel
  if check db ss then some ss else none

theorem verifiedGenerate_sound (db : CNF) (fuel : Nat) (ss : List Step)
    (h : verifiedGenerate db fuel = some ss) (v : Nat → Prop) :
    ¬ model v db := by
  unfold verifiedGenerate at h
  cases hg : generate db fuel with
  | none => simp [hg] at h
  | some steps =>
    simp [hg] at h
    exact check_sound db steps h.1 v

def chain (n : Nat) : CNF :=
  [[pos 0]] ++ (List.range n).map (fun i => [neg i,pos (i+1)]) ++ [[neg n]]

def benchmark : IO Unit := do
  if !(verifiedGenerate (chain 4) 10).isSome then
    throw (IO.userError "automatic demo failed")
  if (verifiedGenerate (chain 4) 1).isSome then
    throw (IO.userError "short fuel accepted")
  if (verifiedGenerate [[pos 0],[neg 0,pos 1]] 10).isSome then
    throw (IO.userError "satisfiable demo accepted")
  IO.println "DEMO PASS; SHORT_FUEL REJECT; SATISFIABLE REJECT"
  let t ← IO.monoMsNow
  let db := chain 128
  match verifiedGenerate db 257 with
  | some ss =>
    if check db ss then
      IO.println s!"CHAIN_128 PASS clauses={db.length} steps={ss.length}"
    else throw (IO.userError "checker rejected")
  | none => throw (IO.userError "no certificate")
  let t2 ← IO.monoMsNow
  IO.println s!"ELAPSED_MS {t2-t}"

#eval benchmark

#print axioms verifiedGenerate_sound
end DOAMCompactUnit
