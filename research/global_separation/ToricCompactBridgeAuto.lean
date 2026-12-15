import ToricCompactBridge
import ToricCompactUnit

/-! Connect certificate generation to the original semantic validity
predicate. No claim that bounded generation always succeeds. -/
namespace DOAMCompactBridgeAuto
open OAI.NumberTheory.EffectiveVojta.HerbrandSearch
open DOAMCompactTerm DOAMCompactResolution DOAMCompactBridge DOAMCompactUnit

theorem valid_of_generated (a b : Nat) (p : Nat × Nat)
    (theory query : Fm) (atoms : List Claim) (db : CNF) (fuel : Nat)
    (seeds : ∀ cl ∈ db, Nonempty (Seed atoms theory query (clockEnv a b p) cl))
    (h : (verifiedGenerate db fuel).isSome = true) :
    Valid (Clock.mk (.con a) (.un b (.var 0))) theory query p := by
  classical
  intro w ht
  by_contra hq
  cases hg : verifiedGenerate db fuel with
  | none => simp [hg] at h
  | some ss =>
    apply verifiedGenerate_sound db fuel ss hg (valuation w atoms)
    intro cl hm
    obtain ⟨s⟩ := seeds cl hm
    apply seed_sound w s ht
    rwa [clockEnv_sound]

-- A conditional equality clause justified by the original arbitrary
-- model, even with massive unary runs. The antecedents are themselves
-- explicitly mapped to compact equalities; no untrusted arithmetic
-- assertion can be inserted as a propositional seed.
theorem conditional_eq_clause (w : World) (atoms : List Claim)
    (hs : List (CTm × CTm)) (ids : List Nat) (i : Nat) (a b : CTm)
    (hi : atoms[i]? = some (.atomic (.eq a b)))
    (link : ∀ x y, (x,y) ∈ hs →
      ∃ j ∈ ids, atoms[j]? = some (.atomic (.eq x y)))
    (cert : DOAMCompactCongruence.EqCert hs a b) :
    sat (valuation w atoms) (ids.map neg ++ [pos i]) := by
  classical
  by_cases hn : ∃ j ∈ ids, ¬ valuation w atoms j
  · obtain ⟨j,hj,hv⟩ := hn
    refine ⟨neg j, List.mem_append_left _ (List.mem_map.mpr ⟨j,hj,rfl⟩), ?_⟩
    simpa [holds, neg] using hv
  · have hh : ∀ x y, (x,y) ∈ hs → eval w [] x = eval w [] y := by
      intro x y hm
      obtain ⟨j,hj,hj'⟩ := link x y hm
      have hv : valuation w atoms j := by
        by_contra hv
        exact hn ⟨j,hj,hv⟩
      simpa [atClaim w atoms j _ hj', interp, meaning] using hv
    refine ⟨pos i, List.mem_append_right _ (by simp), ?_⟩
    simpa [holds, pos, atClaim w atoms i _ hi, interp, meaning] using
      DOAMCompactCongruence.sound w [] hh cert

theorem truth_congruence_clause (w : World) (atoms : List Claim)
    (i j k : Nat) (a b : CTm)
    (hi : atoms[i]? = some (.atomic (.eq a b)))
    (hj : atoms[j]? = some (.atomic (.truth a)))
    (hk : atoms[k]? = some (.atomic (.truth b))) :
    sat (valuation w atoms) [neg i, neg j, pos k] := by
  classical
  apply sat_triple
  simp only [holds, neg, pos, atClaim w atoms i _ hi, atClaim w atoms j _ hj,
    atClaim w atoms k _ hk, interp, meaning, Bool.false_eq_true, ite_false, ite_true]
  by_cases he : eval w [] a = eval w [] b
  · by_cases ht : w.truth (eval w [] a)
    · exact Or.inr (Or.inr (he ▸ ht))
    · exact Or.inr (Or.inl ht)
  · exact Or.inl he

-- Runtime integration smoke test: generate and independently check a
-- certificate for the original-language demo of ToricCompactBridge.
def benchmark : IO Unit := do
  match verifiedGenerate demoClauses 16 with
  | some ss =>
    if check demoClauses ss then
      IO.println s!"ORIGINAL_LANGUAGE_DEMO PASS clauses={demoClauses.length} steps={ss.length}"
    else throw (IO.userError "independent checker rejected")
  | none => throw (IO.userError "no certificate")

#eval benchmark
#print axioms valid_of_generated
#print axioms conditional_eq_clause
#print axioms truth_congruence_clause
end DOAMCompactBridgeAuto
