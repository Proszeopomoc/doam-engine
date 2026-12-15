import ToricCompactCongruence
import Mathlib.Data.List.Basic

/-! Finite resolution certificate checker. The checker operates only on
literal identifiers and does not evaluate a compressed numeral. Soundness
is over arbitrary propositions, not a completeness or search-time claim. -/
namespace DOAMCompactResolution

structure Lit where
  atom : Nat
  positive : Bool
  deriving DecidableEq, BEq, Repr

abbrev Clause := List Lit
abbrev CNF := List Clause

def holds (v : Nat → Prop) (l : Lit) : Prop :=
  if l.positive then v l.atom else ¬ v l.atom

def sat (v : Nat → Prop) (c : Clause) : Prop :=
  ∃ l ∈ c, holds v l

def model (v : Nat → Prop) (cs : CNF) : Prop :=
  ∀ c ∈ cs, sat v c

def pos (a : Nat) : Lit := ⟨a,true⟩
def neg (a : Nat) : Lit := ⟨a,false⟩

def resolve (a : Nat) (c d : Clause) : Option Clause :=
  if c.contains (pos a) && d.contains (neg a) then
    some (c.filter (fun l => decide (l ≠ pos a)) ++ d.filter (fun l => decide (l ≠ neg a)))
  else none

theorem resolve_sound (v : Nat → Prop) (a : Nat) (c d r : Clause)
    (h : resolve a c d = some r) (hc : sat v c) (hd : sat v d) :
    sat v r := by
  classical
  unfold resolve at h
  split at h
  next hp =>
    have hr := Option.some.inj h
    subst r
    by_cases ha : v a
    · obtain ⟨l, hl, hv⟩ := hd
      have hn : l ≠ neg a := by
        intro he
        subst l
        exact (by simpa [holds, neg] using hv : ¬ v a) ha
      exact ⟨l, List.mem_append_right _ (List.mem_filter.mpr ⟨hl, by simpa using hn⟩), hv⟩
    · obtain ⟨l, hl, hv⟩ := hc
      have hn : l ≠ pos a := by
        intro he
        subst l
        exact ha (by simpa [holds, pos] using hv)
      exact ⟨l, List.mem_append_left _ (List.mem_filter.mpr ⟨hl, by simpa using hn⟩), hv⟩
  next hp => contradiction

structure Step where
  left : Nat
  right : Nat
  pivot : Nat
  deriving Repr

def advance (db : CNF) (s : Step) : Option CNF := do
  let c ← db[s.left]?
  let d ← db[s.right]?
  let r ← resolve s.pivot c d
  pure (db ++ [r])

theorem advance_sound (v : Nat → Prop) (db out : CNF) (s : Step)
    (h : advance db s = some out) (hm : model v db) : model v out := by
  unfold advance at h
  cases hc : db[s.left]? with
  | none => simp [hc] at h
  | some c =>
    cases hd : db[s.right]? with
    | none => simp [hc, hd] at h
    | some d =>
      cases hr : resolve s.pivot c d with
      | none => simp [hc, hd, hr] at h
      | some r =>
        simp [hc, hd, hr] at h
        subst out
        intro e he
        rcases List.mem_append.mp he with he | he
        · exact hm e he
        · simp only [List.mem_singleton] at he
          subst e
          exact resolve_sound v s.pivot c d r hr
            (hm c (List.mem_of_getElem? hc)) (hm d (List.mem_of_getElem? hd))

def replay (db : CNF) : List Step → Option CNF
  | [] => some db
  | s :: ss => (advance db s).bind (fun next => replay next ss)

theorem replay_sound (v : Nat → Prop) (steps : List Step) (db out : CNF)
    (h : replay db steps = some out) (hm : model v db) : model v out := by
  induction steps generalizing db with
  | nil =>
    simp [replay] at h
    subst out
    exact hm
  | cons s ss ih =>
    cases ha : advance db s with
    | none => simp [replay, ha] at h
    | some next =>
      simp [replay, ha] at h
      exact ih next h (advance_sound v db next s ha hm)

def check (db : CNF) (steps : List Step) : Bool :=
  match replay db steps with
  | none => false
  | some out => out.any List.isEmpty

theorem check_sound (db : CNF) (steps : List Step) (h : check db steps = true)
    (v : Nat → Prop) : ¬ model v db := by
  intro hm
  cases hr : replay db steps with
  | none => simp [check, hr] at h
  | some out =>
    have hh : out.any List.isEmpty = true := by simpa [check, hr] using h
    obtain ⟨c, hc, hnil⟩ := List.any_eq_true.mp hh
    have he : [] ∈ out := by
      cases c with
      | nil => exact hc
      | cons a cs => simp at hnil
    obtain ⟨l, hl, _⟩ := replay_sound v steps db out hr hm [] he
    simp at hl

open OAI.NumberTheory.EffectiveVojta.HerbrandSearch
open DOAMCompactTerm DOAMCompactCongruence

inductive CAtom where
  | eq (a b : CTm)
  | truth (a : CTm)

def meaning (w : World) (e : List w.D) : CAtom → Prop
  | .eq a b => eval w e a = eval w e b
  | .truth a => w.truth (eval w e a)

def assignment (w : World) (e : List w.D) (atoms : List CAtom) (i : Nat) : Prop :=
  match atoms[i]? with
  | some a => meaning w e a
  | none => False

theorem compact_check_sound (w : World) (e : List w.D) (atoms : List CAtom)
    (db : CNF) (steps : List Step) (h : check db steps = true) :
    ¬ model (assignment w e atoms) db :=
  check_sound db steps h _

theorem eq_unit_sound (w : World) (e : List w.D) (atoms : List CAtom)
    (i : Nat) {a b : CTm} {hs : List (CTm × CTm)}
    (hi : atoms[i]? = some (.eq a b))
    (h : ∀ a b, (a,b) ∈ hs → eval w e a = eval w e b)
    (cert : EqCert hs a b) :
    sat (assignment w e atoms) [pos i] := by
  refine ⟨pos i, by simp, ?_⟩
  simpa [holds, pos, assignment, hi, meaning] using sound w e h cert

def demoDB : CNF := [[pos 0, pos 1], [neg 0], [neg 1]]
def demoSteps : List Step := [⟨0,1,0⟩, ⟨3,2,1⟩]

theorem demo_pass : check demoDB demoSteps = true := by decide
theorem demo_reject_bad_pivot : check demoDB [⟨0,1,1⟩] = false := by decide
theorem demo_reject_bad_index : check demoDB [⟨0,99,0⟩] = false := by decide
theorem demo_reject_incomplete : check demoDB [⟨0,1,0⟩] = false := by decide

-- A genuine semantic contradiction involving any two enormous counters.
-- The proof uses a single merge certificate, not runEval on concrete counts.
theorem merge_refutation (w : World) (k a m n : Nat)
    (h : ¬ meaning w [] (.eq (.run k m (numeral a k n)) (numeral a k (m+n)))) :
    False := by
  let atoms := [CAtom.eq (.run k m (numeral a k n)) (numeral a k (m+n))]
  let db := [[pos 0], [neg 0]]
  have hc : check db [⟨0,1,0⟩] = true := by decide
  apply compact_check_sound w [] atoms db [⟨0,1,0⟩] hc
  intro c hm
  simp [db] at hm
  rcases hm with he | he
  · subst c
    exact eq_unit_sound w [] atoms 0 rfl (by simp) (numeralMerge k a m n)
  · subst c
    exact ⟨neg 0, by simp, by simpa [holds, neg, assignment, atoms] using h⟩

#print axioms resolve_sound
#print axioms advance_sound
#print axioms replay_sound
#print axioms check_sound
#print axioms compact_check_sound
#print axioms eq_unit_sound
#print axioms demo_pass
#print axioms demo_reject_bad_pivot
#print axioms demo_reject_bad_index
#print axioms demo_reject_incomplete
#print axioms merge_refutation
end DOAMCompactResolution
