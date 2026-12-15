import ToricCompactResolution

/-! A proof-producing bridge from the original Herbrand language to
finite resolution. Rules are checked by Lean, not by accepting an
untrusted list of clauses. This is not a certificate for the Vojta theory. -/
namespace DOAMCompactBridge
open OAI.NumberTheory.EffectiveVojta.HerbrandSearch
open DOAMCompactTerm DOAMCompactResolution

def envEval (w : World) (e : List w.D) (es : List CTm) : List w.D :=
  es.map (eval w e)

def substTerm (es : List CTm) : Tm → CTm
  | .var i => es[i]?.getD (.con 0)
  | .con k => .con k
  | .un k t => push k (substTerm es t)
  | .bin k l r => .bin k (substTerm es l) (substTerm es r)

theorem substTerm_sound (w : World) (e : List w.D) (es : List CTm) (t : Tm) :
    eval w e (substTerm es t) = t.eval w (envEval w e es) := by
  induction t with
  | var i =>
    simp only [substTerm, Tm.eval, envEval, List.getElem?_map]
    cases h : es[i]? <;> rfl
  | con k => rfl
  | un k t ih => simp only [substTerm, push_eval, Tm.eval, ih]
  | bin k l r il ir => simp only [substTerm, eval, Tm.eval, il, ir]

inductive Claim where
  | formula (f : Fm) (env : List CTm)
  | atomic (a : CAtom)

def interp (w : World) : Claim → Prop
  | .formula f es => f.eval w (envEval w [] es)
  | .atomic a => meaning w [] a

def valuation (w : World) (atoms : List Claim) (i : Nat) : Prop :=
  match atoms[i]? with
  | some a => interp w a
  | none => False

theorem atClaim (w : World) (atoms : List Claim) (i : Nat) (a : Claim)
    (h : atoms[i]? = some a) : valuation w atoms i = interp w a := by
  simp [valuation, h]

def clockEnv (a b : Nat) (p : Nat × Nat) : List CTm :=
  [numeral a b p.1, numeral a b p.2]

theorem clockEnv_sound (w : World) (a b : Nat) (p : Nat × Nat) :
    envEval w [] (clockEnv a b p) =
      [(Clock.mk (.con a) (.un b (.var 0))).num w p.1,
       (Clock.mk (.con a) (.un b (.var 0))).num w p.2] := by
  simp only [envEval, clockEnv, List.map_cons, List.map_nil, numeral_eval]

-- Every initial clause requires an explicitly typed justification.
inductive Seed (atoms : List Claim) (theory query : Fm) (qe : List CTm) :
    Clause → Type where
  | theoryUnit (i : Nat) (h : atoms[i]? = some (.formula theory [])) :
      Seed atoms theory query qe [pos i]
  | queryNeg (i : Nat) (h : atoms[i]? = some (.formula query qe)) :
      Seed atoms theory query qe [neg i]
  | negForward (i j : Nat) (f : Fm) (es : List CTm)
      (hi : atoms[i]? = some (.formula (.neg f) es))
      (hj : atoms[j]? = some (.formula f es)) :
      Seed atoms theory query qe [neg i, neg j]
  | negBackward (i j : Nat) (f : Fm) (es : List CTm)
      (hi : atoms[i]? = some (.formula (.neg f) es))
      (hj : atoms[j]? = some (.formula f es)) :
      Seed atoms theory query qe [pos i, pos j]
  | andLeft (i j : Nat) (f g : Fm) (es : List CTm)
      (hi : atoms[i]? = some (.formula (.conj f g) es))
      (hj : atoms[j]? = some (.formula f es)) :
      Seed atoms theory query qe [neg i, pos j]
  | andRight (i j : Nat) (f g : Fm) (es : List CTm)
      (hi : atoms[i]? = some (.formula (.conj f g) es))
      (hj : atoms[j]? = some (.formula g es)) :
      Seed atoms theory query qe [neg i, pos j]
  | andBack (i j k : Nat) (f g : Fm) (es : List CTm)
      (hi : atoms[i]? = some (.formula (.conj f g) es))
      (hj : atoms[j]? = some (.formula f es))
      (hk : atoms[k]? = some (.formula g es)) :
      Seed atoms theory query qe [neg j, neg k, pos i]
  | allInst (i j : Nat) (f : Fm) (es : List CTm) (t : CTm)
      (hi : atoms[i]? = some (.formula (.all f) es))
      (hj : atoms[j]? = some (.formula f (t :: es))) :
      Seed atoms theory query qe [neg i, pos j]
  | eqForward (i j : Nat) (t u : Tm) (es : List CTm)
      (hi : atoms[i]? = some (.formula (.eq t u) es))
      (hj : atoms[j]? = some (.atomic (.eq (substTerm es t) (substTerm es u)))) :
      Seed atoms theory query qe [neg i, pos j]
  | eqBackward (i j : Nat) (t u : Tm) (es : List CTm)
      (hi : atoms[i]? = some (.formula (.eq t u) es))
      (hj : atoms[j]? = some (.atomic (.eq (substTerm es t) (substTerm es u)))) :
      Seed atoms theory query qe [neg j, pos i]
  | truthForward (i j : Nat) (t : Tm) (es : List CTm)
      (hi : atoms[i]? = some (.formula (.truth t) es))
      (hj : atoms[j]? = some (.atomic (.truth (substTerm es t)))) :
      Seed atoms theory query qe [neg i, pos j]
  | truthBackward (i j : Nat) (t : Tm) (es : List CTm)
      (hi : atoms[i]? = some (.formula (.truth t) es))
      (hj : atoms[j]? = some (.atomic (.truth (substTerm es t)))) :
      Seed atoms theory query qe [neg j, pos i]
  | eqUnit (i : Nat) (a b : CTm)
      (hi : atoms[i]? = some (.atomic (.eq a b)))
      (cert : DOAMCompactCongruence.EqCert [] a b) :
      Seed atoms theory query qe [pos i]

theorem sat_unit (v : Nat → Prop) (i : Lit) (h : holds v i) : sat v [i] :=
  ⟨i, by simp, h⟩

theorem sat_pair (v : Nat → Prop) (a b : Lit) (h : holds v a ∨ holds v b) :
    sat v [a,b] := by
  rcases h with ha | hb
  · exact ⟨a, by simp, ha⟩
  · exact ⟨b, by simp, hb⟩

theorem sat_triple (v : Nat → Prop) (a b c : Lit)
    (h : holds v a ∨ holds v b ∨ holds v c) : sat v [a,b,c] := by
  rcases h with ha | hb | hc
  · exact ⟨a, by simp, ha⟩
  · exact ⟨b, by simp, hb⟩
  · exact ⟨c, by simp, hc⟩

theorem seed_sound (w : World) {atoms : List Claim} {theory query : Fm}
    {qe : List CTm} {cl : Clause} (s : Seed atoms theory query qe cl)
    (ht : theory.eval w []) (hq : ¬ query.eval w (envEval w [] qe)) :
    sat (valuation w atoms) cl := by
  classical
  cases s with
  | theoryUnit i h =>
    apply sat_unit
    simpa [holds, pos, atClaim w atoms i _ h, interp, envEval] using ht
  | queryNeg i h =>
    apply sat_unit
    simpa [holds, neg, atClaim w atoms i _ h, interp] using hq
  | negForward i j f es hi hj =>
    apply sat_pair
    simp only [holds, neg, atClaim w atoms i _ hi, atClaim w atoms j _ hj,
      interp, Fm.eval, Bool.false_eq_true, if_false]
    tauto
  | negBackward i j f es hi hj =>
    apply sat_pair
    simp only [holds, pos, atClaim w atoms i _ hi, atClaim w atoms j _ hj,
      interp, Fm.eval, if_true]
    tauto
  | andLeft i j f g es hi hj =>
    apply sat_pair
    simp only [holds, neg, pos, atClaim w atoms i _ hi, atClaim w atoms j _ hj,
      interp, Fm.eval, Bool.false_eq_true, if_false, if_true]
    tauto
  | andRight i j f g es hi hj =>
    apply sat_pair
    simp only [holds, neg, pos, atClaim w atoms i _ hi, atClaim w atoms j _ hj,
      interp, Fm.eval, Bool.false_eq_true, if_false, if_true]
    tauto
  | andBack i j k f g es hi hj hk =>
    apply sat_triple
    simp only [holds, neg, pos, atClaim w atoms i _ hi, atClaim w atoms j _ hj,
      atClaim w atoms k _ hk, interp, Fm.eval, Bool.false_eq_true, if_false, if_true]
    tauto
  | allInst i j f es t hi hj =>
    apply sat_pair
    simp only [holds, neg, pos, atClaim w atoms i _ hi, atClaim w atoms j _ hj,
      interp, Fm.eval, Bool.false_eq_true, if_false, if_true, envEval, List.map_cons]
    by_cases h : ∀ x : w.D, f.eval w (x :: envEval w [] es)
    · exact Or.inr (h (eval w [] t))
    · exact Or.inl h
  | eqForward i j t u es hi hj =>
    apply sat_pair
    simp only [holds, neg, pos, atClaim w atoms i _ hi, atClaim w atoms j _ hj,
      interp, Fm.eval, meaning, substTerm_sound, Bool.false_eq_true, if_false, if_true]
    tauto
  | eqBackward i j t u es hi hj =>
    apply sat_pair
    simp only [holds, neg, pos, atClaim w atoms i _ hi, atClaim w atoms j _ hj,
      interp, Fm.eval, meaning, substTerm_sound, Bool.false_eq_true, if_false, if_true]
    tauto
  | truthForward i j t es hi hj =>
    apply sat_pair
    simp only [holds, neg, pos, atClaim w atoms i _ hi, atClaim w atoms j _ hj,
      interp, Fm.eval, meaning, substTerm_sound, Bool.false_eq_true, if_false, if_true]
    tauto
  | truthBackward i j t es hi hj =>
    apply sat_pair
    simp only [holds, neg, pos, atClaim w atoms i _ hi, atClaim w atoms j _ hj,
      interp, Fm.eval, meaning, substTerm_sound, Bool.false_eq_true, if_false, if_true]
    tauto
  | eqUnit i a b hi cert =>
    apply sat_unit
    simpa [holds, pos, atClaim w atoms i _ hi, interp, meaning] using
      DOAMCompactCongruence.sound w [] (by simp) cert

theorem valid_of_checked (a b : Nat) (p : Nat × Nat) (theory query : Fm)
    (atoms : List Claim) (db : CNF) (steps : List Step)
    (seeds : ∀ cl ∈ db, Nonempty (Seed atoms theory query (clockEnv a b p) cl))
    (hc : check db steps = true) :
    Valid (Clock.mk (.con a) (.un b (.var 0))) theory query p := by
  classical
  intro w ht
  by_contra hq
  apply check_sound db steps hc (valuation w atoms)
  intro cl hm
  obtain ⟨s⟩ := seeds cl hm
  apply seed_sound w s ht
  rwa [clockEnv_sound]

-- A test using the ORIGINAL quantified language and an arbitrary encoded
-- query counter. No expansion of that counter in the proof.
def demoTheory : Fm := .all (.truth (.var 0))
def demoQuery : Fm := .truth (.var 0)
def demoAtoms (a b : Nat) (p : Nat × Nat) : List Claim :=
  [.formula demoTheory [], .formula demoQuery (clockEnv a b p)]
-- Instantiate theory at the first numeral; the query has a second unused
-- environment slot, so use a separate one-slot claim and truth bridge below.
def demoAtomsFull (a b : Nat) (p : Nat × Nat) : List Claim :=
  demoAtoms a b p ++
  [.formula demoQuery [numeral a b p.1],
   .atomic (.truth (numeral a b p.1))]

def demoClauses : CNF :=
  [[pos 0], [neg 1], [neg 0,pos 2], [neg 2,pos 3], [neg 3,pos 1]]
def demoTrace : List Step := [⟨0,2,0⟩, ⟨5,3,2⟩, ⟨6,4,3⟩, ⟨7,1,1⟩]

theorem demo_checked : check demoClauses demoTrace = true := by decide

theorem demo_original_valid (a b : Nat) (p : Nat × Nat) :
    Valid (Clock.mk (.con a) (.un b (.var 0))) demoTheory demoQuery p := by
  apply valid_of_checked a b p demoTheory demoQuery (demoAtomsFull a b p)
    demoClauses demoTrace _ demo_checked
  intro cl h
  simp [demoClauses] at h
  rcases h with h | h | h | h | h
  · subst cl
    exact ⟨.theoryUnit 0 rfl⟩
  · subst cl
    exact ⟨.queryNeg 1 rfl⟩
  · subst cl
    exact ⟨.allInst 0 2 (.truth (.var 0)) [] (numeral a b p.1) rfl rfl⟩
  · subst cl
    exact ⟨.truthForward 2 3 (.var 0) [numeral a b p.1] rfl rfl⟩
  · subst cl
    exact ⟨.truthBackward 1 3 (.var 0) (clockEnv a b p) rfl rfl⟩

#print axioms substTerm_sound
#print axioms atClaim
#print axioms clockEnv_sound
#print axioms sat_unit
#print axioms sat_pair
#print axioms sat_triple
#print axioms seed_sound
#print axioms valid_of_checked
#print axioms demo_checked
#print axioms demo_original_valid
end DOAMCompactBridge
