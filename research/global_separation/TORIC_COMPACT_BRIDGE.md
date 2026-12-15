# Compact proof bridge to original Herbrand semantics (2026-12-15)

Owner PC only; no GitHub Actions, no changes to upstream Vojta
sources, compiled modules, input promises or elimination budget.

ToricCompactBridge.lean connects the compact term and resolution
layers to the original upstream Tm, Fm, World, Clock and Valid
definitions in HerbrandSearch.Language. Lean proves that substitution
of compact terms for de Bruijn variables preserves interpretation,
including the original default constant for a missing variable.
ClockEnv soundness covers a clock with constant zero and unary
successor applied to variable zero at arbitrary natural counters.

Each initial clause is justified by a typed Seed with exact atom
lookup proofs. Rules: theory unit, negated query unit, both directions
of negation, three conjunction clauses, universal instantiation,
atomic equality and truth in both directions, and unconditional
compact equality certificates. seed_sound establishes truth in
every original world satisfying the theory and falsifying the query.
valid_of_checked proves the original upstream Valid predicate if
every initial clause has a Seed and the resolution checker accepts.
No arbitrary unverified CNF is accepted as evidence of validity.

A quantified test uses original Fm.all / Fm.truth / Tm.var, not
just arbitrary propositional identifiers. Theorem demo_original_valid
is kernel checked for arbitrary two numerical counters and clock
tags; its resolution trace is kernel-decide checked. Ten theorems
compiled with only standard axioms (no sorryAx).

ToricCompactBridgeAuto.lean connects bounded generation to the same
original Valid predicate. Three additional kernel-checked theorems:
valid_of_generated, conditional_eq_clause, truth_congruence_clause.
Conditional equality certifies implication from explicitly mapped
equality hypotheses; truth congruence follows from actual equality
in the original World. The last two are standalone sound clause
lemmas, not yet constructors in the Seed datatype. The automatic
runtime demo generated and checked a five-step resolution trace
on five clauses from the original-language synthetic quantified
test. No expansion of astronomical counters is needed for the
general correctness theorems.

Total compact-layer audit: previous 22 + new 13 = 35 theorems.
No new cut. The actual extracted Vojta theory and query remain
unavailable because of the earlier memory obstruction. This bridge
works with the original language, not yet the full actual theory.
Automatic instantiation planning, witness handling for negated
universal formulas, integration of conditional clause rules into
Seed, and compact arithmetic certificates for actual encoded
inputs remain open. No completeness or termination claim for
bounded generation. The original geometric Problem.Encoded proof
and global cut validation are still mandatory.

Next: recover the actual finite configuration in shared form, and
map actual theory clauses to typed seeds without expanding unary
numerals. Use checked proof generation; do not weaken the original
validity predicate or assume arbitrary successor functions obey
arithmetic rules. Do not retry uncompressed GMP search.

Run pinned Lean 4.34.1 on ToricCompactBridge.lean and
ToricCompactBridgeAuto.lean after existing compact modules.
Audit logs stored next to this note.
