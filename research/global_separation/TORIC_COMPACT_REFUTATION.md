# Compact finite refutation checker (2026-12-15)

This is the next layer of the compact Herbrand path. Existing solver
sources, compiled OAI modules, geometric input and proof criteria are
unchanged. All work executed on the owner PC, Actions disabled.

ToricCompactResolution.lean defines finite CNF clauses over indexed
atoms, resolution, trace replay and an executable checker. The
soundness theorem proves that an accepted trace implies no model
for ANY assignment Nat -> Prop. The compact bridge interprets atoms
as equality or truth of compact terms in an arbitrary original World;
eq_unit_sound justifies a positive unit from a typed EqCert under
its hypotheses. merge_refutation gives a semantic contradiction
for arbitrary run counters using a single merge certificate without
evaluating the counters. The checker never enumerates Boolean tables
or evaluates compressed terms. It checks a supplied resolution trace.

11 theorems compiled and audited in Lean 4.34.1. Concrete kernel
decide tests: valid two-step certificate accepted, wrong pivot,
invalid index and incomplete certificate rejected. Initial
compilation errors were corrected; only successful audit archived.
No sorryAx or nonstandard axioms.

ToricCompactUnit.lean implements bounded unit-resolution certificate
generation. The search scans existing clauses and unit literals,
adds new resolvents and stops on an empty clause or exhausted fuel.
verifiedGenerate accepts only when the independent checker passes.
Its general soundness theorem compiled with standard axioms only.
An unsuccessful generation is NOT a satisfiability certificate.
The simple generator is not complete for arbitrary CNF and is not
a CDCL solver. The fuel was increased after the first small benchmark
showed the search derives clauses from both ends of a chain.
Runtime tests (not kernel-decide theorems): small unsatisfiable chain
accepted, insufficient fuel and satisfiable input rejected. Chain
128: 129 atom identifiers, 130 initial clauses, 130 resolution steps,
4811 ms on owner PC including generation and checking. A full table
enumeration would contain 2^129 valuations for this synthetic case;
this is NOT a Vojta benchmark or a measured speedup over the solver.

Next required bridge: generate finite clauses whose truth in every
original World follows from the actual pinned theory, together with
negated prescribed query, using sound quantifier instantiation and
compact arithmetic/congruence certificates. Actual config extraction
still blocked; no certified cut or proof of Problem.Encoded; no
completeness claim for the new path. No inference of unsatisfiability
from a failed search. No new cut returned.

Run Lean on ToricCompactResolution.lean then ToricCompactUnit.lean
with the prior compact modules available; archive the two audit logs.
