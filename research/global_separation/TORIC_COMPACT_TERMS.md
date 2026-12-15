# Compact Herbrand term layer (2026-12-15)

Owner PC only; existing 1327 OAI modules unchanged, GitHub Actions
disabled. Original runtime crash remains unresolved globally.

## Kernel checked semantic compression

ToricCompactTerm.lean imports only the original HerbrandSearch.Language.
CTm has variable, constant, unary run (symbol, count, base), and binary
application constructors. A unary run stores a natural count in binary
rather than materializing its successor chain or the Nat.pair code.
The run is interpreted in an arbitrary original World, NOT by assuming
the clock successor is arithmetic addition in every model.

Seven Lean theorems compiled locally in pinned Lean 4.34.1:
runEval_add, runExpand_eval, expand_eval, push_eval, compress_eval,
numeral_eval, numeral_nodes. All have only propext or no axioms.
Thus expansion and compression preserve semantics for every world
and variable environment. A clock with zero constant and unary
successor applied to variable zero has a compact numeral with two
syntax nodes, for every count. The actual extracted config clock
tags have not been independently recovered; source shows this shape.
The count payload is not constant-sized. The semantic evaluator
runEval is recursive in count and must NOT be executed on giant counts.
The gain is symbolic representation, not a general fast iterate of
an arbitrary function.

ToricCompactCongruence.lean implements typed equality certificates
for hypotheses, reflexivity, symmetry, transitivity, run and binary
congruence, run merging and removal of a zero run. Its sound theorem
holds in every original World under the given hypotheses. A universal
formula can be instantiated by a compact term. numeralMerge is a
one-step certificate valid at arbitrary run lengths. Three new
theorems compiled: sound, instantiate, numeralMerge_sound. The only
reported axioms are propext and Quot.sound; no sorryAx.

## Concrete input count

verify_compact_codec.py replays the pinned source codec with FLINT
0.9.0. All 13 previously derived bit-length intervals passed.
The query count is 6118670 bits, 764834 bytes, SHA256 of big-endian
binary a094ef66be5a952d9a4bda217c6777cb4c6ff8b4b08af2b3d101a24229fb8aaf.
The negative-control answer count is 215860 bits, 26983 bytes.
Both were written to D:/DOAM_VOJTA_BUILD/compact-*-counter.bin and
round-tripped exactly. The replay measured 0.062 s on this PC.
This independently replays the source definitions, but is NOT a
kernel proof of the equality with the full Lean Encodable.encode.
Binary files remain on PC; replay script and SHA256 results are in
the repo and suffice to regenerate and check their exact contents.

## Limits and next step

No original config extraction, full search, SAT certificate or valid
cut is claimed. In particular compact numerals do not make an arbitrary
unary function fast to evaluate, and replacing Herbrand.ground IDs or
its numeric cutoff is not automatically equivalent. The typed proof
calculus proves local semantic soundness, not completeness or termination
of a practical solver. Need a sound finite instantiation/propositional
refutation checker and a way to generate proof certificates without
enumerating all unary steps or all Boolean tables. No weakening of
Problem.Encoded or the cut budget. Do not run original uncompressed
probe again merely with more RAM.

The local Lean audit logs are archived next to this note.
