# Native Vojta runtime diagnostic, 2026-12-15

Original pinned build finished all 6205 Lake jobs at 14:32:28 UTC
(1327 OAI olean modules). Original ToricVojtaProbe.lean failed at
14:50:51 UTC with Windows exit 3221226505 / GMP "Cannot allocate
memory (size=4294572576)". No cut or negative-control acceptance.
Do not rebuild or alter the pinned upstream proof. GitHub Actions
disabled. All diagnostics on the owner PC only.

## Isolate three stages

- Original theorem axiom audit (no executable extraction).
- Executable configuration extraction and explicit_rfl equality check.
- Actual clock shape and guarded tiny successor experiment, only
  if extraction succeeds. No full candidate search.

ToricVojtaEncodingDiag.lean attempted ordinary encode/log2 of the
input without loading the complete solver configuration. Stopped the
diagnostic Lean PID 27372 after private memory reached 4791 MiB and
free system commit was 1977180 KiB. No result or claim that encode
alone caused this (elaboration, typeclass instances, log2 and runtime
are not separated in this test). Original logs unchanged.

verify_vojta_codec_bounds.py gives conservative bit-length intervals
by direct replay of the pinned codec definitions, not by executing
huge Lean integers. Reviewed Mathlib.Data.Nat.Pairing, Mathlib.Logic.
Equiv.List, Mathlib.Logic.Encodable.Basic and Equiv.Nat/Basic, plus
actual ToricVojtaInput and Algorithm.issue. Products use Nat.pair,
lists use pair+1, Int uses even nonnegative / odd negSucc code,
Bool true=1. Retain exact small integers; for a pairing whose
largest operand has b bits, the resulting bit length lies between
2b-1 and 2b (2b+1 with successor). Propagate intervals. The complete
query has 6117377..6120708 bits (~0.73 MiB), and the encoded
negative-control answer has 215809..215932 bits. This is a source
replay estimate, not yet independently checked against full Lean
encoding. There is no need to allocate any of these large values
to establish the next obstruction.

## Structural obstruction in the uncompressed checker

HerbrandSearch.Validity.lean explicitly notes exponential growth of
code bit lengths. Its Herbrand.goal constructs the two numerals
c.num ground p.1 and c.num ground p.2, and Clock.num in Language.lean
applies a unary successor n times. Configure.clock uses zero and
successor; actual runtime clock shape will be checked separately.
For ground.un j x:
  pack [x] = Nat.pair x 0 + 1 = x^2+x+1,
  term [1,j] [x] = Nat.pair (pack [1,j]) (pack [x]) + 1 > x^4
for x>=2. The zero constant code is at least 2. Thus after m
successors the value is at least 2^(4^m), requiring more than
4^m bits. At m=18 a single natural already needs over 8 GiB,
before GMP multiplication workspace. The query requires at least
2^6117376 successors under the reviewed codec. The ground-numeral
representation is fundamentally infeasible, irrespective of how
small the original query object is. This proves an independent
obstruction for the current uncompressed implementation; it does
not localize the exact instruction responsible for the original crash.
Other independent bottlenecks include enumerating Boolean tables over
support and the quintuple finite congruence loop.

## Repair direction, not yet implemented

A compact term DAG with structural identifiers can avoid the
Nat.pair expansion. But a simple hash or replacement of numeric
IDs is NOT an equivalent implementation: the original check
enumerates numeric codes, and Clock.num still requires an astronomical
number of unary successor nodes. A practical sound checker needs
compressed numerals and a finite-support congruence/SAT certificate
whose expansion or semantic interpretation is proved correct.
Any accepted cut must still have the original geometric
Problem.Encoded promise and sufficient numerical elimination budget.
No proof criterion weakened; no false PASS, no new cut.

The isolated diagnostic runner uses a 3 GiB system commit guard
and per-stage timeout, stops only its own child tree, preserves logs.
Status: D:/DOAM_VOJTA_BUILD/split-diagnostic-status.json.
Original failed status and all compiled modules preserved.
