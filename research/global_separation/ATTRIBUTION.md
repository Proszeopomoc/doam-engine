# Attribution of the global-separation research (draft, 2026-12-18)

Author and owner of all work: Michal Machura. AI assistance was used
throughout; the author is responsible for every claim. This file records
which assistant produced which part, as far as the repository shows.
It will be refined after reviewing the ChatGPT conversation export.

## Author with ChatGPT/Codex (repository history up to 2026-12-17)
- DOAM engine and benchmark; New Hard formulation and Gaussian orbital
  coordinates; modular gates (48, 240, 7, 107).
- Binary orbit chain: BinaryOrbit (exact_digits, iff_stop, unique,
  global_iff), BinaryStep, BinaryDeadline, BinaryJump, ZeroWindow,
  GlobalPhaseEscape.
- Zero triple k^2 + w^2 = 13^n N(D), RadicalLaws bridge, conditional
  and tight abc upper bounds (CONDITIONAL_UPPER, UPPER_TIGHT,
  HardABCBridge, UpperTightCore); OpenAI EffectiveABC and Alpoge ABC
  integrations (CONCRETE_ALPOGE_UPPER, CONCRETE_DIRECT_ABC).
- 13-adic and joint 65 contact gaps, archived lower bound 2^37767,
  prime contact generator and exact gate formula, rational twist and
  Galois norm bridge, Frobenius/prime-proximity obstruction
  (UPPER_ROUTES section 5), Baker-Wustholz audits.

## Claude (Anthropic), 2026-12-17/18
- SCHANUEL_LOW_DESCENT.md: review of Schanuel-based methods; observation
  that the LOW auxiliary sequences of New Hard are the shifted family
  E(c,d,m) = m + 65^c S(m+d) (common norm 65); conditional descent.
- BAKER_EXPLICIT_ABC.md: use of Baker's explicit abc conjecture with
  Robin's bound on the existing zero triple; weaker sufficient
  hypothesis; section 7 (why the Alpoge tower route cannot reach the
  lower bound).
- baker_conditional/: LowerBound257 (kernel-evaluated digits, no zero
  below 2^257), BakerConditional (assembly, hard_agree), DescentStep.
- Lean audit of the 2026-12-17 binary chain axioms (native_decide
  dependence of window_phase and global_iff_* via ZeroPhase).

## Author's own ideas and hints (to be completed from the ChatGPT export)

- 11 Dec 2026: suggested changing the number system in the primality-criterion work (screenshots).
- Direction choices recorded in this conversation: orbits/angular velocities, a constant "speed of light" bound, the 3-orbit / 9-option idea, zero exclusion via the 13/5/65 contacts, Baker hypothesis deserves a closer look (17 Dec).
- ...

## Publication

Published: aiXiv:2612.07002, https://aixiv.online/abs/2612.07002 (18 Dec 2026). Public code: https://github.com/Proszeopomoc/skolem-order6-lean/tree/new-hard-baker-conditional

The AI-use statement on aiXiv says: interactive conversations, no unattended agent; ChatGPT for the earlier methods and first Lean proofs; Claude for the Baker+Robin step, the new Lean files and the draft. It can be revised with `aixiv edit 2612.07002 --ai-statement ...` once the ChatGPT export is reviewed.

## Verified chronology (GitHub server timestamps, UTC; checked 2026-12-18)

| When (UTC) | Who | What | Evidence |
|---|---|---|---|
| 11 Dec 02:52 | TORNADOG69 | elementary proof for survey eq. (13) | skolem-2520 commit a6db616 |
| 11 Dec ~18:22 | author (with ChatGPT) | primality criterion experiments; author's suggestion to change the number system (about 1000x smaller moduli) | author's screenshots, 11 Dec 19:22 local |
| 12 Dec | TORNADOG69 | PR #12: one local zero per prime (2-adic dilation on n = 4 mod 16), no zero below 10^4341328 | PR #12 |
| 13 Dec 15:45 | author (with ChatGPT) | Lean: zero => coprime triple with c^9 > rad(abc)^10 (HardABCBridge) plus Mathlib radical adapter; CI PASS | doam-engine commit 257710b, Actions run 49129657622 |
| 13 Dec 21:23 | author | same files pushed to skolem-new-hard-order6 (LEAN_ABC_BRIDGE.md) | push event a13fc6a |
| 14 Dec | TORNADOG69 | PR #27 abc-cutoff reduction (not formalized); PR #29 Baker explicit abc + Robin => no zeros (not formalized) | PRs #27, #29 |
| 16-17 Dec | author (with ChatGPT) | Lean BinaryOrbit.exact_digits (2-adic case of the PR #12 idea) | doam-engine 9c7fdeb (17 Dec) |
| 17 Dec | author + Claude | Baker/Robin step enters the author's work (after PR #29) | doam-engine 5b7a942 |
| 18 Dec | author + Claude | aiXiv:2612.07002 v1; v2 and v3 add the credits above | aiXiv |

Consequences: the Lean-formalized reduction to an abc inequality is the
author's and predates PR #27; Baker+Robin => no zeros is first in PR #29;
the local-zero pinning idea is first in PR #12. The two lines of work ran in
parallel on the public SKOLEM-tool instance; the author's DOAM benchmark of
13 Dec already cited skolem-2520 PRs #14/#18.
