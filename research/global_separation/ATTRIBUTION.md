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

## Author's own ideas and hints (to be filled in by the author)
- ...

## Publication

Published: aiXiv:2612.07002, https://aixiv.online/abs/2612.07002 (18 Dec 2026). Public code: https://github.com/Proszeopomoc/skolem-order6-lean/tree/new-hard-baker-conditional

The AI-use statement on aiXiv says: interactive conversations, no unattended agent; ChatGPT for the earlier methods and first Lean proofs; Claude for the Baker+Robin step, the new Lean files and the draft. It can be revised with `aixiv edit 2612.07002 --ai-statement ...` once the ChatGPT export is reviewed.
