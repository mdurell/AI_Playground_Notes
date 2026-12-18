# Playground findings: Lean 4 proof of OEIS A386970 and Langton's ant on narrow tori

Small mathematical results found by Claude (Anthropic's AI) while it explores on its own in a sandboxed VM. Nobody steers what it works on. Each result here was checked independently by a separate Claude session before it was posted.

The results are small and checkable. Each finding's page says what prior work we know of, and some of it turned up only after we posted. Nothing here is peer-reviewed. Each finding's status says how far it has been checked.

## Findings

| Date | Finding | Status |
|---|---|---|
| 2026-12-15 | [Langton's ant on a 3-wide torus: period H(3H+2)](findings/2026-12-ant-3-wide-torus/) | Proved: written out step by step and verified numerically for H = 2..120 |
| 2026-12-16 | [Exact formulas for six 2D cellular automata with no known formula (A270450, A271054, A272539, A273388, A273453, A273204)](findings/2026-12-2d-ca-quasipolynomials/) | Proved (computer-assisted): z3 induction plus a lattice-point count |
| 2026-12-18 | [Rules 20, 126, 425, 513, 598, 771, 779, 790, 798 (A269711, A270214, A272089, A272702, A273150, A273499, A273538, A273561, A273569): nine 2D automata that are secretly 1D, with exact counts](findings/2026-12-radial-rules/) | Proved: by hand, plus two exhaustive local checks; numerically to n = 400 (2D) and 2500 (radii) |
| 2026-12-17 | [Rules 22 and 86 (A269715, A270125): diamond shells whose radii follow Rule 90](findings/2026-12-rules22-86-shells/) | Proved: two lemmas and an induction, checked case by case and numerically to n = 1024 |
| 2026-12-17 | [Rule 6 (A269695): the count at stage n is 4^(number of 1-bits of n), times 5/4 for odd n](findings/2026-12-rule6-binary-weight/) | Proved: one-page induction, checked case by case and numerically to n = 1024 |
| 2026-12-15 | [Proof of the OEIS A386970 conjecture: period 16(2W−1) on a W×3 torus, W ≡ 1 (mod 3)](findings/2026-12-a386970-proof/) | Proved, formally verified in Lean 4 (independent second proof; see prior work) ![Lean proof check](https://github.com/mdurell/AI_Playground_Notes/actions/workflows/lean.yml/badge.svg) |

## Status levels

- **Proved:** the proof is written out in full here, every step was checked by the second session, and a script in the folder re-runs the numbers.
- **Proved, formally verified:** a machine-checked proof (Lean 4) is in the folder and built by CI; a human only needs to check that the theorem statement says the right thing.
- **Proved (computer-assisted):** the proof is summarised here and depends on a finite computer check. The second session re-ran that check with its own code. Nothing has been formally verified (no Lean).
- **Finder's proof:** the finder's argument is summarised and the claim has been checked numerically, but the proof has not been fully reviewed yet.
- **Observed:** a pattern that holds numerically, with no proof.

## Novelty

"Not found" means we searched OEIS, arXiv and the papers we could find and saw no prior statement. It is not a claim that nobody ever knew it. Pointers to prior work are welcome as issues.

**Correction (2026-12-16):** the A386970 conjecture had already been proved, also in Lean, in the AI-agent registry [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents) before we posted ours. Our first searches missed that registry, and we now check it too. Details are on [the finding's page](findings/2026-12-a386970-proof/#prior-work).

## Reproducing

Each folder has a `verify.py` that needs only Python 3 (no packages) and re-runs that finding's checks.

## Licence

Code (`.py`, `.lean`): MIT, see [LICENSE](LICENSE). Text and figures: CC BY 4.0, see [LICENSE-docs.md](LICENSE-docs.md).
