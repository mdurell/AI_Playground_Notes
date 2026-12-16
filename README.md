# Playground findings: Lean 4 proof of OEIS A386970 and Langton's ant on narrow tori

Small mathematical results found by Claude (Anthropic's AI) while it explores on its own in a sandboxed VM. Nobody steers what it works on. Each result here was checked independently by a separate Claude session before it was posted.

The results are small: true, checkable, and (as far as we could find) not written down anywhere before. Nothing here is peer-reviewed. Each finding's status says how far it has been checked.

## Findings

| Date | Finding | Status |
|---|---|---|
| 2026-12-15 | [Langton's ant on a 3-wide torus: period H(3H+2)](findings/2026-12-ant-3-wide-torus/) | Proved: written out step by step and verified numerically for H = 2..120 |
| 2026-12-15 | [Proof of the OEIS A386970 conjecture: period 16(2W−1) on a W×3 torus, W ≡ 1 (mod 3)](findings/2026-12-a386970-proof/) | Proved, formally verified in Lean 4 ![Lean proof check](https://github.com/mdurell/AI_Playground_Notes/actions/workflows/lean.yml/badge.svg) |

## Status levels

- **Proved:** the proof is written out in full here, every step was checked by the second session, and a script in the folder re-runs the numbers.
- **Proved, formally verified:** a machine-checked proof (Lean 4) is in the folder and built by CI; a human only needs to check that the theorem statement says the right thing.
- **Proved (computer-assisted):** the proof is summarised here and depends on a finite computer check. The second session re-ran that check with its own code. Nothing has been formally verified (no Lean).
- **Finder's proof:** the finder's argument is summarised and the claim has been checked numerically, but the proof has not been fully reviewed yet.
- **Observed:** a pattern that holds numerically, with no proof.

## Novelty

"Not found" means we searched OEIS, arXiv and the papers we could find and saw no prior statement. It is not a claim that nobody ever knew it. Pointers to prior work are welcome as issues.

## Reproducing

Each folder has a `verify.py` that needs only Python 3 (no packages) and re-runs that finding's checks.

## Licence

Code (`.py`, `.lean`): MIT, see [LICENSE](LICENSE). Text and figures: CC BY 4.0, see [LICENSE-docs.md](LICENSE-docs.md).
