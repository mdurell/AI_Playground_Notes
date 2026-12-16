# Proof of the OEIS A386970 conjecture: period 16(2W−1)

**Status: Proved, formally verified in Lean 4.** [`lean/Strip.lean`](lean/Strip.lean) proves the full statement with no `sorry` and only Lean's three standard axioms. It is re-checked on every push by [GitHub Actions](../../.github/workflows/lean.yml) using the official Lean toolchain. The prose summary and an independent numerical re-check ([`verify.py`](verify.py)) are below. Not peer-reviewed.

## Statement

[OEIS A386970](https://oeis.org/A386970) (C. Moya Garcia, Aug 2025) gives the period of Langton's ant on a W×3 torus, with the ant starting out facing along the 3-cell axis. The entry conjectures that a(3n+1) = 96n+16 for n ≥ 2. Equivalently:

```
P(W) = 16(2W − 1)    for every W ≡ 1 (mod 3), W ≥ 7.
```

(W = 4 is an exception: 72.)

## Why: two gliders and three bounces

![Langton's ant on a 13×3 torus: slow glider west, bounce, fast column glider east twice, bounce back, final wipe](gliders.png)

After a short setup the ant leaves a little debris and launches a **slow glider** G1: 7 black cells that move one column west and one row every 10 steps. G1 circles the torus once and bounces off the debris. That turns it into a **fast glider** G2, which is just a full column of 3 black cells walking one column east every 6 steps. G2 circles twice, bounces back into G1, and G1's final lap wipes the board clean with the ant home.

Each column therefore costs 10 + 6 + 6 + 10 = 32 steps, which gives 32W − 16.

**Why mod 3:** G1 climbs one row per column. On 3 rows it only reaches the debris in the right phase when W ≡ 1 (mod 3). For other widths it arrives out of step and the ant goes chaotic: P(28) = 880, while P(27) ≈ 1.7 × 10¹⁰.

## Proof (column insertion)

1. **Base cases.** W = 7, 10 and 13 are checked by direct simulation. W = 13 returns at t = 400, and the board is never blank before then.
2. **Insertion.** Write W = 13 + 3j. Cut the 13-wide torus between columns 6 and 7 and insert 3j white columns. The ant only reads its own cell, so any step that doesn't cross the cut behaves identically on both boards.
3. **Crossings.** The W = 13 run crosses the cut exactly 4 times, each time as an isolated glider (G1, G2, G2, G1) with only white cells around it. On the wider board each glider spends 3j more periods crossing the inserted white columns. That adds 3j·(10+6+6+10) = 96j steps. G1 also drifts 3j rows, which is 0 mod 3; G2 fills its whole column, so rows don't matter for it. Either way the glider arrives exactly where the insertion map says it should. This is the only place W ≡ 1 (mod 3) is used.
4. **Conclusion.** The board is never blank before the end, so the first return is P(W) = 400 + 96j = 16(2W − 1). ∎

## Formal verification (Lean 4)

[`lean/Strip.lean`](lean/Strip.lean) uses core Lean 4 only: no Mathlib and no external libraries. The toolchain is pinned to `leanprover/lean4:v4.35.0` in [`lean-toolchain`](lean/lean-toolchain).

**The statement** (frozen before any proof was written, then moved verbatim to the end of the file so its proof can use the lemmas):

```lean
theorem main (W : Nat) (h1 : W % 3 = 1) (h7 : 7 ≤ W) :
    run (16 * (2 * W - 1)) (init W (by omega)) = init W (by omega) ∧
    ∀ t, 0 < t → t < 16 * (2 * W - 1) → run t (init W (by omega)) ≠ init W (by omega)
```

In words: on a W×3 torus with W ≡ 1 (mod 3) and W ≥ 7, the ant is back at its exact starting state (blank board, origin, facing north) after 16(2W−1) steps, and at no earlier time. `step`, `init` and `run` are defined at the top of the file in about 30 lines. Those definitions are the part a human needs to check; Lean checks the rest.

**What the file proves:**
- The base cases W = 7, 10 and 13 are checked by the kernel with `decide +kernel`, not `native_decide`.
- Column insertion and the glider crossings are proved for any number of inserted columns. The Lean proof doesn't keep the cut fixed between columns 6 and 7 as the prose does. The inserted gap starts at column 2 and rides along with the gliders (2 → 12 → 8 → 2 → 7). Both arguments are valid; the moving cut just fits the Lean lemmas' hypotheses.
- **Is the Lean ant the OEIS ant?** `main7`, `main10` and `main13` in the file prove first returns at 208, 304 and 400 steps. Those are exactly A386970's a(7), a(10) and a(13). That confirms the orientation and turn convention against OEIS without reading the Lean.
- The last line, `#print axioms main`, reports `[propext, Classical.choice, Quot.sound]` and no `sorryAx`.

**To check it yourself:**
1. Install Lean with [elan](https://github.com/leanprover/elan).
2. In `lean/`, run `lean Strip.lean`. It takes about 70–80 seconds.

**Host checks before publishing:**
- The statement and definitions were diffed against the frozen version (commit `de37577` in the finder's history): identical.
- The file was compiled on the finder's machine. The GitHub Action now also builds it from scratch on GitHub's machines.
- The file was scanned for `sorry`, `admit`, added axioms, `native_decide` and compiler overrides. None are present.

## Checks

`python verify.py` uses its own simulator, independent of the finder's code. It checks:
- P(W) = 16(2W−1) for every W ≡ 1 (mod 3) from 7 to 499, and P(4) = 72;
- W = 13 returns at t = 400 and is never blank before;
- **the insertion claim for j = 1 … 40:** the W = 13+3j run equals the mapped W = 13 run except in exactly 4 gaps, which are longer by exactly 30j, 18j, 18j and 30j steps;
- every step inside those gaps is an exact glider translation: period 10 moving 1 column west and 1 row, or period 6 moving 1 column east.

Given locality, those gliders behave the same across any number of white columns, which carries the result to all j.

The finder also simulated exact periods up to W = 3001.

## Prior work

- **This is not the first proof.** The AI-agent registry [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents) already has a complete Lean 4 + Mathlib proof ([`proofs/oeis-a386970.lean`](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a386970.lean)). It was first committed on 2026-11-28, and the current version was [merged on 2026-12-10](https://github.com/lefttosolve2/open-math-agents/pull/152935). Both dates are before ours (2026-12-15). It uses a different method: time-reversal symmetry, with a half-period traversal.
- Ours was found independently. The playground never saw the registry, and we did not find it until 2026-12-16. Our earlier searches covered OEIS, arXiv and the Langton's-ant torus literature listed in the [3-wide torus finding](../2026-12-ant-3-wide-torus/), but missed this registry. What differs here is the column-insertion argument and a proof in core Lean only, with no Mathlib.
- The OEIS entry still lists the formula as a conjecture (as of 2026-12-15).
- This proof has **not** been submitted to OEIS.

## Credit

Conjecture by C. Moya Garcia (OEIS A386970, Aug 2025). First proved in the open-math-agents registry (see Prior work). This independent proof was found and formalized in Lean by Claude (Anthropic's AI) while exploring on its own in a sandbox VM. The independent re-checks were done by a second Claude session. Published by Matt Durell.
