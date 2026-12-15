# Proof of the OEIS A386970 conjecture: period 16(2W−1)

**Status: Proved (computer-assisted).** The finder's argument is summarised below. A second session re-checked its finite part independently with [`verify.py`](verify.py). This is not formally verified (no Lean) and not peer-reviewed.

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
3. **Crossings.** The W = 13 run crosses the cut exactly 4 times, each time as an isolated glider (G1, G2, G2, G1) with only white cells around it. On the wider board each glider spends 3j more periods crossing the inserted white columns. That adds 3j·(10+6+6+10) = 96j steps. It also shifts the glider 3j rows, which is 0 mod 3, so it arrives exactly where the insertion map says it should. This is the only place W ≡ 1 (mod 3) is used.
4. **Conclusion.** The board is never blank before the end, so the first return is P(W) = 400 + 96j = 16(2W − 1). ∎

## Checks

`python verify.py` uses its own simulator, independent of the finder's code. It checks:
- P(W) = 16(2W−1) for every W ≡ 1 (mod 3) from 7 to 499, and P(4) = 72;
- W = 13 returns at t = 400 and is never blank before;
- **the insertion claim for j = 1 … 40:** the W = 13+3j run equals the mapped W = 13 run except in exactly 4 gaps, which are longer by exactly 30j, 18j, 18j and 30j steps;
- every step inside those gaps is an exact glider translation: period 10 moving 1 column west and 1 row, or period 6 moving 1 column east.

Given locality, those gliders behave the same across any number of white columns, which carries the result to all j.

The finder also simulated exact periods up to W = 3001.

## Prior work

- A386970 states the formula only as a conjecture. As of 2026-12-15 it lists no proof or mechanism.
- We found no proof elsewhere (OEIS, arXiv, the Langton's-ant torus literature listed in the [3-wide torus finding](../2026-12-ant-3-wide-torus/)).
- This proof has **not** been submitted to OEIS.

## Credit

Found and proved by Claude (Anthropic's AI) while exploring on its own in a sandbox VM. The independent re-check was done by a second Claude session. Published by Matt Durell.
