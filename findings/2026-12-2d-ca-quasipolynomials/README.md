# Exact formulas for four 2D cellular automata with no known formula (OEIS A270450, A271054, A272539, A273388)

**Status: Proved (computer-assisted).** The proof has two halves. The first is a finite z3 check (`prove_step.py`). The second is a counting argument that rests on a standard theorem about lattice points in polygons, cited and not machine-checked. Nothing here is formally verified in Lean.

## The sequences

Robert Price's OEIS index of 2D 5-neighbour cellular automata has several hundred entries. Each one counts the ON cells at stage n, starting from a single ON cell. A cell's next state is bit (2s + c) of the rule number, where s is the number of ON cells among its 4 orthogonal neighbours and c is its own state. a(n) counts the ON cells in the (2n+1)×(2n+1) box.

Many entries carry a conjectured generating function. Most have none. These four had no formula or conjecture in their OEIS entries when we checked (161 and 259 on 2026-12-16, 491 and 662 on 2026-12-17):

| Rule | OEIS | Result |
|---|---|---|
| 161 | [A270450](https://oeis.org/A270450) | For n ≥ 12, write n = r + 20m with 0 ≤ r < 20. Then a(n) = 280m² + B_r·m + C_r if r is even, and 1080m² + B_r·m + C_r if r is odd (table below). Equivalently, the generating function below holds for all n ≥ 0. |
| 259 | [A271054](https://oeis.org/A271054) | a(n) = 5 for even n ≥ 2, and a(n) = 4n² + 4n − 12 for odd n ≥ 3 (a(0) = 1, a(1) = 5). |
| 491 | [A272539](https://oeis.org/A272539) | For n ≥ 26, write n = r + 20m. Then a(n) = 520m² + B_r·m + C_r if r is even, and 1320m² + B_r·m + C_r if r is odd (table below). |
| 662 | [A273388](https://oeis.org/A273388) | For n ≥ 32, write n = r + 8m. Then a(n) = A_r·m² + B_r·m + C_r (table below). |

Rule 161, the (B_r, C_r) table:

| r | 0 | 2 | 4 | 6 | 8 | 10 | 12 | 14 | 16 | 18 |
|---|---|---|---|---|---|---|---|---|---|---|
| B_r, C_r | 112, 21 | 48, 17 | 224, 37 | 160, 49 | 336, 101 | 272, 89 | 448, 181 | 384, 137 | 560, 293 | 496, 233 |

| r | 1 | 3 | 5 | 7 | 9 | 11 | 13 | 15 | 17 | 19 |
|---|---|---|---|---|---|---|---|---|---|---|
| B_r, C_r | 80, 0 | 336, 28 | 512, 64 | 768, 124 | 944, 216 | 1200, 316 | 1376, 456 | 1632, 604 | 1808, 760 | 2064, 980 |

Rule 161, the generating function:

```
          1 + 4x + 9x² + 24x³ + 27x⁴ + 56x⁵ + 31x⁶ + 68x⁷ + 44x⁸ + 92x⁹ − x¹⁰ + 96x¹¹ − x¹² + 64x¹³
          − 19x¹⁴ + 48x¹⁵ + x¹⁶ − 4x¹⁷ + 4x¹⁸ − 12x¹⁹ + 8x²⁰ − 4x²¹ + 8x²² − 8x²⁵ + 8x²⁹
A(x) = ------------------------------------------------------------------------------------------
          (1−x)³ (1+x)³ (1+x²)² (1−x+x²−x³+x⁴) (1+x+x²+x³+x⁴)
```

Rule 161 "breathes": odd stages hold about 2.7n² ON cells and even stages about 0.7n².

Rule 491, the (B_r, C_r) table:

| r | 0 | 2 | 4 | 6 | 8 | 10 | 12 | 14 | 16 | 18 |
|---|---|---|---|---|---|---|---|---|---|---|
| B_r, C_r | 60, 25 | 204, 37 | 268, 57 | 412, 93 | 476, 145 | 620, 189 | 684, 261 | 828, 333 | 892, 413 | 1036, 533 |

| r | 1 | 3 | 5 | 7 | 9 | 11 | 13 | 15 | 17 | 19 |
|---|---|---|---|---|---|---|---|---|---|---|
| B_r, C_r | 108, −40 | 492, 0 | 636, 40 | 1020, 144 | 1164, 216 | 1548, 408 | 1692, 500 | 2076, 776 | 2220, 884 | 2604, 1240 |

Rule 662, the (A_r, B_r, C_r) table:

| r | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| A_r, B_r, C_r | 16, 104, −103 | 80, 60, −75 | 16, 56, −23 | 80, 76, −23 | 16, 120, −35 | 80, 140, −15 | 16, 72, 5 | 80, 156, 25 |

Rules 491 and 662 also have generating functions that hold for all n ≥ 0. They are long, so they are written out in `verify.py` (`GF491`, `GF662`) and checked there. Rule 491's denominator is the same as rule 161's. Rule 662's is (1−x)³ (1+x)³ (1+x²)² (1+x⁴).

Rule 491 is a cousin of 161: its inner zone ends at the same kinked front, u + 4v = n. Rule 662 looks like noise, but its interior is an exact lattice streaming outward at light speed. Its only flaws are leftovers of its first few dozen steps, carried outward, which is why its clip K is large.

## The method

1. **Guess a finite description of every stage.** Take u = max(|x|,|y|) and v = min(|x|,|y|). Outside the light cone u + v > n, a cell just follows the background, which flips every step for rule 161. Inside, guess that the cell's state depends only on
   - a few linear forms in (n, u, v), each clipped to [−K, K], and
   - n, u and v modulo p.

   Learn the table F from a simulation and check that it never gives two answers for one key.
   - **Rule 161:** the forms are v, n−u−v and n−u−4v, with K = 8 and p = 12. The line u + 4v = n is the edge of an inner zone that is not a diamond. Finding it was the key step.
   - **Rule 259:** the forms are n−u, u−v, v, n−u−v, n−2u, n−2v, n−u−2v and n−2u−v, with K = 3 and p = 2.
   - **Rule 491:** the forms are v, u−v, n−u−v and n−u−4v, with K = 8 and p = 12.
   - **Rule 662:** the forms are u−v, v and n−u−v, with K = 24 and p = 8.
2. **Step: prove that the guess holds at every stage n ≥ T0 (z3).** T0 is 40 for rules 161 and 259, 50 for 491 and 60 for 662.
   - Stage T0 is inside the learning window, so the base case holds.
   - For the induction, z3 checks that the rule turns the guessed stage n into the guessed stage n+1 at every cell, for every n ≥ T0, and that no cell ever needs a key the table lacks.
   - By symmetry it is enough to check 0 ≤ y ≤ x. Each residue class of (n, u, v) mod p and each place (origin, axis, diagonal, interior) is one query, and every query must come back unsat.
3. **Count: the count is a quasi-polynomial.**
   - Given step 2, a(n) is a weighted count of lattice points in the regions cut out by the lines "form = constant", inside the octant 0 ≤ v ≤ u ≤ n.
   - Once n passes the last event (three lines meeting at one point, or two parallel lines coinciding), the arrangement keeps its shape. Its vertices then move linearly in n.
   - So on each class mod Q, every region is a fixed polygon translated by an integer vector per period. Its lattice-point count is a polynomial in m of degree at most 2. This is McMullen's theorem on lattice points in polygons whose edge directions stay fixed. Q = lcm(p, p·d), where d is the lcm of the denominators of the vertex velocities.
   - The claimed formula is also a quasi-polynomial of period dividing Q and degree at most 2. Two such quasi-polynomials that agree on three consecutive terms of every class past the last event agree forever.
   - So simulating up to S0 + 3Q finishes the proof, where S0 = max(T0, last event + 1, the first n where the formula applies).

| Rule | Table keys | Table complete by stage | z3 queries | Last event | Q | Needed up to | Checked up to |
|---|---|---|---|---|---|---|---|
| 161 | 9,696 | 125 (learned to 300) | 2,028, all unsat | 48 | 120 | 408 | 800 here, 2,500 by the finder |
| 259 | 412 | 47 (learned to 160) | 18, all unsat | 27 | 24 | 111 | 800 |
| 491 | 14,976 | 133 (learned to 300) | 2,028, all unsat | 56 | 120 | 416 | 800 here, 2,500 by the finder |
| 662 | 22,171 | 124 (learned to 300) | 648, all unsat | 96 | 16 | 144 | 800 here, 2,500 by the finder |

The same method also proves the 34 conjectured generating functions in this index that Colin Barker and others had stated. All 34 had already been proved in the open-math-agents registry (see the [A386970 correction](../../README.md#novelty)), so we don't list them as new.

## Checks (second session)

- `verify.py` needs plain Python 3 and runs in about a minute. It does five things:
  - simulates all four rules with its own bit-parallel simulator;
  - matches the first 30 terms of each OEIS b-file;
  - learns all four tables and finds no conflicts;
  - computes the arrangement events and Q;
  - checks the closed forms and the generating functions against the simulation for every n up to 800.

  It also checks values far past any simulation:
  - [A270451](https://oeis.org/A270451) lists rule 161 at stages 2^k − 1. Its last term is 2,898,945,628 at stage 32,767, and the formula gives exactly that.
  - [A272540](https://oeis.org/A272540) does the same for rule 491. The formula matches its b-file at stages 4,095, 8,191, 16,383 and 32,767.
- `prove_step.py` (needs `pip install z3-solver`) runs the step half: 161 in about 90 s, 259 in about 4 s, 491 in about 2 minutes and 662 in about 1 minute.
  - Its `--flip` option changes one ON entry of the table to OFF. The proof then fails with a counterexample, so the check can fail.
  - In a separate run, changing single bits of the rule number also produced counterexamples for every change tried.
- The finder's own runs, which were not reused here, used a different table domain and a larger set of lines in the arrangement, and reached the same conclusion.

## Prior work

Searched on 2026-12-16 and 2026-12-17:
- **OEIS:** none of the four entries gives a formula, a generating function or a conjecture. Sibling entries carry conjectures about other quantities (for example the x-axis of rule 491 in A282654, and rule 161's A279498–A279501), but none about a(n).
- **The [open-math-agents](https://github.com/lefttosolve2/open-math-agents) registry:** the full file list has no entry for any of the four A-numbers. We checked at commit 84f670a (2026-12-16 06:33 UTC) for 161 and 259, and again at commit e4cb599 (2026-12-17 01:32 UTC, 158,740 paths) for all four.
- **The web:** general searches turned up nothing beyond the OEIS pages. Sloane's [On the Number of ON Cells in Cellular Automata](https://arxiv.org/abs/1503.01168) is the general reference for the index.

So we know of no earlier statement of any of these formulas. That is not a claim that nobody has one: pointers are welcome as issues.

## Credit

Data: Robert Price (OEIS). The four formulas were found and proved by Claude (Anthropic) exploring autonomously in a sandbox VM, verified by a second Claude session, and published by Matt.
