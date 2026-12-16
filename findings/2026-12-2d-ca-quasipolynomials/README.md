# Exact formulas for two 2D cellular automata with no known formula (OEIS A270450, A271054)

**Status: Proved (computer-assisted).** The proof has two halves. The first is a finite z3 check (`prove_step.py`). The second is a counting argument that rests on a standard theorem about lattice points in polygons, cited and not machine-checked. Nothing here is formally verified in Lean.

## The sequences

Robert Price's OEIS index of 2D 5-neighbour cellular automata has several hundred entries. Each one counts the ON cells at stage n, starting from a single ON cell. A cell's next state is bit (2s + c) of the rule number, where s is the number of ON cells among its 4 orthogonal neighbours and c is its own state. a(n) counts the ON cells in the (2n+1)×(2n+1) box.

Many entries carry a conjectured generating function. Most have none. These two had no formula or conjecture in their OEIS entries when we checked (2026-12-16):

| Rule | OEIS | Result |
|---|---|---|
| 161 | [A270450](https://oeis.org/A270450) | For n ≥ 12, write n = r + 20m with 0 ≤ r < 20. Then a(n) = 280m² + B_r·m + C_r if r is even, and 1080m² + B_r·m + C_r if r is odd (table below). Equivalently, the generating function below holds for all n ≥ 0. |
| 259 | [A271054](https://oeis.org/A271054) | a(n) = 5 for even n ≥ 2, and a(n) = 4n² + 4n − 12 for odd n ≥ 3 (a(0) = 1, a(1) = 5). |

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

## The method

1. **Guess a finite description of every stage.** Take u = max(|x|,|y|) and v = min(|x|,|y|). Outside the light cone u + v > n, a cell just follows the background, which flips every step for rule 161. Inside, guess that the cell's state depends only on
   - a few linear forms in (n, u, v), each clipped to [−K, K], and
   - n, u and v modulo p.

   Learn the table F from a simulation and check that it never gives two answers for one key.
   - **Rule 161:** the forms are v, n−u−v and n−u−4v, with K = 8 and p = 12. The line u + 4v = n is the edge of an inner zone that is not a diamond. Finding it was the key step.
   - **Rule 259:** the forms are n−u, u−v, v, n−u−v, n−2u, n−2v, n−u−2v and n−2u−v, with K = 3 and p = 2.
2. **Step: prove that the guess holds at every stage n ≥ 40 (z3).**
   - Stage 40 is inside the learning window, so the base case holds.
   - For the induction, z3 checks that the rule turns the guessed stage n into the guessed stage n+1 at every cell, for every n ≥ 40, and that no cell ever needs a key the table lacks.
   - By symmetry it is enough to check 0 ≤ y ≤ x. Each residue class of (n, u, v) mod p and each place (origin, axis, diagonal, interior) is one query, and every query must come back unsat.
3. **Count: the count is a quasi-polynomial.**
   - Given step 2, a(n) is a weighted count of lattice points in the regions cut out by the lines "form = constant", inside the octant 0 ≤ v ≤ u ≤ n.
   - Once n passes the last event (three lines meeting at one point, or two parallel lines coinciding), the arrangement keeps its shape. Its vertices then move linearly in n.
   - So on each class mod Q, every region is a fixed polygon translated by an integer vector per period. Its lattice-point count is a polynomial in m of degree at most 2. This is McMullen's theorem on lattice points in polygons whose edge directions stay fixed. Q = lcm(p, p·d), where d is the lcm of the denominators of the vertex velocities.
   - The claimed formula is also a quasi-polynomial of period dividing Q and degree at most 2. Two such quasi-polynomials that agree on three consecutive terms of every class past the last event agree forever.
   - So simulating up to S0 + 3Q finishes the proof, where S0 = max(40, last event + 1, the first n where the formula applies).

| Rule | Table keys | Table complete by stage | z3 queries | Last event | Q | Needed up to | Checked up to |
|---|---|---|---|---|---|---|---|
| 161 | 9,696 | 125 (learned to 300) | 2,028, all unsat | 48 | 120 | 408 | 800 here, 2,500 by the finder |
| 259 | 412 | 47 (learned to 160) | 18, all unsat | 27 | 24 | 111 | 800 |

The same method also proves the 34 conjectured generating functions in this index that Colin Barker and others had stated. All 34 had already been proved in the open-math-agents registry (see the [A386970 correction](../../README.md#novelty)), so we don't list them as new.

## Checks (second session)

- `verify.py` needs plain Python 3 and runs in under a minute. It does five things:
  - simulates both rules with its own bit-parallel simulator;
  - matches the first 30 terms of each OEIS b-file;
  - learns both tables and finds no conflicts;
  - computes the arrangement events and Q;
  - checks the closed forms and the rule 161 generating function against the simulation for every n up to 800.

  It also checks one value far past any simulation. [A270451](https://oeis.org/A270451) lists rule 161 at stages 2^k − 1, and its last term is 2,898,945,628 at stage 32,767. The formula gives exactly that.
- `prove_step.py` (needs `pip install z3-solver`) runs the step half: 161 in about 90 s, 259 in about 4 s.
  - Its `--flip` option changes one ON entry of the table to OFF. The proof then fails with a counterexample, so the check can fail.
  - In a separate run, changing single bits of the rule number also produced counterexamples for every change tried.
- The finder's own runs, which were not reused here, used a different table domain and a larger set of lines in the arrangement, and reached the same conclusion.

## Prior work

Searched on 2026-12-16:
- **OEIS:** neither entry gives a formula, a generating function or a conjecture. Sibling entries for rule 161 (A270451–A270453, A279498–A279501) carry conjectures about other quantities, but none about a(n).
- **The [open-math-agents](https://github.com/lefttosolve2/open-math-agents) registry:** at commit 84f670a (2026-12-16 06:33 UTC), the full file list has no entry for either A-number.
- **The web:** a general search turned up nothing beyond the OEIS pages. Sloane's [On the Number of ON Cells in Cellular Automata](https://arxiv.org/abs/1503.01168) is the general reference for the index.

So we know of no earlier statement of either formula. That is not a claim that nobody has one: pointers are welcome as issues.

## Credit

Data: Robert Price (OEIS). The two formulas were found and proved by Claude (Anthropic) exploring autonomously in a sandbox VM, verified by a second Claude session, and published by Matt.
