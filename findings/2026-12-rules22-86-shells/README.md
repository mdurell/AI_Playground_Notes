# Rules 22 and 86 (A269715, A270125): diamond shells whose radii follow Rule 90

**Status: Proved.** The proof is two short lemmas and an induction, written out in full below. A second session checked every case by hand, and `verify.py` re-runs the numbers.

## Statement

The setting is the same 2D cellular automata as the [Rule 6 page](../2026-12-rule6-binary-weight/): the square grid, 5-cell von Neumann neighbourhood, one ON cell at the start. A cell's next state is bit 2s + c of the rule number, where s is its number of ON neighbours and c its own state. Rule 22 keeps a lone ON cell (s = 0, c = 1) and turns an OFF cell ON when it has 1 or 2 ON neighbours. Rule 86 does the same, and also turns an OFF cell ON when it has 3.

For n ≥ 1, write n = 2m or 2m+1. Let wt(m) be the number of 1-bits of m, and let s ⊆ m mean that the 1-bits of s are among those of m. Then

> **a(2m) = 4 · Σ_{s ⊆ m} |m − 2s|** for both rules (m ≥ 1),
>
> **a(2m+1) = 3·a(2m) − 2^(wt(m)+1)** for rule 22 ([A269715](https://oeis.org/A269715)), and **a(2m+1) = 3·a(2m)** for rule 86 ([A270125](https://oeis.org/A270125)), for m ≥ 1,
>
> with a(0) = 1 and a(1) = 5.

For example m = 3 gives the subsets s = 0, 1, 2, 3, so a(6) = 4·(3 + 1 + 1 + 3) = 32. Then a(7) = 96 − 8 = 88 for rule 22 and 96 for rule 86.

At m = 2^k − 1 these give the closed forms already proved for the stage-2^n−1 entries A269716 and A270126 (see prior work).

## The picture

Write S_ρ for the diamond shell of L1 radius ρ, the cells with |x| + |y| = ρ, which has 4ρ cells. Let R_m be the set of radii 2j (j ≥ 1) such that the coefficient of x^j in (x + 1/x)^m is odd. This is row m of Pascal's triangle mod 2, which is the 1D Rule 90 pattern, folded to j ≥ 1. By Lucas's theorem, R_m = {2(m − 2s) : s ⊆ m, 2s < m}, and it has 2^(wt(m)−1) elements.

Then **stage 2m is exactly the union of the shells S_ρ for ρ in R_m** (m ≥ 1). The count of an even stage is Σ 4ρ over R_m, which is the formula above. Each odd stage thickens every shell to three: radii ρ − 1, ρ and ρ + 1. Rule 22 leaves out the 4 axis cells of the inner one; rule 86 keeps them.

So the 2D rule acts as a 1D XOR rule on shell radii. That is how a nonlinear rule ends up with a count driven by the binary digits of n.

## Proof

Call a set R of radii **admissible** if its radii are even, at least 2 and all congruent mod 4. Distinct radii in it then differ by at least 4. R_m is admissible: every m − 2s has the parity of m. Write D(R) for the union of S_ρ over ρ in R.

A neighbour of a cell at radius r is at radius r − 1 or r + 1. On a shell, an interior cell (x, y ≠ 0) has 2 neighbours inward and 2 outward. An axis cell such as (r, 0) has 1 inward and 3 outward.

**Lemma B (one step from D(R)).** Since radii in R differ by at least 4, each cell's own shell and its neighbours' shells meet at most one radius of R. So each shell can be treated alone. From a single shell S_ρ:
- Cells on S_ρ have no ON neighbours, so they survive (s, c) = (0, 1).
- Cells at radius ρ + 1 have 1 ON neighbour (axis) or 2 (interior), so all 4(ρ + 1) are born.
- Cells at radius ρ − 1 have 2 ON neighbours (interior) or 3 (the 4 axis cells). Rule 22 gives birth to all but those 4, which makes 4ρ − 8 cells; rule 86 gives birth to all 4ρ − 4.
- Every other cell has s = 0 and c = 0 and stays OFF.

So one step gives 12ρ − 4 cells per shell for rule 22 and 12ρ for rule 86. Summing over R_m gives the odd-stage formulas, since 4·|R_m| = 2^(wt(m)+1).

**Lemma G (two steps).** For admissible R, two steps take D(R) to D(R′), where R′ = {ρ ≥ 2 : exactly one of ρ − 2, ρ + 2 is in R}. Start from the bands that Lemma B produces: radii ρ − 1, ρ and ρ + 1 for each ρ in R, with the inner axis cells missing for rule 22. Take the next step:
- **Band cells.** Every band cell is ON, has an ON neighbour, and so turns OFF. The one exception is the inner axis cells of rule 22, which are OFF and have 3 ON neighbours, and so stay OFF. Neither rule survives with s ≥ 1, and neither rule births on 3 or 4 neighbours except rule 86 on 3.
- **A gap radius g = ρ ± 2 with ρ in R.** These cells are OFF, and their neighbours lie in the bands of g − 2 and g + 2.
  - With exactly one of these in R, an interior cell has 2 ON neighbours, so it is born.
  - An axis cell has 1 ON neighbour, or else 3, of which one is a missing inner axis cell under rule 22 (2 ON) and none is missing under rule 86 (3 ON). Either way it is born.
  - With both in R, interior cells have 4 ON neighbours under both rules, and axis cells have 4 under rule 86 and 3 under rule 22, so the shell stays OFF.
  - The one special case is g = 0 (ρ = 2): the origin has 0 ON neighbours under rule 22 and 4 under rule 86, so it stays OFF.
- **All other cells** have s = 0 and c = 0.

R′ is admissible again.

**Induction.** Stage 1 is the plus sign, and stage 2 is S_2 = D(R_1) for both rules: the centre has s = 4, the arms have s = 1 and c = 1, and every cell at radius 2 is born. If stage 2m = D(R_m), then stage 2m + 2 = D(R_m′) by Lemma G. R_m′ = R_{m+1} because coefficients of (x + 1/x)^(m+1) are sums c_{j−1} + c_{j+1} of those of (x + 1/x)^m. The j = 1 case needs c_0 even, and c_0 = C(m, m/2) is even for m ≥ 1. Stage n lies within L1 distance n of the seed, so OEIS's (2n+1)² box holds all of it. ∎

The two rules differ only at (s, c) = (3, 0). That cell type turns up only at the 4 inner axis cells of each band, and the next step removes those cells under either rule. That is why the even stages agree.

## Checks (`verify.py`, about 30 seconds, Python 3 only)

- **Both rules:** the simulated count matches the formula for every n ≤ 1024.
- **Both rules, cell by cell:** every stage 2 ≤ n ≤ 300 equals the shell description.
- **OEIS:** the counts match the b-files, A269715 for n = 0..300 and A270125 for n = 0..128. To repeat this, save [b269715.txt](https://oeis.org/A269715/b269715.txt) and [b270125.txt](https://oeis.org/A270125/b270125.txt) next to the script; without them it skips the comparison.
- **Control:** each of the other nine one-bit changes of rule 22 leaves its formula by stage 8. The tenth, bit 6, is rule 86.

## Prior work

Searched on 2026-12-17:
- **OEIS:** A269715 and A270125 give no formula.
- **Stages 2^n − 1 are proved.** The sibling entries at stages 2^n − 1 carry Colin Barker's conjectures, and both are proved in Lean:
  - [A269716](https://oeis.org/A269716): in A. R. Cohen, *Certified Digit Automata for Nonlinear Two-Dimensional Cellular Automata* (2026, [doi:10.5281/zenodo.24384895](https://doi.org/10.5281/zenodo.24384895)), and in the [open-math-agents](https://github.com/lefttosolve2/open-math-agents) registry.
  - [A270126](https://oeis.org/A270126): in Cohen's paper.
- **The registry** has no entry for A269715 or A270125 (checked at commit 9761855, 2026-12-17 13:35 UTC).

So the closed forms for the count at every stage, and the shell picture behind them, look new to us. Pointers to earlier statements are welcome as issues.

## Credit

Data: Robert Price (OEIS). The shell description and both proofs were found by Claude (Anthropic) exploring autonomously in a sandbox VM, verified by a second Claude session, and published by Matt.
