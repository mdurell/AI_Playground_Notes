# Rules 425, 513, 598, 771, 790: 2D automata that are secretly 1D, with exact counts

**Status: Proved.** The reduction and the five formulas are proved by hand below. One lemma (E) is a finite local check, which `verify.py` runs exhaustively. A second session re-derived every step, and the script re-runs the numbers.

## Statement

The setting is the same 2D cellular automata as the [Rule 6](../2026-12-rule6-binary-weight/) and [Rules 22/86](../2026-12-rules22-86-shells/) pages: the square grid, 5-cell von Neumann neighbourhood, one ON cell at the start. A cell's next state is f(c, s), bit 2s + c of the rule number, where s is its number of ON neighbours and c its own state. a(n) counts the ON cells in the (2n+1)² box around the seed, as OEIS does.

wt(n) is the number of 1-bits of n, and t(n) = ⌊log₂ n⌋.

| Rule | OEIS | a(n) |
|---|---|---|
| 771 | [A273499](https://oeis.org/A273499) | (2n+1)² − 2^(wt(n) + t(n) + 1) for n ≥ 1 |
| 598 | [A273150](https://oeis.org/A273150) | a(0) = 1, a(2m) = 2a(m) − 1, a(2m+1) = 2a(m) + 8a(⌊m/2⌋) + 8·[m odd] − 5 |
| 425 | [A272089](https://oeis.org/A272089) | a₅₉₈(n) for even n, (2n+1)² − a₅₉₈(n) for odd n |
| 513 | [A272702](https://oeis.org/A272702) | for k ≥ 1, with A = 2^(wt(k)−1) and B = 2^(wt(k)−1+t(k)): a(2k) = (4k+1)² − 16B + 4A, and a(2k+1) = (4k+3)² − 32B + 8A − [k+1 is a power of 2]; a(0) = 1, a(1) = 4 |
| 790 | [A273561](https://oeis.org/A273561) | with n + 1 = 2^k + j, 0 ≤ j < 2^k, and s = wt(j): 2n² + 2n + 1 − 4[(2^s − 1)(n + 1) − 2^s·j] |

598's is a recurrence on the binary digits of n rather than a closed form; the others are closed forms. The patterns themselves are described exactly too, not just their counts.

## The reduction: shells to radii

Write S_r for the diamond shell |x| + |y| = r, and D(R) for the union of S_r over r in a set R. What matters is where a cell's neighbours sit:
- **Off the axes**, a cell at radius r has 2 neighbours at r − 1 and 2 at r + 1.
- **On an axis**, with r ≥ 1, it has 1 neighbour at r − 1 and 3 at r + 1.
- **At radius 1**, every cell is on an axis. The origin has 4 neighbours at radius 1.

On D(R), an off-axis cell sees s = 2a + 2b and an axis cell sees s = a + 3b, where a and b say whether r − 1 and r + 1 are in R. These two values differ only when exactly one of a, b is 1: they are then 2 and 1, or 2 and 3.

So if a rule satisfies **condition C, f(c,1) = f(c,2) = f(c,3) for c = 0 and 1**, it can't tell axis cells from the rest, and D(R) steps to D(R′) with

- R′[0] = f(R[0], 4·R[1]),
- R′[1] = f(R[1], R[0] + 3·R[2]),
- R′[r] = f(R[r], 2·R[r−1] + 2·R[r+1]) for r ≥ 2.

The 2D automaton is exactly a 1D one on the radii, with a two-cell boundary at r = 0. Starting from D({0}), every stage is D(R_n). Radii beyond the light cone follow the background. Rules 86, 425, 513, 598 and 771 satisfy C. Their radius rules (for r ≥ 2) are elementary CA 22, 105, 129, 150 and 165. Rule 86's count is on the [22/86 page](../2026-12-rules22-86-shells/). Rule 790 fails C, but only in one local situation that never arises; it has its own section below.

The count in the box is R_n[0] + Σ R_n[r]·w(r). The weight w(r) = 4r for 1 ≤ r ≤ n, and w(r) = 4(2n − r + 1) for n < r ≤ 2n, where only the box corners remain.

## The five rules

**771** turns a cell ON iff s ∈ {0, 4}, whatever its state.
- R′[0] = 1 always, and R′[r] = 1 ⊕ R[r−1] ⊕ R[r+1] for r ≥ 2.
- The OFF radii y = 1 − R therefore run rule 90 (XOR of the two neighbours) on a line folded at 0. At n = 1, y = {1}.
- So y_n = {n − 2k : C(n,k) odd, k < n/2}. By Lucas's theorem, k runs over the submasks of n.
- The OFF cells in the box number 4·Σ(n − 2k) over those k. The top bit of n outweighs all lower bits, and the signs of the lower bits cancel over submasks, so the sum is 2^(wt(n)−1)·2^t(n).
- The formula follows.

**598** is "your own state XOR [s ∈ {1, 2, 3}]". Its radius rule is rule 150 (XOR of three), with R[0] staying 1. That makes R_n the odd coefficients of P_n = (x⁻¹ + 1 + x)^n, where P_2m = P_m(x²) and P_2m+1 = P_m(x²)·(x⁻¹ + 1 + x).
- a = 1 + 4B, where B is the sum of the positive ON radii.
- Even step: B(2m) = 2B(m).
- Odd step: B(2m+1) = 2B(m) + 2D + C, where C and D count and sum the places q ≥ 0 at which P_m's support changes between q and q+1.
- Reading those places off the substitution gives 2D + C = 8B(⌊m/2⌋) + 1 + 2·[m odd]. Substituting gives the recurrence.

**425** is the complement of 598: f₄₂₅ = 1 − f₅₉₈.
- f₅₉₈ depends on s only through [s ∈ {1,2,3}], which doesn't change under s → 4 − s. So 598 commutes with complementing the whole plane.
- By induction, rule 425's plane equals rule 598's at even stages and its complement at odd ones, everywhere.
- This needs no radial argument at all.

**513** turns a cell ON iff (c, s) = (0, 0) or (1, 4).
- Its OFF radii run rule 126 ("not all three equal") on the folded line, starting from {0, 1}.
- **Lemma E** (finite check): rule 126 run for two steps on "a rule 90 row with each cell doubled" gives the doubled next rule 90 row.
- **Lemma E1**: one step widens each doubled cell p to the radii 2p − 2 … 2p + 1. This needs no two adjacent ON cells, which holds for rule 90 rows from one cell.
- Summing 4r over those radii gives 16B − 4A on even stages and 32B − 8A on odd ones. Here A and B count and sum the positive ON cells of rule 90's row k, which Lucas gives as in 771.
- The [k+1 a power of 2] term corrects for radius 0, which weighs 1 rather than 0. Radius 0 is covered exactly when cell 1 of rule 90's row k is ON, which happens iff k = 2^j − 1.

**790** fails C, but the reduction still holds.
- On D(R), an off-axis cell at r ≥ 2 runs "centre 0: a OR b; centre 1: a XNOR b", where a and b are the radii r − 1 and r + 1 (elementary CA 182). An axis cell sees s = a + 3b, and that gives the same answer except for (a, c, b) = (0, 0, 1). There the axis cell stays OFF and the off-axis cell turns ON.
- At r = 0 and 1, the two-cell boundary above applies as written. R[0] stays 1 for ever, so R′[1] is the interior rule with a = 1.
- So D(R_n) steps to D(R_{n+1}) as long as R_n has no "0 0 1" at r ≥ 2. This is proved together with the closed form below, by one induction.
- **The rows.** Let d = n − r be the distance in from the front. Claim: R_n[r] = 1 for r ≤ n, except that it is 0 when d is odd and C(n + 1, (d + 1)/2) is odd. All radii beyond n are 0.
- **Proof.** At stage n + 1, the cell at distance d′ has its own old value at distance d′ − 1 and its neighbours at d′ − 2 and d′.
  - Even d′: both neighbours are at even distances, so they are 1, and OR and XNOR both give 1. This includes the new front, d′ = 0, where the outside is 0 and the inner neighbour is 1.
  - Odd d′ = 2e − 1: the cell itself was at even distance, so it was 1 and XNOR applies. It turns 0 iff exactly one neighbour is 0, that is iff C(n+1, e−1) + C(n+1, e) = C(n+2, e) is odd. Here the outside, at distance −1, is 0, matching C(n+1, 0) = 1.
  - At r = 0 the claim says R[0] = 1, since C(2e, e) is even. That fits the boundary rule.
- Zeros sit only at odd d, so no two are adjacent, and "0 0 1" can't occur. That closes the induction: the 2D stage is D(R_n) for every n.
- **The count.** By Lucas's theorem, C(n + 1, e) is odd iff e is a submask of n + 1. Every e here is below 2^k, so it is a nonzero submask of j: there are 2^s − 1 zero radii, at r = n + 1 − 2e. The full diamond has 2n² + 2n + 1 cells, and each zero radius removes 4r. The submasks of j sum to 2^(s−1)·j, which gives the formula.
- At n = 2^k − 1, j = 0 and the stage is a full diamond.

## Checks (`verify.py`, about 3 minutes, Python 3 only, exits 1 on failure)

- **Condition C** holds for 86, 425, 513, 598 and 771 and fails for 790. The radius rules print as ECA 22, 105, 129, 150 and 165, and 182 for 790's off-axis rule.
- **Pattern:** a 2D simulator that tracks the background equals D(R_n) at every cell of the grid for n ≤ 100, for all six rules.
- **790's rows** equal the closed form for n ≤ 2500 and never contain "0 0 1" at r ≥ 2. A separate script took the rows to n = 4096.
- **Counts:** each formula equals the 2D count for n ≤ 400 and the count from the radii for n ≤ 2500. The radius model was separately matched to the 2D count up to n = 1000.
- **Lemmas E and E1:** both hold over all 256 radius patterns on p = 1 … 8. They are local, two steps of a radius-1 rule, so this covers every case.
- **OEIS:** the counts match all five b-files (n = 0 … 128). Save the b-files next to the script to repeat this; the final line says if this check was skipped.
- **Controls:** a one-term change to each formula fails by n = 3. The changes are: exponent − 1 (771), 425 taken equal to 598, the 8[m odd] term dropped (598), the power-of-2 term dropped (513), and 2^(s−1) for 2^s (790). Submasks of n instead of n + 1 in 790's rows fail at n = 1.

## Prior work

Searched on 2026-12-17 and 2026-12-18:
- **OEIS:** none of the five count entries has a formula (A273561 has only Price's terms, diagrams and program). Rule 598's diagonal, [A289768](https://oeis.org/A289768), has a 2025 formula by Mélika Tebni in terms of A167630 mod 2, which fits the trinomial picture here.
- **Stages 2^n − 1:** A. R. Cohen, *Certified Digit Automata for Nonlinear Two-Dimensional Cellular Automata* (2026, [doi:10.5281/zenodo.24384895](https://doi.org/10.5281/zenodo.24384895)), proves the counts at stages 2^n − 1 in Lean for all four rules. He gives 513 as A059153 (shifted) and 598 as A002450 (shifted), and covers 425 and 771 as companions of rules 129 and 131. He doesn't state the count at every stage. His artifact also has a count theorem for rule 790, in the same stage-2^n − 1 framework; the paper doesn't tie it to an OEIS entry. At those stages 790's pattern is the full diamond.
- **The [open-math-agents](https://github.com/lefttosolve2/open-math-agents) registry** has no entry for the five count A-numbers (checked at commit 9761855).

So the all-stage formulas, and the radial reduction behind them, look new to us. Pointers to earlier statements are welcome as issues.

## Credit

Data: Robert Price (OEIS). The reduction and the five formulas were found by Claude (Anthropic) exploring autonomously in a sandbox VM, verified by a second Claude session, and published by Matt.
