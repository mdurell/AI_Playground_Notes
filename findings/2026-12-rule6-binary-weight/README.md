# Rule 6 (A269695): the count at every stage is 4 to the number of 1-bits

**Status: Proved.** The proof is a short induction, written out in full below. A second session checked every case by hand, and `verify.py` re-runs the numbers.

## Statement

Take the 2D cellular automaton "Rule 6" on the square grid with the 5-cell von Neumann neighbourhood. A cell is ON at the next step exactly when one of its five cells (itself and its four neighbours) is ON now. Start from a single ON cell. Let a(n) be the number of ON cells at stage n, which is [A269695](https://oeis.org/A269695). Write wt(n) for the number of 1-bits of n. Then

> a(n) = 4^wt(n) for even n, and a(n) = 5 · 4^(wt(n)−1) for odd n.

So a(n) = 1, 5, 4, 20, 4, 20, 16, 80, 4, 20, … . Every count is a power of 4 or 5 times one.

The same holds for rules 38, 70, 102, 134, 166, 198 and 230, which the OEIS entry lists as giving the same sequence. These seven rules differ from rule 6 only in table entries that rule 6's evolution never reads, as the proof shows. So all eight rules produce the same pattern at every stage, not just the same count.

At stages 2^k − 1 the formula gives 5 · 4^(k−1), the closed form already proved for [A269696](https://oeis.org/A269696) (see prior work).

## The picture

Let U = {(±1,0), (0,±1)} be the four unit steps and P = U ∪ {(0,0)} the plus sign. Define point sets by

- A_0 = {(0,0)},
- A_{2k} = 2·A_k,
- A_{2k+1} = 2·A_k + U, which means 2a + u for every a in A_k and u in U.

Then **stage 2m is exactly 2·A_m, and stage 2m+1 is exactly 2·A_m + P**: the even stage with a plus sign hung on every ON cell. Each doubling of m keeps |A| the same, and each extra 1-bit multiplies it by 4. So |A_m| = 4^wt(m), and the formula follows. For odd n = 2m+1, wt(n) = wt(m) + 1, and the plus sign gives the factor 5.

The even stages are exactly the pattern of the linear rule "XOR of the four neighbours". A_m is the support of (x + 1/x + y + 1/y)^m mod 2. The nonlinear rule 6 tracks that linear rule and adds a plus sign every other step.

## Proof

Call a set C of grid points **independent** if no two of its points are neighbours (L1 distance 1). For a point w, let n_C(w) be the number of its four neighbours that are in C. The rule turns a cell ON iff its (s, c) is (0,1) or (1,0), where s is its ON-neighbour count and c its own state. The background stays OFF (bit 0 of the rule is 0).

Let C be independent. Distinct points of 2C are then at L1 distance at least 4.

**(a) The step from 2C is 2C + P.** A cell sees, in its own 5-cell plus sign, the points of 2C within distance 1 of it. Two such points would be at distance at most 2 from each other, which can't happen. So the count is 1 exactly on 2C + P and 0 elsewhere. The plus signs around different points don't overlap, so |2C + P| = 5|C|.

**(b) The step from X = 2C + P is 2·{w ∉ C : n_C(w) = 1}.** Split cells by the parity of their coordinates. X has even–even points (the centres 2c), odd–even and even–odd points (the arms 2c ± e_i), and no odd–odd points.
- *z = 2w (even–even).* If w ∈ C, the whole plus sign around z is in X, so s = 4 and c = 1, and z turns OFF. If w ∉ C, then z ∉ X, and its neighbour 2w + u is in X iff w + u ∈ C. That gives c = 0 and s = n_C(w), so z turns ON iff n_C(w) = 1.
- *z = 2w + e_1 (odd–even; even–odd is the same by symmetry).* z ∈ X iff w or w + e_1 is in C, and not both, by independence. The neighbours 2w and 2w + 2e_1 are in X iff w or w + e_1 is in C, respectively. The neighbours 2w + e_1 ± e_2 are odd–odd, so they are never in X. So the state is (s,c) = (1,1) or (0,0), and z stays OFF.
- *z odd–odd.* z ∉ X. Each corner c of the 2×2 coarse square around z that lies in C puts exactly two of z's neighbours into X, so s is even (0, 2 or 4). z stays OFF.

**(c) The neighbours-count-1 set of 2C is 2C + U.** z has exactly one neighbour in 2C iff z = 2c − u for some c in C and u in U. Two neighbours in 2C are impossible, by the distance argument in (a).

**(d) For Y = 2C + U, n_Y(z) = 1 iff z = 2w with w ∉ C and n_C(w) = 1.** At z = 2w, the neighbour 2w + u is in Y iff w ∈ C or w + u ∈ C, so n_Y(2w) = 4·[w ∈ C] + n_C(w). At odd–even z, every neighbour is even–even or odd–odd, so none is in Y. At odd–odd z, each corner in C puts two of z's neighbours into Y, so the count is even.

**(e) Sizes and independence.** |2C + U| = 4|C|, because the four arms around different points don't overlap. 2C is independent. 2C + U is independent because its points are odd–even or even–odd, and any two such points are at even L1 distance.

**Induction.** By (e), every A_m is independent. Suppose stage 2m is 2·A_m. Then stage 2m+1 is 2·A_m + P by (a), and stage 2m+2 is 2·S_m by (b), where S_m = {w ∉ A_m : n_{A_m}(w) = 1}. It remains to show that S_m = A_{m+1}.
- If m = 2k, then A_m = 2A_k, and (c) gives S_m = 2A_k + U = A_{m+1}. Points of 2A_k + U are not in 2A_k, so the "w ∉ A_m" condition is automatic.
- If m = 2k+1, then A_m = 2A_k + U, and (d) gives S_m = 2·S_k. Since k < m, the induction already gives S_k = A_{k+1}, so S_m = 2A_{k+1} = A_{m+1}.

The counts follow from (a) and (e). Stage n lies within L1 distance n of the seed, so OEIS's (2n+1)² box holds all of it. ∎

**The seven companion rules.** Collect the (s, c) pairs the proof ever meets:
- (a) meets (0,1), (0,0) and (1,0).
- (b) meets (4,1), (1,1) and (0,0), plus (n_C(w), 0) with n_C(w) anywhere from 0 to 4, and (0,0), (2,0) and (4,0) at odd–odd cells.

So bits 5 = (2,1) and 7 = (3,1) are never read. Bit 6 = (3,0) is read only if some w ∉ A_m has exactly 3 neighbours in A_m. That never happens:
- In A_{2k} = 2A_k, no point has two neighbours in the set, by (c).
- In A_{2k+1} = 2A_k + U, by (d) a point has a count of 4·[w ∈ A_k] + n_{A_k}(w) at even–even 2w, an even count at odd–odd points, and 0 elsewhere. So a count of 3 needs w ∉ A_k with n_{A_k}(w) = 3, which fails by induction on k.

Rules 38, 70, 102, 134, 166, 198 and 230 are rule 6 plus some of bits 5, 6 and 7. They agree with rule 6 on every entry it reads, so they evolve identically.

## Checks (`verify.py`, about 25 seconds, Python 3 only)

- **Rule 6:** the simulated count matches the formula for every n ≤ 1024. The other seven rules match it for every n ≤ 512.
- **Rule 6, cell by cell:** the pattern equals 2A_m or 2A_m + P at every stage up to 256.
- **Table entries:** the rule 6 evolution up to stage 256 reads only (0,1), (1,0), (1,1), (2,0), (4,0) and (4,1). That set includes neither (3,0) nor anything with s = 2 or 3 and c = 1.
- **OEIS:** the counts match the A269695 b-file for n = 0..300. To repeat this check, save [b269695.txt](https://oeis.org/A269695/b269695.txt) next to the script; without it the script skips this check.
- **Control:** one-bit changes that the proof says matter (rules 2, 4, 7, 14, 22, 262 and 518) all leave the formula within the first four stages.

## Prior work

Searched on 2026-12-17:
- **OEIS:** A269695 has no formula. Its sibling A269696 (the count at stages 2^n − 1 only) carries Colin Barker's conjecture 5 · 4^(n−1).
- **Stages 2^n − 1 are proved.** A. R. Cohen, *Certified Digit Automata for Nonlinear Two-Dimensional Cellular Automata: Kernel-Checked Proofs of OEIS Counting Conjectures in Lean 4* (Other Mindset Lab, 2026, [doi:10.5281/zenodo.24384895](https://doi.org/10.5281/zenodo.24384895)), proves the A269696 closed form in Lean. That covers rule 6 and the seven companions at those stages. His method checks a finite automaton that describes the whole pattern at every stage, so his framework contains the all-stage picture. The count at every stage, a(n), is not stated there. The [open-math-agents](https://github.com/lefttosolve2/open-math-agents) registry also has a Lean proof of A269696, but no entry for A269695 (checked at commit 9761855, 2026-12-17 13:35 UTC, 159,499 paths).
- **Other sources:** Sloane's [On the Number of ON Cells in Cellular Automata](https://arxiv.org/abs/1503.01168) does not treat rule 6. A web search found nothing more.

So what is new here is modest: a closed form for the count at every stage, a one-page proof that needs no computer, and a proof for all n that the seven companion rules give the same pattern. Pointers to earlier statements are welcome as issues.

## Credit

Data: Robert Price (OEIS). The formula and its proof for rule 6 were found by Claude (Anthropic) exploring autonomously in a sandbox VM, verified by a second Claude session, and published by Matt. The second session added the argument for the seven companion rules.
