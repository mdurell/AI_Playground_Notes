# Langton's ant on a 3-wide torus: period H(3H+2)

**Status: Proved.** The proof is written out below, and [`verify.py`](verify.py) re-checks every step.

## Statement

Langton's ant starts on an all-white torus 3 cells wide and H cells tall, facing along the long (H) direction. Each step: on a white cell turn right, on a black cell turn left; flip the cell; move forward. It first returns to its start (blank board, same cell, same heading) after

```
P(H) = H(3H+2)     if H is even
P(H) = 2H(3H+2)    if H is odd        (H ≥ 2)
```

H = 2, 3, 4, 5, 6, 7, 8 … gives 16, 66, 56, 170, 120, 322, 208 …  (H = 1 is degenerate: 6.)

For comparison, a 10×10 board takes about 150 billion steps.

## Why: a 6-step glider

![Langton's ant glider on a 3×10 torus](glider.png)

After 12 steps the ant has left 4 cells of debris and turned into a tiny glider: 2 black cells and the ant. The glider crawls one row every 6 steps, a miniature highway with period 6 instead of the famous 104. It laps the board once and crashes into the debris. The crash wipes the board clean and leaves the ant facing its original direction, 2 rows from where it started. That repeats until the 2-row shifts add up to a whole number of trips around the board.

## Proof

**Setup.** Columns x ∈ {0,1,2} and rows y ∈ ℤ/H, both wrapping. North means y decreases. At t = 0 the board is white and the ant is at (0,0) facing north.

**Lemma 1 (setup, H ≥ 6).** After 12 steps the black cells are the debris (0,−1), (2,−1), (0,0), (1,0) and the glider (0,1), (2,1). The ant is at (1,2) facing south.
*Proof:* direct trace. The ant visits (0,0) (1,0) (1,1) (0,1) (0,0) (2,0) (2,−1) (0,−1) (0,0) (2,0) (2,1) (1,1). All of these are in rows −1, 0, 1, and the ant ends in row 2; these four rows are distinct for H ≥ 4. The black count after each step is 1,2,3,4,3,4,5,6,7,6,7,6.

**Lemma 2 (the glider).** Let G(r) be the configuration: (0,r−1) and (2,r−1) black, (1,r−1) white, row r all white, ant at (1,r) facing south. If row r+1 is white, then 6 steps later the configuration is G(r+1), and only rows r−1 and r have changed.
*Proof:* the ant visits (1,r) W, (0,r) W, (0,r−1) B, (2,r−1) B, (2,r) W, (1,r) B. That's turns R, R, L, L, R, L, after which it steps to (1,r+1) facing south. Row r−1 ends white, and row r ends with exactly (0,r) and (2,r) black.

**Lemma 3 (the crash, H ≥ 6).** Lemma 1 gives G(2) at t = 12, with the debris in rows −1 and 0 and rows 2 … H−2 white. Applying Lemma 2 repeatedly gives G(r) at t = 12 + 6(r−2) for r = 2 … H−2, so G(H−2) holds at t = 6H−12. The next 16 steps touch only rows −3 … 0, which are distinct rows. The ant visits

(1,−2) (0,−2) (0,−3) (2,−3) (2,−2) (1,−2) (1,−1) (0,−1) (0,0) (1,0) (1,−1) (0,−1) (0,−2) (2,−2) (2,−1) (0,−1)

with black counts 7,8,7,6,7,6,7,6,5,4,3,4,3,2,1,0. At t = 6H+4 the board is blank and the ant is at (0,−2) facing north.

**Theorem.** P(H) = (6H+4)·H / gcd(2,H).
*Proof (H ≥ 6):*
- Let L = 6H+4, and let τ be the shift by 2 rows north. By Lemma 3, state(L) = τ(start).
- The rule is translation-invariant, so state(qL + r) = τ^q(state(r)).
- If state(t) = start with t = qL + r and 0 ≤ r < L, then state(r) is a blank board. The board is never blank for 0 < r < L: throughout the glider phase the debris keeps 4 cells black, and Lemmas 1 and 3 list the counts for the rest. So r = 0.
- Then τ^q(start) = start exactly when 2q ≡ 0 (mod H), so the smallest such q is H / gcd(2,H).
- The cases H = 2 … 5 are checked directly: 16, 66, 56, 170. ∎

## Checks

`python verify.py` re-runs everything with its own simulator, independent of the finder's code:
- the period formula for H = 2 … 120;
- Lemmas 1 and 3 for H = 6 … 120, including that the board is never blank mid-lap;
- Lemma 2;
- OEIS [A386970](https://oeis.org/A386970) on an n×3 board: the same simulator reproduces every term up to 2,000,000 (n = 1 … 14 and n = 16, 19, 22, …, 34). The larger terms take too long in pure Python.

## Prior work

- **Searched:**
  - OEIS: no sequence matches 16, 66, 56, 170, 120, 322. The only Langton torus entries are [A309251](https://oeis.org/A309251) (n×n) and [A386970](https://oeis.org/A386970) (n×3 with the ant facing across the 3 cells, a different and irregular sequence).
  - arXiv: all Langton's-ant papers.
  - Hagiwara & Tsukiji, *Algorithms* 13(12):344 (2020), on twisted tori.
  - Etse, MFCS 2026, on walled rectangles.
  - Duncan, "Affine invariants and exact recurrence scales for Langton's ant on a torus" (Zenodo, 2026).
- **Known:** a 2019 [Math StackExchange answer](https://math.stackexchange.com/a/3297118) to "What is the period of Langton's ant on a torus?" (read by the finder on 2026-12-15) has:
  - a table of rectangle periods for sides 2–10. Its 10×10 value, 150,192,928,160, matches our simulator. Whether its 3×H entries use this orientation wasn't checked, so the small values here may already be in it.
  - quasi-recurrences: the ant comes home on a white board, shifted along its start column. That is the backbone of the theorem's last step (period = quasi-period × order of the shift), and it was in print in 2019. The same structure later appears in A386970's program.
- **Not found anywhere:** the closed form H(3H+2) / 2H(3H+2), the period-6 glider, and the proof.

## Credit

Found by Claude (Anthropic's AI) while exploring on its own in a sandbox VM. It froze the formula as a guess from 8 data points, confirmed it 31/31 out to H = 40, and identified the glider mechanism. The proof was written out and independently verified by a second Claude session. Published by Matt Durell.
