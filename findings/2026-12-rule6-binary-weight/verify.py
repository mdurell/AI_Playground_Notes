"""Re-runs every check for the Rule 6 finding. Python 3 only, no packages. About a minute.

  1. Simulates rules 6, 38, 70, 102, 134, 166, 198, 230 from one ON cell (bit-parallel rows) and checks
     a(n) = 4^wt(n) (n even), 5 * 4^(wt(n)-1) (n odd) for every n <= N.
  2. For rule 6, checks the whole pattern, cell by cell, against the explicit description
     stage 2m = 2A_m, stage 2m+1 = 2A_m + P (A_0 = {0}, A_2k = 2A_k, A_2k+1 = 2A_k + U) for n <= N_SHAPE.
  3. Records which table entries (s, c) the rule-6 evolution ever reads; the proof says only
     (s,c) in {(0,0),(0,1),(1,0),(1,1),(2,0),(4,0),(4,1)} occur, never (2,1), (3,0) or (3,1).
  4. Compares with the OEIS b-file of A269695 (n = 0..300) if b269695.txt is next to this script.
  5. Control: one-bit changes of rule 6 at table entries the proof reads (rules 2, 4, 7, 14, 22, 262, 518)
     must leave the formula within the first four stages.

Convention: new state = bit (2s + c) of the rule, s = ON count of the 4 von Neumann neighbours, c = centre.
"""
import os
import sys

N = 1024
N_SHAPE = 256
U = [(1, 0), (-1, 0), (0, 1), (0, -1)]
P = U + [(0, 0)]


def formula(n):
    w = bin(n).count("1")
    return 4 ** w if n % 2 == 0 else 5 * 4 ** (w - 1)


def simulate(rule, N, observe=None):
    """Counts a(0..N). Background stays 0 for every rule checked here (bit 0 is 0), so the box count is the total.
    observe(t, rows, R) is called on each stage."""
    R = N + 2
    W = 2 * R + 1
    full = (1 << W) - 1
    rows = [0] * W
    rows[R] = 1 << R
    counts = []
    for t in range(N + 1):
        counts.append(sum(bin(r).count("1") for r in rows))
        if observe:
            observe(t, rows, R)
        if t == N:
            break
        new = [0] * W
        for i in range(max(1, R - t - 2), min(W - 1, R + t + 3)):
            c, a, d = rows[i], rows[i - 1], rows[i + 1]
            l, r = (c << 1) & full, c >> 1
            # s = a + d + l + r as bits s2 s1 s0
            x0, k1 = a ^ d, a & d
            x1, k2 = x0 ^ l, x0 & l
            s0, k3 = x1 ^ r, x1 & r
            y0, j1 = k1 ^ k2, k1 & k2
            s1, j2 = y0 ^ k3, y0 & k3
            s2 = j1 | j2
            out = 0
            for idx in range(10):
                if not (rule >> idx) & 1:
                    continue
                s, cc = divmod(idx, 2)
                m = full
                m &= s0 if s & 1 else ~s0
                m &= s1 if s & 2 else ~s1
                m &= s2 if s & 4 else ~s2
                m &= c if cc else ~c
                out |= m
            new[i] = out & full
        rows = new
    return counts


def A(m, memo={0: frozenset([(0, 0)])}):
    if m not in memo:
        k, odd = divmod(m, 2)
        base = [(2 * x, 2 * y) for x, y in A(k)]
        memo[m] = frozenset((x + dx, y + dy) for x, y in base for dx, dy in (U if odd else [(0, 0)]))
    return memo[m]


def shape(n):
    m, odd = divmod(n, 2)
    return {(2 * x + dx, 2 * y + dy) for x, y in A(m) for dx, dy in (P if odd else [(0, 0)])}


def cells(rows, R):
    out = set()
    for i, r in enumerate(rows):
        while r:
            b = r & -r
            out.add((b.bit_length() - 1 - R, i - R))
            r ^= b
    return out


def main():
    ok = True
    skipped = False

    # 1. counts, all eight rules
    for rule in (6, 38, 70, 102, 134, 166, 198, 230):
        n_max = N if rule == 6 else 512
        cs = simulate(rule, n_max)
        bad = [n for n in range(n_max + 1) if cs[n] != formula(n)]
        print(f"rule {rule:3d}: a(n) = formula for n <= {n_max}: {'OK' if not bad else 'FAIL at ' + str(bad[:5])}")
        ok &= not bad
        if rule == 6:
            counts6 = cs

    # 2. exact pattern, 3. table entries used (rule 6)
    used = set()
    shape_bad = []

    def observe(t, rows, R):
        on = cells(rows, R)
        if t <= N_SHAPE and on != shape(t):
            shape_bad.append(t)
        cand = {(x + dx, y + dy) for x, y in on for dx, dy in P}
        for x, y in cand:
            s = sum((x + dx, y + dy) in on for dx, dy in U)
            used.add((s, int((x, y) in on)))

    simulate(6, N_SHAPE, observe)
    print(f"rule 6: pattern = 2A_m / 2A_m + P for every n <= {N_SHAPE}: {'OK' if not shape_bad else 'FAIL at ' + str(shape_bad[:5])}")
    ok &= not shape_bad
    allowed = {(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (4, 0), (4, 1)}
    print(f"rule 6: (s,c) entries read up to n = {N_SHAPE}: {sorted(used)}; within the allowed set: {'OK' if used <= allowed else 'FAIL'}")
    ok &= used <= allowed

    # 4. OEIS b-file
    here = os.path.dirname(os.path.abspath(__file__))
    bfile = os.path.join(here, "b269695.txt")
    if os.path.exists(bfile):
        rows = [ln.split() for ln in open(bfile) if ln.strip() and not ln.startswith("#")]
        bad = [int(n) for n, v in rows if counts6[int(n)] != int(v)]
        print(f"A269695 b-file, n = 0..{rows[-1][0]}: {'OK' if not bad else 'FAIL at ' + str(bad[:5])}")
        ok &= not bad
    else:
        print("b269695.txt not found; skipping the OEIS comparison")
        skipped = True

    # 5. control
    for r2 in (2, 4, 7, 14, 22, 262, 518):
        cs = simulate(r2, 8)
        first = next((n for n in range(9) if cs[n] != formula(n)), None)
        print(f"control rule {r2:3d} (bit {(r2 ^ 6).bit_length() - 1} differs from rule 6): first departure at n = {first}")
        ok &= first is not None and first <= 4

    print(("ALL OK" + (" (OEIS comparison skipped)" if skipped else "")) if ok else "SOMETHING FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
