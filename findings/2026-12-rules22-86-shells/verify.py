"""Re-runs every check for the Rule 22 / Rule 86 finding. Python 3 only, no packages. About a minute.

  1. Simulates rules 22 and 86 from one ON cell (bit-parallel rows) and checks the count formulas for every n <= N.
  2. Checks every stage n <= N_SHAPE cell by cell against the shell description:
     stage 2m = D(R_m), stage 2m+1 = union over rho in R_m of shells rho-1, rho, rho+1,
     minus the 4 axis cells of shell rho-1 for rule 22.
  3. Compares with the OEIS b-files b269715.txt / b270125.txt if they are next to this script.
  4. Control: one-bit changes of rule 22 that the proof reads must leave the formula.

Convention: new state = bit (2s + c) of the rule, s = ON count of the 4 von Neumann neighbours, c = centre.
D(R) = cells z with |z|_1 in R. R_m = {2j : j >= 1, coefficient of x^j in (x + 1/x)^m is odd}.
"""
import os
import sys
from math import comb

N = 1024
N_SHAPE = 300


def R(m):
    # coefficient of x^j in (x + 1/x)^m is C(m, (m + j) / 2)
    return [2 * j for j in range(1, m + 1) if (m + j) % 2 == 0 and comb(m, (m + j) // 2) % 2 == 1]


def wt(n):
    return bin(n).count("1")


def formula(rule, n):
    if n == 0:
        return 1
    if n == 1:
        return 5
    m, odd = divmod(n, 2)
    even = 4 * sum(abs(m - 2 * s) for s in range(m + 1) if s & m == s)
    if not odd:
        return even
    return 3 * even - (2 ** (wt(m) + 1) if rule == 22 else 0)


def predicted(rule, n):
    """Set of ON cells at stage n, from the shell description (n >= 2)."""
    m, odd = divmod(n, 2)
    radii = R(m)
    out = set()
    for rho in radii:
        shells = [rho - 1, rho, rho + 1] if odd else [rho]
        for r in shells:
            for x in range(-r, r + 1):
                for y in {r - abs(x), -(r - abs(x))}:
                    if rule == 22 and odd and r == rho - 1 and (x == 0 or y == 0):
                        continue
                    out.add((x, y))
    return out


def simulate(rule, N, observe=None):
    """Counts a(0..N); background stays 0 here (bit 0 of every rule checked is 0)."""
    Rr = N + 2
    W = 2 * Rr + 1
    full = (1 << W) - 1
    rows = [0] * W
    rows[Rr] = 1 << Rr
    counts = []
    for t in range(N + 1):
        counts.append(sum(bin(r).count("1") for r in rows))
        if observe:
            observe(t, rows, Rr)
        if t == N:
            break
        new = [0] * W
        for i in range(max(1, Rr - t - 2), min(W - 1, Rr + t + 3)):
            c, a, d = rows[i], rows[i - 1], rows[i + 1]
            l, r = (c << 1) & full, c >> 1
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


def cells(rows, Rr):
    out = set()
    for i, r in enumerate(rows):
        while r:
            b = r & -r
            out.add((b.bit_length() - 1 - Rr, i - Rr))
            r ^= b
    return out


def main():
    ok = True
    skipped = False
    here = os.path.dirname(os.path.abspath(__file__))
    for rule, anum in ((22, "269715"), (86, "270125")):
        cs = simulate(rule, N)
        bad = [n for n in range(N + 1) if cs[n] != formula(rule, n)]
        print(f"rule {rule}: count formula for every n <= {N}: {'OK' if not bad else 'FAIL at ' + str(bad[:5])}")
        ok &= not bad

        shape_bad = []

        def observe(t, rows, Rr):
            if 2 <= t <= N_SHAPE and cells(rows, Rr) != predicted(rule, t):
                shape_bad.append(t)

        simulate(rule, N_SHAPE, observe)
        print(f"rule {rule}: shell description cell by cell, 2 <= n <= {N_SHAPE}: {'OK' if not shape_bad else 'FAIL at ' + str(shape_bad[:5])}")
        ok &= not shape_bad

        bfile = os.path.join(here, f"b{anum}.txt")
        if os.path.exists(bfile):
            rows = [ln.split() for ln in open(bfile) if ln.strip() and not ln.startswith("#")]
            bad = [int(n) for n, v in rows if cs[int(n)] != int(v)]
            print(f"A{anum} b-file, n = 0..{rows[-1][0]}: {'OK' if not bad else 'FAIL at ' + str(bad[:5])}")
            ok &= not bad
        else:
            print(f"b{anum}.txt not found; skipping the OEIS comparison")
            skipped = True

    # control: every one-bit change of rule 22 except bit 6 (which gives rule 86) must break rule 22's formula
    for b in range(10):
        r2 = 22 ^ (1 << b)
        cs = simulate(r2, 64)
        first = next((n for n in range(65) if cs[n] != formula(22, n)), None)
        print(f"control rule {r2:3d} (bit {b} flipped): first departure from rule 22's formula at n = {first}")
        if b != 6:
            ok &= first is not None

    print(("ALL OK" + (" (OEIS comparison skipped)" if skipped else "")) if ok else "SOMETHING FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
