"""Re-runs every check for this finding that needs no solver. Python 3 only, no packages.

For each rule it
  1. simulates the CA from a single ON cell (bit-parallel rows, one int per row) and compares the
     first 30 terms with the OEIS b-file,
  2. learns the table F(clipped forms, residues) on stages T0..LEARN and checks it has no conflicts
     (the z3 half, prove_step.py, then shows the table is right for every stage >= T0),
  3. computes the arrangement bound S0 and period Q (count argument, see README),
  4. checks the stated formula and generating function against the simulation up to S0 + 3Q and beyond.

Usage: python verify.py            (all four rules, a few minutes)
"""
import itertools
from fractions import Fraction as Fr
from math import lcm, floor

T0 = 40


# ---------------------------------------------------------------- simulator
def bit(rule, i):
    return (rule >> i) & 1


def background(rule, n):
    b = [0]
    for _ in range(n):
        b.append(bit(rule, 9 * b[-1]))  # all 4 neighbours and centre equal b: index 2*4b + b
    return b


def simulate(rule, N, keep=None):
    """Counts a(0..N) of ON cells in the (2n+1)^2 box; optionally the octant 0<=y<=x, x+y<=t for t in keep.
    Convention: new state = bit (2s + c) of the rule, s = sum of the 4 von Neumann neighbours, c = centre."""
    R = N + 2
    W = 2 * R + 1
    full = (1 << W) - 1
    bg = background(rule, N + 1)
    rows = [0] * W
    rows[R] = 1 << R
    want = [i for i in range(10) if bit(rule, i)]
    counts, frames = [], {}
    for t in range(N + 1):
        box = ((1 << (2 * t + 1)) - 1) << (R - t)
        counts.append(sum(bin(rows[i] & box).count("1") for i in range(R - t, R + t + 1)))
        if keep and t in keep:
            frames[t] = {(x, y): (rows[R + y] >> (R + x)) & 1
                         for x in range(t + 1) for y in range(min(x, t - x) + 1)}
        if t == N:
            break
        padbit = bg[t]
        new = [full if bg[t + 1] else 0] * W
        lo, hi = max(1, R - t - 3), min(W - 1, R + t + 4)
        for i in range(lo, hi):
            c = rows[i]
            a = rows[i - 1]
            d = rows[i + 1]
            l = ((c << 1) & full) | padbit
            r = (c >> 1) | (padbit << (W - 1))
            # bit-sliced sum s = a + d + l + r as bits (s2 s1 s0)
            x0 = a ^ d; k1 = a & d
            x1 = x0 ^ l; k2 = x0 & l
            s0 = x1 ^ r; k3 = x1 & r
            y0 = k1 ^ k2; j1 = k1 & k2
            s1 = y0 ^ k3; j2 = y0 & k3
            s2 = j1 | j2
            out = 0
            for idx in want:
                s, cc = divmod(idx, 2)
                m = full
                m &= s0 if s & 1 else ~s0
                m &= s1 if s & 2 else ~s1
                m &= s2 if s & 4 else ~s2
                m &= c if cc else ~c
                out |= m
            new[i] = out & full
        rows = new
    return counts, frames


# ---------------------------------------------------------------- table learning
FORMSETS = {
    # (n, u, v) coefficients; u = max(|x|,|y|), v = min(|x|,|y|)
    "eight": [(1, -1, 0), (0, 1, -1), (0, 0, 1), (1, -1, -1), (1, -2, 0), (1, 0, -2), (1, -1, -2), (1, -2, -1)],
    "three": [(0, 0, 1), (1, -1, -1), (1, -1, -4)],
    "four": [(0, 0, 1), (0, 1, -1), (1, -1, -1), (1, -1, -4)],
    "lattice": [(0, 1, -1), (0, 0, 1), (1, -1, -1)],
}


def learn(frames, forms, p, K):
    F, conflicts, last_new = {}, 0, None
    for t in sorted(frames):
        before = len(F)
        for (x, y), s in frames[t].items():
            k = tuple(max(-K, min(K, a * t + b * x + c * y)) for a, b, c in forms) + (t % p, x % p, y % p)
            if F.setdefault(k, s) != s:
                conflicts += 1
        if len(F) > before:
            last_new = t
    return F, conflicts, last_new


# ---------------------------------------------------------------- count bound
def arrangement(forms, p, K):
    lines = {(b, c, k, a) for a, b, c in forms for k in range(-K, K + 1)}  # b u + c v = k - a n
    for a, b, c in [(0, 0, 1), (0, 1, -1), (1, -1, 0), (1, -1, -1)]:   # domain sides and light cone
        lines.add((b, c, 0, a))
    lines = sorted(lines)
    events = []
    for L1, L2 in itertools.combinations(lines, 2):  # parallel lines coinciding
        a1, b1, c1, d1 = L1; a2, b2, c2, d2 = L2
        if a1 * b2 - a2 * b1 == 0:
            k = Fr(a2, a1) if a1 else Fr(b2, b1)
            al = -d2 + k * d1; be = c2 - k * c1
            if al:
                events.append(-be / al)
    for rows in itertools.combinations(lines, 3):    # three lines through one point
        def det(col):
            (a1, b1, x1), (a2, b2, x2), (a3, b3, x3) = [(r[0], r[1], col(r)) for r in rows]
            return a1 * (b2 * x3 - b3 * x2) - b1 * (a2 * x3 - a3 * x2) + x1 * (a2 * b3 - a3 * b2)
        al = det(lambda r: -r[3])
        if al:
            events.append(Fr(-det(lambda r: r[2]), al))
    dens = 1
    for L1, L2 in itertools.combinations(lines, 2):  # vertex velocities
        a1, b1, c1, d1 = L1; a2, b2, c2, d2 = L2
        dt = a1 * b2 - a2 * b1
        if dt:
            dens = lcm(dens, Fr(-d1 * b2 + d2 * b1, dt).denominator, Fr(-a1 * d2 + a2 * d1, dt).denominator)
    M = p if p % 2 == 0 else 2 * p
    return len(lines), max(events), lcm(M, p * dens)


# ---------------------------------------------------------------- formulas
def pmul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def series(num, den, N):
    assert den[0] == 1
    out = []
    for n in range(N + 1):
        v = num[n] if n < len(num) else 0
        v -= sum(den[k] * out[n - k] for k in range(1, min(n, len(den) - 1) + 1))
        out.append(v)
    return out


def prod(fs):
    out = [1]
    for f in fs:
        out = pmul(out, f)
    return out


# Rule 161 (A270450). G.f. N(x)/D(x), coefficients low -> high.
N161 = {29: 8, 25: -8, 22: 8, 21: -4, 20: 8, 19: -12, 18: 4, 17: -4, 16: 1, 15: 48, 14: -19, 13: 64, 12: -1,
        11: 96, 10: -1, 9: 92, 8: 44, 7: 68, 6: 31, 5: 56, 4: 27, 3: 24, 2: 9, 1: 4, 0: 1}
NUM161 = [N161.get(i, 0) for i in range(30)]
# D = (1-x)^3 (1+x)^3 (1+x^2)^2 (1-x+x^2-x^3+x^4) (1+x+x^2+x^3+x^4)
DEN161 = prod([[1, -1]] * 3 + [[1, 1]] * 3 + [[1, 0, 1]] * 2 + [[1, -1, 1, -1, 1], [1, 1, 1, 1, 1]])
# n = r + 20m (n >= 12): a(n) = A_r m^2 + B_r m + C_r, A_r = 280 (r even) or 1080 (r odd); (B_r, C_r) below
BC161 = {0: (112, 21), 2: (48, 17), 4: (224, 37), 6: (160, 49), 8: (336, 101), 10: (272, 89), 12: (448, 181),
         14: (384, 137), 16: (560, 293), 18: (496, 233), 1: (80, 0), 3: (336, 28), 5: (512, 64), 7: (768, 124),
         9: (944, 216), 11: (1200, 316), 13: (1376, 456), 15: (1632, 604), 17: (1808, 760), 19: (2064, 980)}


def qp161(n):
    m, r = divmod(n, 20)
    b, c = BC161[r]
    return (280 if r % 2 == 0 else 1080) * m * m + b * m + c


def gf_from(numd, sign, factors):
    """sign * N(x) / prod(factors), factors written low -> high as printed; normalised so den[0] = 1."""
    num = [sign * numd.get(i, 0) for i in range(max(numd) + 1)]
    den = prod(factors)
    if den[0] == -1:
        num = [-c for c in num]; den = [-c for c in den]
    assert den[0] == 1
    return num, den


XM1, XP1 = [-1, 1], [1, 1]  # (x - 1), (x + 1)
# Rule 491 (A272539): N / ((x-1)^3 (x+1)^3 (x^2+1)^2 (x^4-x^3+x^2-x+1)(x^4+x^3+x^2+x+1))
N491 = {43: 16, 42: -8, 41: 12, 40: -28, 39: -12, 37: -16, 36: 48, 35: -16, 34: 16, 33: 4, 32: -20, 31: 12, 30: 16,
        29: -8, 28: 8, 27: 8, 26: -40, 25: 20, 24: -16, 23: -12, 22: 16, 21: -12, 20: 4, 19: 17, 18: -8, 17: 8, 16: 7,
        15: -42, 14: -9, 13: -84, 12: -3, 11: -127, 10: -31, 9: -93, 8: -56, 7: -100, 6: -51, 5: -66, 4: -39, 3: -32,
        2: -13, 1: -5, 0: -1}
GF491 = gf_from(N491, 1, [XM1] * 3 + [XP1] * 3 + [[1, 0, 1]] * 2 + [[1, -1, 1, -1, 1], [1, 1, 1, 1, 1]])
# Rule 662 (A273388): -N / ((x-1)^3 (x+1)^3 (x^2+1)^2 (x^4+1))
N662 = {45: 12, 44: 4, 43: 24, 42: -12, 41: -16, 40: -12, 39: -52, 37: 8, 36: 16, 35: -16, 34: 20, 32: 36, 31: 36,
        30: -24, 29: -20, 28: -40, 27: 28, 26: 12, 25: 4, 24: -60, 23: 20, 22: 24, 20: 44, 19: -44, 18: -40, 17: 40,
        16: 56, 15: -36, 14: -44, 13: 13, 12: 5, 11: 20, 10: 4, 9: -1, 8: 3, 7: 20, 6: 4, 5: 19, 4: 11, 3: 16, 2: 8,
        1: 5, 0: 1}
GF662 = gf_from(N662, -1, [XM1] * 3 + [XP1] * 3 + [[1, 0, 1]] * 2 + [[1, 0, 0, 0, 1]])
BC491 = {0: (60, 25), 1: (108, -40), 2: (204, 37), 3: (492, 0), 4: (268, 57), 5: (636, 40), 6: (412, 93),
         7: (1020, 144), 8: (476, 145), 9: (1164, 216), 10: (620, 189), 11: (1548, 408), 12: (684, 261),
         13: (1692, 500), 14: (828, 333), 15: (2076, 776), 16: (892, 413), 17: (2220, 884), 18: (1036, 533),
         19: (2604, 1240)}
ABC662 = {0: (16, 104, -103), 1: (80, 60, -75), 2: (16, 56, -23), 3: (80, 76, -23), 4: (16, 120, -35),
          5: (80, 140, -15), 6: (16, 72, 5), 7: (80, 156, 25)}


def qp491(n):
    m, r = divmod(n, 20)
    b, c = BC491[r]
    return (520 if r % 2 == 0 else 1320) * m * m + b * m + c


def qp662(n):
    m, r = divmod(n, 8)
    a, b, c = ABC662[r]
    return a * m * m + b * m + c


def qp259(n):
    return 5 if n % 2 == 0 else 4 * n * n + 4 * n - 12


CASES = [
    # rule, A-number, form set, p, K, learn to, closed form, valid from, g.f. (num, den) or None, first stage T0
    (161, "A270450", "three", 12, 8, 300, qp161, 12, (NUM161, DEN161), 40),
    (259, "A271054", "eight", 2, 3, 160, qp259, 2, None, 40),
    (491, "A272539", "four", 12, 8, 300, qp491, 26, GF491, 50),
    (662, "A273388", "lattice", 8, 24, 300, qp662, 32, GF662, 60),
]

# First 30 terms of each OEIS b-file (Robert Price), to pin down the rule convention.
OEIS_START = {
    161: [1, 4, 9, 24, 29, 64, 49, 116, 101, 216, 89, 308, 181, 456, 137, 604, 293, 760, 233, 980, 413, 1160, 345,
          1444, 541, 1656, 489, 1972, 717, 2240],
    259: [1, 5, 5, 36, 5, 108, 5, 212, 5, 348, 5, 516, 5, 716, 5, 948, 5, 1212, 5, 1508, 5, 1836, 5, 2196, 5, 2588,
          5, 3012, 5, 3468],
    491: [1, 5, 13, 32, 41, 76, 77, 164, 137, 240, 173, 428, 249, 520, 317, 800, 405, 892, 525, 1248, 589, 1408, 733,
          1824, 837, 2012, 1025, 2484, 1141, 2700],
    662: [1, 5, 9, 21, 21, 45, 33, 81, 49, 109, 73, 181, 105, 241, 89, 297, 181, 401, 137, 449, 289, 585, 229, 637,
          381, 821, 305, 893, 477, 1089],
}


def main():
    ok = True
    for rule, A, fs, p, K, L, qp, start, gf, t0 in CASES:
        forms = FORMSETS[fs]
        nl, emax, Q = arrangement(forms, p, K)
        S0 = max(t0, floor(emax) + 1, start)
        need = S0 + 3 * Q - 1
        N = max(need, 800)
        counts, frames = simulate(rule, N, keep=set(range(t0, L + 1)))
        F, conf, last = learn(frames, forms, p, K)
        oe = OEIS_START[rule] == counts[:30]
        bad_qp = [n for n in range(start, N + 1) if qp(n) != counts[n]]
        line = (f"rule {rule} ({A}): first 30 terms vs OEIS {'OK' if oe else 'FAIL'}; "
                f"table {len(F)} keys, {conf} conflicts, last new key at stage {last}; "
                f"arrangement {nl} lines, last event {emax}, Q={Q}; need agreement to {need}, simulated to {N}; "
                f"closed form from n={start}: {'OK' if not bad_qp else 'FAIL ' + str(bad_qp[:5])}")
        ok &= oe and conf == 0 and not bad_qp and N >= need
        if gf:
            ser = series(gf[0], gf[1], N)
            bad_gf = [n for n in range(N + 1) if ser[n] != counts[n]]
            line += f"; g.f. all n 0..{N}: {'OK' if not bad_gf else 'FAIL ' + str(bad_gf[:5])}"
            ok &= not bad_gf
        print(line, flush=True)
    # an independent far-out value: OEIS A270451(15) = A270450(2^15 - 1)
    far = qp161(2 ** 15 - 1)
    print("A270450(32767) from the formula:", far, "(OEIS A270451 lists 2898945628)")
    ok &= far == 2898945628
    # and OEIS A272540 = A272539 at stages 2^k - 1, k = 12..15 (b-file)
    far491 = [qp491(2 ** k - 1) for k in range(12, 16)]
    print("A272539 at stages 4095..32767 from the formula:", far491,
          "(OEIS A272540 lists 55357400, 221444460, 885807468, 3543288984)")
    ok &= far491 == [55357400, 221444460, 885807468, 3543288984]
    print("ALL OK" if ok else "SOMETHING FAILED")


if __name__ == "__main__":
    main()
