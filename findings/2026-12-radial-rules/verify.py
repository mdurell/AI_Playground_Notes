"""Re-runs every check for the radial-rules finding (rules 425, 513, 598, 771, 790, and 20, 126, 779, 798).
Python 3 only, no packages. About four minutes.

  1. Condition C (the rule gives the same answer for 1, 2 and 3 ON neighbours, for both cell states) holds for
     86, 425, 513, 598, 771 and fails for 790; prints the 1D rule each one runs on the radii.
     For 790 the off-axis rule is used, and the radius rows never contain the one triple (0,0,1) where axis
     cells would disagree.
  2. A 2D simulator (bit-parallel rows, background tracked) equals D(R_n), cell by cell over the whole grid, n <= N_SHAPE.
  3. The five count formulas equal the 2D simulation for n <= N_2D, and the count from the radii for n <= N_1D.
  4. Lemmas E and E1 (rule 126 in two-cell blocks), exhaustively over every radius pattern on p = 1..8.
  5. Rule 790: the radius rows equal the closed form (zeros at d = n - r odd with (d+1)/2 a submask of n+1) for
     n <= N_1D, and never contain 001 at r >= 2.
  6. The OEIS b-files, if b272089.txt, b272702.txt, b273150.txt, b273499.txt, b273561.txt are next to this script.
  7. Controls: a one-term change to each formula fails.
  8. Rules 20, 126, 779, 798: the claimed cell sets at every stage n <= N_HP, the two-step lemma for every S with
     odd m <= M_LEMMA (the README explains why that covers all m), the counts against the 2D simulator for
     n <= N_2D, controls, and the b-files b269711, b270214, b273538, b273569 and b122108 if present.
Exits 1 if anything fails.

Convention: new state = bit (2s + c) of the rule, s = ON count of the 4 von Neumann neighbours, c = centre.
OEIS counts the ON cells in the (2n+1)^2 box around the seed.
"""
import itertools
import os
import sys

N_SHAPE, N_2D, N_1D = 100, 400, 2500
RULES = {771: "273499", 598: "273150", 425: "272089", 513: "272702", 790: "273561"}


def f(rule, c, s):
    return (rule >> (2 * s + c)) & 1


def condition_c(rule):
    return all(f(rule, c, 1) == f(rule, c, 2) == f(rule, c, 3) for c in (0, 1))


def eca_number(rule):
    return sum(f(rule, c, 2 * (a + b)) << (4 * a + 2 * c + b) for a in (0, 1) for c in (0, 1) for b in (0, 1))


def background(rule, n):
    b = [0]
    for _ in range(n):
        b.append(f(rule, b[-1], 4 * b[-1]))
    return b


# ---------------------------------------------------------------- 2D simulator
def simulate(rule, N, observe=None):
    """Box counts a(0..N). Cells outside the simulated square take the background value."""
    R = N + 2
    W = 2 * R + 1
    full = (1 << W) - 1
    bg = background(rule, N + 1)
    rows = [0] * W
    rows[R] = 1 << R
    counts = []
    for t in range(N + 1):
        box = ((1 << (2 * t + 1)) - 1) << (R - t)
        counts.append(sum(bin(rows[i] & box).count("1") for i in range(R - t, R + t + 1)))
        if observe:
            observe(t, rows, R, bg[t])
        if t == N:
            break
        pad = full if bg[t] else 0
        new = []
        for i in range(W):
            c = rows[i]
            a = rows[i - 1] if i > 0 else pad
            d = rows[i + 1] if i < W - 1 else pad
            l = ((c << 1) & full) | bg[t]
            r = (c >> 1) | (bg[t] << (W - 1))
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
            new.append(out & full)
        rows = new
    return counts


# ---------------------------------------------------------------- radius model
def radii(rule, N):
    """R_n as lists over r = 0..M; radii beyond M take the background value."""
    M = 2 * N + 8
    bg = background(rule, N)
    R = [1] + [0] * M
    out = [R]
    for t in range(N):
        g = lambda r: R[r] if r <= M else bg[t]
        new = [f(rule, R[0], 4 * R[1]), f(rule, R[1], R[0] + 3 * R[2])]
        new += [f(rule, R[r], 2 * g(r - 1) + 2 * g(r + 1)) for r in range(2, M + 1)]
        R = new
        out.append(R)
    return out


def box_count(Rn, n):
    return Rn[0] + sum(Rn[r] * (4 * r if r <= n else 4 * (2 * n - r + 1)) for r in range(1, 2 * n + 1))


# ---------------------------------------------------------------- formulas
def wt(n):
    return bin(n).count("1")


def top(n):
    return n.bit_length() - 1


def a771(n):
    return 1 if n == 0 else (2 * n + 1) ** 2 - 2 ** (wt(n) + top(n) + 1)


_m598 = {0: 1}


def a598(n):
    if n not in _m598:
        m, odd = divmod(n, 2)
        _m598[n] = 2 * a598(m) - 1 if not odd else 2 * a598(m) + 8 * a598(m // 2) + 8 * (m % 2) - 5
    return _m598[n]


def a425(n):
    return a598(n) if n % 2 == 0 else (2 * n + 1) ** 2 - a598(n)


def a513(n, last_term=True):
    if n < 2:
        return [1, 4][n]
    k, odd = divmod(n, 2)
    A, B = 2 ** (wt(k) - 1), 2 ** (wt(k) - 1 + top(k))
    if not odd:
        return (4 * k + 1) ** 2 - 16 * B + 4 * A
    return (4 * k + 3) ** 2 - 32 * B + 8 * A - (1 if last_term and (k + 1) & k == 0 else 0)


def a790(n, sub=True):
    k = top(n + 1)
    j = n + 1 - 2 ** k
    s = wt(j)
    return 2 * n * n + 2 * n + 1 - 4 * ((2 ** s - 1) * (n + 1) - (2 ** s if sub else 2 ** (s - 1)) * j)


def row790(n, m=None):
    """Closed form of rule 790's radius row: R[r] = 0 iff d = n - r is odd and e = (d+1)/2 is a submask of m = n+1."""
    m = n + 1 if m is None else m
    return [0 if (n - r) % 2 and ((n - r + 1) // 2) & m == (n - r + 1) // 2 else 1 for r in range(n + 1)]


FORMULA = {771: a771, 598: a598, 425: a425, 513: a513, 790: a790}

# one-term changes that must fail
_mut = {0: 1}


def a598_mut(n):  # drops the 8[m odd] term
    if n not in _mut:
        m, odd = divmod(n, 2)
        _mut[n] = 2 * a598_mut(m) - 1 if not odd else 2 * a598_mut(m) + 8 * a598_mut(m // 2) - 5
    return _mut[n]


MUTANTS = {
    771: lambda n: 1 if n == 0 else (2 * n + 1) ** 2 - 2 ** (wt(n) + top(n)),
    598: a598_mut,
    425: a598,
    513: lambda n: a513(n, last_term=False),
    790: lambda n: a790(n, sub=False),
}


# ---------------------------------------------------------------- lemmas E, E1 (rule 126 in blocks)
def lemmas_e(P=8):
    def r126(Y, L):
        g = lambda j: Y.get(j, 0)
        return {j: int(not (g(j - 1) == g(j) == g(j + 1))) for j in range(-L, L + 1)}

    def r90(R, L):
        g = lambda j: R.get(j, 0)
        return {j: g(j - 1) ^ g(j + 1) for j in range(-L, L + 1)}

    def E(R, L):
        Y = {0: 0}
        for p in range(1, L):
            Y[2 * p - 1] = Y[2 * p] = Y[-2 * p + 1] = Y[-2 * p] = R.get(p, 0)
        return Y

    L = 4 * P
    inner = range(-2 * P + 2, 2 * P - 1)
    bad = []
    nE = nE1 = 0
    for bits in itertools.product((0, 1), repeat=P):
        R = {p: bits[p - 1] for p in range(1, P + 1)}
        R.update({-p: v for p, v in list(R.items())})
        R[0] = 0
        Y = E(R, L)
        two = r126(r126(Y, L + 4), L)
        want = E(r90(R, P + 2), L)
        nE += 1
        if any(two[j] != want.get(j, 0) for j in inner):
            bad.append(("E", bits))
        if all(not (bits[i] and bits[i + 1]) for i in range(P - 1)):
            one = r126(Y, L)
            pred = set()
            for p in range(1, P + 1):
                if R[p]:
                    pred |= set(range(2 * p - 2, 2 * p + 2))
            nE1 += 1
            if any(one[j] != (abs(j) in pred) for j in inner):
                bad.append(("E1", bits))
    return nE, nE1, bad


# ---------------------------------------------------------------- half-parity rules 20, 126, 779, 798
N_HP = 80          # cell-by-cell structure checks (set-based simulator)
M_LEMMA = 29       # two-step lemma: every odd m in 3..M_LEMMA, every S
HP = {20: "269711", 126: "270214", 779: "273538", 798: "273569"}
NB4 = ((1, 0), (-1, 0), (0, 1), (0, -1))


def step_set(rule, on, bg, L):
    new = set()
    for x in range(-L, L + 1):
        for y in range(-L, L + 1):
            s = sum(((x + dx, y + dy) in on) if max(abs(x + dx), abs(y + dy)) <= L else bg for dx, dy in NB4)
            if f(rule, (x, y) in on, s):
                new.add((x, y))
    return new


def run_set(rule, N, L):
    on, bg, out = {(0, 0)}, 0, []
    for n in range(N + 1):
        out.append(on)
        on, bg = step_set(rule, on, bg, L), f(rule, bg, 4 * bg)
    return out


def shells(R, L):
    return {(x, y) for x in range(-L, L + 1) for y in range(-L, L + 1) if abs(x) + abs(y) in R}


def S_hp(m):
    """Odd m: {m - 4e : 4e <= m, e a submask of (m+1)/2} (Pascal's row (m+1)/2 mod 2, read in from the front)."""
    h = (m + 1) // 2
    return {m - 4 * e for e in range(m // 4 + 1) if e & h == e}


def pascal_step(Sm):
    out = set()
    for r in Sm:
        for t in (r - 2, r + 2):
            if t >= 0:
                out ^= {t}
    return out


def TPF(m):
    k = top(m + 1)
    q = (m + 1 - 2 ** k) // 2
    return 2 ** wt(q) * (2 ** k - 1), 2 ** wt(q), int((m + 3) & (m + 2) == 0)


def a20(n, cut=0):
    if n == 0:
        return 1
    if n % 2:
        return 4 * TPF(n)[0]
    T, P, F = TPF(n - 1)
    return 8 * T - 4 * P + (4 - cut) * F


def a126(n, cut=0):
    if n == 0:
        return 1
    if n % 2:
        T, P, F = TPF(n)
        return 8 * T - 4 * P + (n == 1)
    T, P, F = TPF(n - 1)
    return 16 * T - (12 - cut) * P + 8 * F


def a779(n, cut=0):
    return 1 if n == 0 else (2 * n + 1) ** 2 - a20(n) - cut


def a798(n, cut=0):
    return [1, 5][n] if n < 2 else 2 * (n + 1) ** 2 + 2 * (n + 1) + 1 - a20(n + 1 - cut)


HP_FORMULA = {20: a20, 126: a126, 779: a779, 798: a798}


def pairs126(Sm):
    return {r for rho in Sm for r in (rho - 1, rho) if r >= 1}


def half_parity(here):
    ok, skipped = True, []

    def report(name, good):
        nonlocal ok
        print(f"{name}: {'OK' if good else 'FAIL'}")
        ok &= bool(good)

    report("S(m+2) = Pascal step of S(m), and T, P, F = sum, size, [1 in S(m)], odd m < 4000",
           all(S_hp(m + 2) == pascal_step(S_hp(m)) and
               TPF(m) == (sum(S_hp(m)), len(S_hp(m)), int(1 in S_hp(m))) for m in range(1, 4000, 2)))
    L = N_HP + 3
    st = {r: run_set(r, N_HP, L) for r in HP}
    inner = {(x, y) for x in range(-L + 1, L) for y in range(-L + 1, L)}
    s20, s126, s779, s798 = st[20], st[126], st[779], st[798]
    report(f"rule 20: front shell n full, nothing beyond, ON cells on parity n, n <= {N_HP}",
           all(shells({n}, L) <= s20[n] and all(abs(x) + abs(y) <= n and (x + y - n) % 2 == 0 for x, y in s20[n])
               for n in range(N_HP + 1)))
    report(f"rule 20: odd stages = D(S(n)), n <= {N_HP}",
           all(s20[n] == shells(S_hp(n), L) for n in range(1, N_HP + 1, 2)))
    report(f"rule 126: odd stages = D(pairs), plus the origin at n = 1, n <= {N_HP}",
           all(s126[n] == shells(pairs126(S_hp(n)), L) | ({(0, 0)} if n == 1 else set()) for n in range(1, N_HP + 1, 2)))

    def even126(n):
        Sm = S_hp(n - 1)
        R = {r for rho in Sm for r in range(rho - 2, rho + 2) if r >= 1}
        cut = {(x, y) for (x, y) in shells({rho - 1 for rho in Sm if rho >= 2}, L) if x == 0 or y == 0}
        return shells(R, L) - cut
    report(f"rule 126: even stages = dilation of the pairs minus axis cells at rho - 1, n <= {N_HP}",
           all(s126[n] == even126(n) for n in range(2, N_HP + 1, 2)))
    report(f"rule 779 = complement of rule 20 at every stage n = 1..{N_HP}",
           all(s779[n] & inner == inner - s20[n] for n in range(1, N_HP + 1)))
    report(f"rule 798 stage n = Dia(n+1) minus rule 20 stage n+1, n = 2..{N_HP - 1}",
           all(s798[n] == shells(set(range(n + 2)), L) - s20[n + 1] for n in range(2, N_HP)))

    tot = bad = 0
    for m in range(3, M_LEMMA + 1, 2):
        cls = [r for r in range(m % 4, m, 4) if r >= 1]
        LL = m + 5
        for bits in itertools.product((0, 1), repeat=len(cls)):
            Sm = {m} | {r for r, b in zip(cls, bits) if b}
            for rule, conf in ((20, lambda X: shells(X, LL)), (126, lambda X: shells(pairs126(X), LL))):
                tot += 1
                bad += step_set(rule, step_set(rule, conf(Sm), 0, LL), 0, LL) != conf(pascal_step(Sm))
    report(f"two-step lemma, rules 20 and 126, every S for odd m = 3..{M_LEMMA} ({tot} cases)", bad == 0)
    ctl = sum(step_set(20, step_set(20, shells(X, 14), 0, 14), 0, 14) != shells({abs(t) for r in X for t in (r - 2, r + 2)}, 14)
              for X in ({9}, {9, 1}, {9, 5, 1}))
    report("control: reflecting rho - 2 = -1 to +1 instead of dropping it fails exactly when 1 is in S", ctl == 2)

    for rule, fn in HP_FORMULA.items():
        counts = simulate(rule, N_2D)
        b2 = [n for n in range(N_2D + 1) if counts[n] != fn(n)]
        first = next((n for n in range(N_2D + 1) if fn(n, cut=1) != fn(n)), None)
        report(f"rule {rule}: formula = 2D count for n <= {N_2D}; one-term change departs at n = {first}",
               not b2 and first is not None)
        bfile = os.path.join(here, f"b{HP[rule]}.txt")
        if os.path.exists(bfile):
            data = [ln.split() for ln in open(bfile) if ln.strip() and not ln.startswith("#")]
            report(f"A{HP[rule]} b-file, n = 0..{data[-1][0]}", all(fn(int(n)) == int(v) for n, v in data))
        else:
            print(f"b{HP[rule]}.txt not found; skipping the OEIS comparison")
            skipped.append(HP[rule])
    bfile = os.path.join(here, "b122108.txt")
    if os.path.exists(bfile):
        data = [ln.split() for ln in open(bfile) if ln.strip() and not ln.startswith("#")]
        report(f"A122108 b-file (offset 1), n = 1..{data[-1][0]} = rule 20 at n - 1", all(a20(int(n) - 1) == int(v) for n, v in data))
    else:
        print("b122108.txt not found; skipping")
        skipped.append("122108")
    return ok, skipped


# ---------------------------------------------------------------- main
def main():
    ok = True
    skipped = []
    here = os.path.dirname(os.path.abspath(__file__))

    for rule in (86, 425, 513, 598, 771, 790):
        print(f"rule {rule}: condition C {'holds' if condition_c(rule) else 'fails'}; radius rule = ECA {eca_number(rule)}")
    ok &= all(condition_c(r) for r in (86, 425, 513, 598, 771)) and not condition_c(790)

    for rule in (86, 425, 513, 598, 771, 790):
        Rs = radii(rule, max(N_SHAPE, N_1D))
        bad = []

        def observe(t, rows, R, bgt):
            if t > N_SHAPE or bad:
                return
            Rt = Rs[t]
            M = len(Rt) - 1
            for i, row in enumerate(rows):
                for xi in range(len(rows)):
                    r = abs(xi - R) + abs(i - R)
                    if ((row >> xi) & 1) != (Rt[r] if r <= M else bgt):
                        bad.append(t)
                        return

        counts = simulate(rule, max(N_SHAPE, N_2D) if rule in FORMULA else N_SHAPE, observe)
        print(f"rule {rule}: 2D pattern = D(R_n), every cell, n <= {N_SHAPE}: {'OK' if not bad else 'FAIL at ' + str(bad[:1])}")
        ok &= not bad
        if rule not in FORMULA:
            continue
        if rule == 790:
            trim = lambda R, n: R[: n + 1] if not any(R[n + 1:]) else None
            rb = [n for n in range(N_1D + 1) if trim(Rs[n], n) != row790(n)]
            t001 = [n for n in range(N_1D + 1) for r in range(2, len(Rs[n]) - 1)
                    if (Rs[n][r - 1], Rs[n][r], Rs[n][r + 1]) == (0, 0, 1)]
            ctl = next((n for n in range(N_1D + 1) if row790(n) != row790(n, m=n)), None)
            print(f"rule 790: radius rows = closed form for n <= {N_1D}: {'OK' if not rb else 'FAIL at ' + str(rb[:3])}; "
                  f"001 at r >= 2: {'never' if not t001 else 'FAIL at ' + str(t001[:3])}; "
                  f"control (submasks of n, not n+1) departs at n = {ctl}")
            ok &= not rb and not t001 and ctl is not None
        fn = FORMULA[rule]
        b2 = [n for n in range(N_2D + 1) if counts[n] != fn(n)]
        b1 = [n for n in range(N_1D + 1) if box_count(Rs[n], n) != fn(n)]
        print(f"rule {rule}: formula = 2D count for n <= {N_2D}: {'OK' if not b2 else 'FAIL at ' + str(b2[:3])}; "
              f"= count from radii for n <= {N_1D}: {'OK' if not b1 else 'FAIL at ' + str(b1[:3])}")
        ok &= not b2 and not b1
        first = next((n for n in range(N_1D + 1) if MUTANTS[rule](n) != fn(n)), None)
        print(f"rule {rule}: control (one-term change to the formula) departs at n = {first}")
        ok &= first is not None
        anum = RULES[rule]
        bfile = os.path.join(here, f"b{anum}.txt")
        if os.path.exists(bfile):
            data = [ln.split() for ln in open(bfile) if ln.strip() and not ln.startswith("#")]
            bb = [int(n) for n, v in data if fn(int(n)) != int(v)]
            print(f"A{anum} b-file, n = 0..{data[-1][0]}: {'OK' if not bb else 'FAIL at ' + str(bb[:3])}")
            ok &= not bb
        else:
            print(f"b{anum}.txt not found; skipping the OEIS comparison")
            skipped.append(anum)

    nE, nE1, bad = lemmas_e()
    print(f"Lemma E over {nE} radius patterns, Lemma E1 over {nE1}: {'OK' if not bad else 'FAIL ' + str(bad[:2])}")
    ok &= not bad

    hp_ok, hp_skipped = half_parity(here)
    ok &= hp_ok
    skipped += hp_skipped

    if ok:
        print("ALL OK" + (f" (OEIS comparison skipped for A{', A'.join(skipped)})" if skipped else ""))
    else:
        print("SOMETHING FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
