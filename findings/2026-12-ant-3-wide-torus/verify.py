"""Verify: Langton's ant on a 3-wide torus (H rows, ant starts facing along H).

Checks
  1. period(3, H) == H(3H+2) (H even) or 2H(3H+2) (H odd), for H = 2..120
  2. Lemma 1: state after 12 steps (H >= 6)
  3. Lemma 2: the 6-step glider cycle
  4. Lemma 3: at t = 6H+4 the board is blank, ant at (0,-2) facing N,
     and the board is never blank for 0 < t < 6H+4   (H = 6..120)
  5. The same simulator on an n x 3 board (3 rows, ant facing along them) reproduces every
     OEIS A386970 term up to 2,000,000 (n = 1..14 and 16, 19, 22, ..., 34).
Coordinates: x in Z/3 (columns), y in Z/H (rows), north = y-1.
"""
DX = (0, 1, 0, -1); DY = (-1, 0, 1, 0)  # N E S W

def step(g, W, H, x, y, d):
    i = y * W + x
    if g[i]: d = (d - 1) % 4; g[i] = 0
    else:    d = (d + 1) % 4; g[i] = 1
    return (x + DX[d]) % W, (y + DY[d]) % H, d

def period(W, H, limit=10**8):
    g = bytearray(W * H); x = y = d = 0; black = 0
    for t in range(1, limit + 1):
        black += -1 if g[y * W + x] else 1
        x, y, d = step(g, W, H, x, y, d)
        if black == 0 and x == 0 and y == 0 and d == 0:
            return t
    raise RuntimeError("no return")

def formula(H):
    return H * (3 * H + 2) * (1 if H % 2 == 0 else 2)

def blacks(g, W, H):
    return {(i % W, i // W) for i in range(W * H) if g[i]}

ok = True
def check(cond, msg):
    global ok
    print(("PASS " if cond else "FAIL ") + msg); ok &= bool(cond)

check(all(period(3, H) == formula(H) for H in range(2, 121)), "period formula, H = 2..120")

for H in range(6, 121):
    g = bytearray(3 * H); x = y = d = 0
    never_blank = True
    for t in range(1, 6 * H + 5):
        x, y, d = step(g, 3, H, x, y, d)
        if t == 12:
            want = {(0, H - 1), (2, H - 1), (0, 0), (1, 0), (0, 1), (2, 1)}
            if blacks(g, 3, H) != want or (x, y, d) != (1, 2, 2):
                check(False, f"Lemma 1 at H={H}")
        if t < 6 * H + 4 and not any(g):
            never_blank = False
    if not never_blank: check(False, f"board blank mid-lap at H={H}")
    if any(g) or (x, y, d) != (0, H - 2, 0): check(False, f"Lemma 3 at H={H}")
check(ok, "Lemma 1 and Lemma 3, no blank board mid-lap, H = 6..120")

# Lemma 2 on a large board: G(r) -> G(r+1) in 6 steps, touching rows r-1, r only
H = 50; r = 10
g = bytearray(3 * H); g[(r - 1) * 3 + 0] = g[(r - 1) * 3 + 2] = 1
x, y, d = 1, r, 2; touched = set()
for _ in range(6):
    touched.add(y); x, y, d = step(g, 3, H, x, y, d)
check(blacks(g, 3, H) == {(0, r), (2, r)} and (x, y, d) == (1, r + 1, 2) and touched == {r - 1, r},
      "Lemma 2 (glider moves one row per 6 steps, touches rows r-1, r only)")

# OEIS A386970, n = 1..35 (data section, read 2026-12-18)
A386970 = [6, 8, 66, 72, 954, 196, 208, 3008, 6064, 304, 69258, 246400, 400, 29404, 1366554,
           496, 9463764, 10930388, 592, 30519840, 70930202, 688, 61628268, 477526912,
           784, 363496056, 16882639776, 880, 95016238440, 116172994252, 976, 89001498224,
           801163066354, 1072, 170823484392]
small = [(n, v) for n, v in enumerate(A386970, 1) if v <= 2 * 10**6]
check(all(period(n, 3, 2 * 10**6) == v for n, v in small),
      f"OEIS A386970 on an n x 3 board, all {len(small)} terms up to 2,000,000")

print("ALL PASS" if ok else "SOME CHECKS FAILED")
raise SystemExit(0 if ok else 1)
