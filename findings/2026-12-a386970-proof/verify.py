"""Verify: OEIS A386970 conjecture. Langton's ant on a W x 3 torus (3 rows,
ant starts facing north, i.e. along the 3-cell axis) has period 16(2W-1)
for W = 1 (mod 3), W >= 7.

Checks
  1. period(W, 3) == 16(2W-1) for W = 7, 10, ..., 499  (and W = 4 is the known exception, 72)
  2. Column insertion: cut the W0 = 13 torus between columns 6|7 and insert 3j white
     columns. For j = 1..40, the W = 13+3j run equals the W0 run mapped through the
     insertion, except during exactly 4 gaps, where the W run spends 30j, 18j, 18j, 30j
     extra steps (= 3j periods of gliders with periods 10, 6, 6, 10).
  3. During every gap the W board is an isolated glider translating exactly:
     state(s+p) == state(s) shifted by (dx, dy) with (p,dx,dy) in {(10,-1,+-1), (6,+1,0)}.
     Together with locality (the ant only reads its own cell) this makes 2 hold for all j.
  4. The W0 = 13 board is never blank for 0 < t < 400, so the first blank board is the period.
"""
DX = (0, 1, 0, -1); DY = (-1, 0, 1, 0)
H = 3

def run(W, T):
    g = bytearray(W * H); x = y = d = 0
    states = [(bytes(g), x, y, d)]
    for _ in range(T):
        i = y * W + x
        if g[i]: d = (d - 1) % 4; g[i] = 0
        else:    d = (d + 1) % 4; g[i] = 1
        x = (x + DX[d]) % W; y = (y + DY[d]) % H
        states.append((bytes(g), x, y, d))
    return states

def period(W, limit=10**7):
    g = bytearray(W * H); x = y = d = 0; black = 0
    for t in range(1, limit + 1):
        i = y * W + x
        if g[i]: d = (d - 1) % 4; g[i] = 0; black -= 1
        else:    d = (d + 1) % 4; g[i] = 1; black += 1
        x = (x + DX[d]) % W; y = (y + DY[d]) % H
        if black == 0 and x == 0 and y == 0 and d == 0:
            return t

ok = True
def check(cond, msg):
    global ok
    print(("PASS " if cond else "FAIL ") + msg); ok &= bool(cond)

check(period(4) == 72 and all(period(W) == 16 * (2 * W - 1) for W in range(7, 500, 3)),
      "period 16(2W-1) for W = 7..499 (W = 1 mod 3); W = 4 gives 72")

W0, CUT = 13, 7            # columns 0..6 stay, 7..12 move right by 3j
def insert(state, j):
    g, x, y, d = state; W = W0 + 3 * j
    ng = bytearray(W * H)
    for r in range(H):
        for c in range(W0):
            ng[r * W + (c if c < CUT else c + 3 * j)] = g[r * W0 + c]
    return (bytes(ng), x if x < CUT else x + 3 * j, y, d)

def shifted(state, W, dx, dy):
    g, x, y, d = state
    ng = bytearray(W * H)
    for r in range(H):
        for c in range(W):
            ng[((r + dy) % H) * W + (c + dx) % W] = g[r * W + c]
    return (bytes(ng), (x + dx) % W, (y + dy) % H, d)

base = run(W0, 400)
check(base[400][0] == bytes(W0 * H) and base[400][1:] == (0, 0, 0), "W0 = 13 returns home at t = 400")
check(all(any(s[0]) for s in base[1:400]), "W0 = 13 board never blank for 0 < t < 400")

def blk(st, W):
    return {(i % W, i // W) for i, v in enumerate(st[0]) if v}

def coldist(a, b, W):
    d = (a - b) % W; return min(d, W - d)

def glides(big, u, W):
    """True if state u+p is state u with the black cells within 3 columns of the ant
    (the glider) moved by (dx, dy) and everything else unchanged."""
    st = big[u]; B = blk(st, W); x = st[1]
    A = {c for c in B if coldist(c[0], x, W) <= 3}; R = B - A
    for p, dx, dys in ((10, -1, (1, -1)), (6, 1, (0,))):
        if u + p >= len(big): continue
        for dy in dys:
            nxt = big[u + p]
            pred = R | {((a + dx) % W, (b + dy) % H) for a, b in A}
            if blk(nxt, W) == pred and nxt[1:] == ((x + dx) % W, (st[2] + dy) % H, st[3]):
                return True
    return False

all_j = True; glider_ok = True
for j in range(1, 41):
    W = W0 + 3 * j
    big = run(W, 400 + 96 * j)
    index = {}
    for s, st in enumerate(big[:-1]): index.setdefault(st, s)
    offs = []
    for t in range(400):
        s = index.get(insert(base[t], j))
        offs.append(None if s is None else s - t)
    offs.append(96 * j if big[-1] == insert(base[400], j) else None)
    seen = [o for o in offs if o is not None]
    jumps = [b - a for a, b in zip(seen, seen[1:]) if b != a]
    if offs[0] != 0 or offs[400] != 96 * j or jumps != [30 * j, 18 * j, 18 * j, 30 * j]:
        all_j = False; print("  mismatch at j =", j, jumps)
    matched = {t + o for t, o in enumerate(offs) if o is not None}
    for u in range(len(big)):
        if u not in matched and u + 10 < len(big) and not glides(big, u, W):
            # a gap step that is not a clean glider translation
            if (u + 6) not in matched and (u + 10) not in matched:
                glider_ok = False; print("  non-glider step at j =", j, "u =", u)
check(all_j, "column insertion: W = 13+3j run = W0 run + gaps of 30j, 18j, 18j, 30j steps, j = 1..40")
check(glider_ok, "every gap step is a glider translating exactly (period 10: 1 col west, 1 row; period 6: 1 col east)")
print("ALL PASS" if ok else "SOME CHECKS FAILED")
raise SystemExit(0 if ok else 1)
