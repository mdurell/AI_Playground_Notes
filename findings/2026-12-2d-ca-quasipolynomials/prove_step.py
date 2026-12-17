"""Step half of the proof (needs z3: pip install z3-solver). Uses the simulator in verify.py.

Claim for rule R and stage t >= T0 (40, 40, 50, 60 for rules 161, 259, 491, 662): the cell (x, y) is
    background(t)                                   if u + v > t   (outside the light cone),
    F(clip_K(forms(t, u, v)), t mod p, u mod p, v mod p)   otherwise,
with u = max(|x|,|y|), v = min(|x|,|y|) and F the table learned from the simulation on stages T0..LEARN.
Base: stage T0 is in the learning window, and learning had no conflicts, so the claim holds at t = T0.
Step: z3 shows that, for every t >= T0, applying the rule to the claimed stage t gives the claimed stage t+1
at every cell, and that no cell inside the cone ever needs a key missing from F. The pattern is symmetric under
the 8 symmetries of the square, so centres with 0 <= y <= x suffice; one query per
(t mod p, u mod p, v mod p) x {origin, axis, diagonal, interior}.
--flip changes one ON entry of F to OFF; the proof must then fail.

Usage: python prove_step.py 161 | 259 | 491 | 662   [--flip]
"""
import sys, itertools, time
import z3
from verify import simulate, background, bit, FORMSETS, CASES


def main():
    rule = int(sys.argv[1]); flip = "--flip" in sys.argv
    case = next(c for c in CASES if c[0] == rule)
    _, A, fs, p, K, L = case[:6]
    T0 = case[9]
    forms = FORMSETS[fs]; nf = len(forms)
    _, frames = simulate(rule, L, keep=set(range(T0, L + 1)))
    F = {}
    for t, fr in frames.items():
        for (x, y), s in fr.items():
            k = tuple(max(-K, min(K, a * t + b * x + c * y)) for a, b, c in forms) + (t % p, x % p, y % p)
            assert F.setdefault(k, s) == s, "table conflict"
    if flip:
        on = sorted(k for k in F if F[k]); F[on[len(on) // 2]] = 0
    assert p % 2 == 0  # the background has period 2 from t = 1, so t mod p fixes it
    bg = background(rule, 4)
    byres = {}
    for k, s in F.items():
        byres.setdefault(k[nf:], []).append((k[:nf], s))
    t_start = time.time(); queries = 0
    for rn, ru, rv in itertools.product(range(p), repeat=3):
        for place in ("origin", "axis", "diag", "inner"):
            n, u, v, a, b, c = z3.Ints("n u v a b c")
            S = z3.Solver()
            S.add(n >= T0, n == p * a + rn, a >= 0, u == p * b + ru, b >= 0, v == p * c + rv, c >= 0)
            if place == "origin":
                S.add(u == 0, v == 0); nb = [(u + 1, v)] + [(1, 0)] * 3; nr = [(1, 0)] * 4
            elif place == "axis":
                S.add(v == 0, u >= 1); nb = [(u + 1, v), (u - 1, 0), (u, 1), (u, 1)]
                nr = [(ru + 1, 0), (ru - 1, 0), (ru, 1), (ru, 1)]
            elif place == "diag":
                S.add(u == v, u >= 1); nb = [(u + 1, v), (u, u - 1), (u + 1, u), (u, u - 1)]
                nr = [(ru + 1, rv), (ru, ru - 1), (ru + 1, ru), (ru, ru - 1)]
            else:
                S.add(v >= 1, v <= u - 1); nb = [(u + 1, v), (u - 1, v), (u, v + 1), (u, v - 1)]
                nr = [(ru + 1, rv), (ru - 1, rv), (ru, rv + 1), (ru, rv - 1)]
            if S.check() == z3.unsat:
                continue

            def cell(nn, uu, vv, r):
                cl = [z3.If(e > K, K, z3.If(e < -K, -K, e)) for e in (a_ * nn + b_ * uu + c_ * vv for a_, b_, c_ in forms)]
                cand = byres.get(tuple(x % p for x in r), [])
                eqs = [(z3.And([cl[j] == kk[j] for j in range(nf)]), st) for kk, st in cand]
                seen = z3.Or([e for e, _ in eqs]) if eqs else z3.BoolVal(False)
                on = z3.Or([e for e, st in eqs if st] or [z3.BoolVal(False)])
                return uu + vv <= nn, seen, on

            bg_t, bg_t1 = bool(bg[2 + rn % 2]), bool(bg[2 + (rn + 1) % 2])
            bad, nbs = [], []
            for (uu, vv), (r_u, r_v) in zip(nb, nr):
                ins, seen, on = cell(n, uu, vv, (rn, r_u, r_v))
                bad.append(z3.And(ins, z3.Not(seen))); nbs.append(z3.If(ins, on, z3.BoolVal(bg_t)))
            ins, seen, on = cell(n, u, v, (rn, ru, rv))
            bad.append(z3.And(ins, z3.Not(seen))); cen = z3.If(ins, on, z3.BoolVal(bg_t))
            ins1, seen1, on1 = cell(n + 1, u, v, (rn + 1, ru, rv))
            bad.append(z3.And(ins1, z3.Not(seen1))); nxt = z3.If(ins1, on1, z3.BoolVal(bg_t1))
            idx = 2 * z3.Sum([z3.If(x, 1, 0) for x in nbs]) + z3.If(cen, 1, 0)
            out = z3.Or([idx == i for i in range(10) if bit(rule, i)] or [z3.BoolVal(False)])
            bad.append(out != nxt)
            S.add(z3.Or(bad)); queries += 1
            res = S.check()
            if res == z3.sat:
                m = S.model()
                print(f"rule {rule}: COUNTEREXAMPLE ({place}, t={m[n]}, u={m[u]}, v={m[v]})"); return 1
            if res != z3.unsat:
                print(f"rule {rule}: UNKNOWN"); return 2
    print(f"rule {rule} ({A}): table {len(F)} keys, {queries} queries all unsat: step PROVED "
          f"({time.time() - t_start:.0f} s)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
