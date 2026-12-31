"""Brute-force check of the short hand proof that W_n does not fold.
Every step only uses faces in a 4-column (or 3-column) window. For each window we enumerate ALL orders of its
faces satisfying W_n's own MV and non-crossing constraints among creases inside the window (a necessary condition
for any restriction of a flat state of W_n), and check the step holds in every one."""
import sys
sys.path.insert(0, sys.argv[1])
from mapfold import creases, up_down

def W_label(n, kind, r, c):
    if kind == 'V':   # vertical line x = c
        if r == 0: return 'M' if c in (1, n - 1) else 'V'
        if r == 1: return 'M' if c == 1 else 'V'
        return 'V'
    # horizontal: r = 1 or 2, column c
    if c in (0, n - 1): return 'V'
    if r == 1: return 'M' if c % 2 == 1 else 'V'
    return 'V' if c % 2 == 1 else 'M'

def window_orders(n, cols):
    m = 3
    faces = [r * n + c for r in range(m) for c in cols]
    fs = set(faces)
    C = [cr for cr in creases(m, n) if cr[3] in fs and cr[4] in fs]
    rel = []  # (low, high) forced by MV: mountain -> up face above down face
    for cr in C:
        u, d = up_down(cr, n)
        lab = W_label(n, cr[0], cr[1], cr[2])
        rel.append((d, u) if lab == 'M' else (u, d))
    inc = {f: [] for f in faces}
    side_cr = {}
    for cr in C:
        inc[cr[3]].append((cr[4], cr[5])); inc[cr[4]].append((cr[3], cr[5]))
        side_cr.setdefault(cr[5], []).append((cr[3], cr[4]))
    preds = {f: [lo for lo, hi in rel if hi == f] for f in faces}
    pos = {f: -1 for f in faces}
    out = []
    def rec(h):
        if h == len(faces):
            out.append(dict(pos)); return
        for f in faces:
            if pos[f] >= 0 or any(pos[p] < 0 for p in preds[f]):
                continue
            ok = True
            for g, side in inc[f]:
                pg = pos[g]
                if pg < 0: continue
                for c, d in side_cr[side]:
                    if {c, d} & {f, g}: continue
                    if (pos[c] > pg) != (pos[d] > pg):   # unplaced (-1) or placed below pg: outside
                        ok = False; break
                if not ok: break
            if ok:
                pos[f] = h; rec(h + 1); pos[f] = -1
    rec(0)
    return out

def main():
    allok = True
    for n in range(4, 21, 2):
        a = lambda c: 0 * n + c; b = lambda c: 1 * n + c; cc = lambda c: 2 * n + c
        L = window_orders(n, range(0, 4))
        left = all(o[cc(0)] < o[b(0)] < o[b(1)] < o[b(2)] < o[cc(2)] < o[cc(1)] and o[cc(2)] < o[cc(3)]
                   and o[b(3)] < o[b(2)] for o in L)
        start = all(o[b(1)] < o[b(3)] for o in L)
        prop = True; nprop = 0
        for i in range(1, n - 3):          # windows i..i+3, i+3 <= n-1
            Wd = window_orders(n, range(i, i + 4)); nprop += len(Wd)
            for o in Wd:
                if i % 2 == 1:
                    if o[b(i)] < o[b(i + 2)] and not (o[b(i + 1)] > o[b(i + 3)]): prop = False
                else:
                    if o[b(i)] > o[b(i + 2)] and not (o[b(i + 1)] < o[b(i + 3)]): prop = False
        p = n - 3
        R = window_orders(n, range(p, p + 3))
        right = all(o[b(p + 2)] < o[a(p + 2)] < o[a(p + 1)] < o[a(p)] < o[b(p)] for o in R)
        ok = left and start and prop and right and p % 2 == 1
        allok &= ok
        print(f'n={n}: left-end orders {len(L)} forced={left} b1<b3={start}; '
              f'propagation windows checked ({nprop} orders) ok={prop}; right-end orders {len(R)} forced={right} -> {"OK" if ok else "FAIL"}')
    print('ALL STEPS HOLD' if allok else 'SOME STEP FAILS')

main()
