"""Untrusted data generator for MapFold/TwoRow*.lean (A403307, 2 x n counts).

For each n: all Maekawa-valid masks in the Lean encoding (bit bitIdx n cr: H 1 c -> c, V r c ->
n + r(n-1) + c-1), orbit representatives = least mask under column mirror x row mirror x complement (as
TwoRow.canon), foldable representatives with a layer order (pysat CaDiCaL via mapfold.Folder, re-checked by
mapfold.check_order), and for each non-foldable representative whose left and right 2 x (n-1) sub-maps both
fold an LRAT refutation of Lean's `flatCNF 2 n (decode n rep)` (CaDiCaL DRAT -> drat-trim -L -> renumbered,
deletion steps dropped).
Writes certs/tworow/fold<n>.txt and cert<n>.txt.

Run from lean/ after `lake env lean scripts/GenCnfTwoRow.lean`:
  python scripts/gen_tworow.py <drat-trim> N_MAX
"""
import os
import subprocess
import sys
import tempfile
import time

import numpy as np
from pysat.solvers import Solver

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..'))
from mapfold import Folder, check_order, creases as mf_creases  # noqa: E402

D = sys.argv[1]
NMAX = int(sys.argv[2])
NMIN = int(sys.argv[3]) if len(sys.argv) > 3 else 0
OUT = 'certs/tworow'
os.makedirs(OUT, exist_ok=True)
TMP = tempfile.mkdtemp(prefix='tworow_', dir='.lake')


def lean_creases(n):
    """creases 2 n in Lean list order, as ('H'|'V', r, c)."""
    return [('H', 1, c) for c in range(n)] + [('V', r, c) for r in range(2) for c in range(1, n)]


def bit_idx(n, cr):
    k, r, c = cr
    return c if k == 'H' else n + r * (n - 1) + (c - 1)


def sym_c(n, g, cr):
    cf, rf, _ = g
    k, r, c = cr
    if cf:
        cr = (k, r, n - 1 - c) if k == 'H' else (k, r, n - c)
        k, r, c = cr
    if rf:
        cr = (k, 2 - r, c) if k == 'H' else (k, 1 - r, c)
    return cr


SYMS = [(cf, rf, cp) for cp in (0, 1) for rf in (0, 1) for cf in (0, 1)]


def canon_vec(n, masks):
    """Least orbit element of each mask (numpy uint64 array)."""
    C = lean_creases(n)
    E = len(C)
    best = masks.copy()
    for g in SYMS:
        img = np.zeros_like(masks)
        for cr in C:
            src = bit_idx(n, sym_c(n, g, cr))
            b = (masks >> np.uint64(src)) & np.uint64(1)
            if g[2]:
                b ^= np.uint64(1)
            img |= b << np.uint64(bit_idx(n, cr))
        best = np.minimum(best, img)
    return best


def canon1(n, k):
    return int(canon_vec(n, np.array([k], dtype=np.uint64))[0])


def maekawa_masks(n):
    """All masks of 2 x n satisfying Maekawa at every interior vertex."""
    if n == 0:
        return np.array([0], dtype=np.uint64)
    free = 2 * n - 1  # H bits 0..n-1, V0 bits n..2n-2
    lo = np.arange(1 << free, dtype=np.uint64)
    out = lo.copy()
    for c in range(1, n):
        h1 = (lo >> np.uint64(c - 1)) & np.uint64(1)
        h2 = (lo >> np.uint64(c)) & np.uint64(1)
        v0 = (lo >> np.uint64(n + c - 1)) & np.uint64(1)
        v1 = (h1 + h2 + v0 + np.uint64(1)) & np.uint64(1)
        out |= v1 << np.uint64(n + (n - 1) + c - 1)
    return out


def sub_mask(n, k, c0):
    out = 0
    for cr in lean_creases(n - 1):
        kk, r, c = cr
        if (k >> bit_idx(n, (kk, r, c + c0))) & 1:
            out |= 1 << bit_idx(n - 1, cr)
    return out


def cnf_for(n, k, base):
    """Lean flatCNF 2 n (decode n k): base clauses (from the k = 0 dump) with the M/V units replaced."""
    hdr, cls = base
    E = len(lean_creases(n))
    N = 2 * n
    units = []
    for cr in lean_creases(n):
        kk, r, c = cr
        f, g = ((r - 1, c), (r, c)) if kk == 'H' else ((r, c - 1), (r, c))
        up, down = (f, g) if (f[0] + f[1]) % 2 == 0 else (g, f)
        a, b = (down, up) if (k >> bit_idx(n, cr)) & 1 else (up, down)
        ia, ib = a[0] * n + a[1], b[0] * n + b[1]
        lit = (ib + ia * N + 1) if ia < ib else -(ia + ib * N + 1)
        units.append(f'{lit} 0\n')
    return hdr + ''.join(cls[:-E]) + ''.join(units)


def load_base(n):
    lines = open(f'.lake/cnf/tworow_base_{n}.cnf').read().splitlines(keepends=True)
    return lines[0], lines[1:]


def lrat(n, k, base):
    txt = cnf_for(n, k, base)
    cnf = os.path.join(TMP, 'f.cnf')
    open(cnf, 'w').write(txt)
    lines = txt.splitlines()[1:]
    cls = [[int(x) for x in l.split()[:-1]] for l in lines]
    with Solver(name='cadical195', bootstrap_with=cls, with_proof=True) as s:
        assert not s.solve(), (n, k, 'satisfiable')
        open(os.path.join(TMP, 'f.drat'), 'w').write('\n'.join(s.get_proof()) + '\n')
    r = subprocess.run([D, cnf, os.path.join(TMP, 'f.drat'), '-L', os.path.join(TMP, 'f.lrat')],
                       capture_output=True, text=True)
    assert 's VERIFIED' in r.stdout, (n, k, 'drat-trim failed')
    subprocess.run([sys.executable, os.path.join(HERE, 'renumber_lrat.py'), str(len(cls)),
                    os.path.join(TMP, 'f.lrat'), os.path.join(TMP, 'g.lrat')], check=True)
    # drop deletion steps: they only free memory in the checker and make up ~99% of the bytes
    return ''.join(l for l in open(os.path.join(TMP, 'g.lrat')) if l.split()[1] != 'd')


def main():
    status = {}  # n -> {rep: bool foldable}
    for n in range(NMIN, NMAX + 1):
        t0 = time.time()
        if n >= 1:
            base = load_base(n)
            # cross-check the unit replacement against Lean's own dump
            kc = 12345 % (1 << (3 * n - 2))
            assert cnf_for(n, kc, base) == open(f'.lake/cnf/tworow_check_{n}_{kc}.cnf').read(), n
        masks = maekawa_masks(n)
        reps = np.unique(canon_vec(n, masks))
        if n >= 2 and n - 1 not in status:
            # resume: recompute the n-1 statuses from the files
            prev = {}
            for line in open(f'{OUT}/fold{n - 1}.txt'):
                prev[int(line.split()[0])] = True
            status[n - 1] = prev
        st = {}
        fold_lines, cert_blocks = [], []
        if n <= 1:
            for k in reps:
                k = int(k)
                order = [0, 1] if n == 1 else []
                if n == 1 and (k & 1):  # mountain H 1 0: face (0,0) up above face (1,0)
                    order = [1, 0]
                st[k] = True
                fold_lines.append(' '.join(map(str, [k] + order)))
        else:
            F = Folder(2, n)
            mfc = mf_creases(2, n)
            pos = {('H' if t == 'H' else 'V', r, c): i for i, (t, r, c, *_r) in enumerate(mfc)}
            perm = [pos[cr] for cr in lean_creases(n)]
            nmin = 0
            for k in reps:
                k = int(k)
                mf = 0
                for i, p in enumerate(perm):
                    if (k >> i) & 1:
                        mf |= 1 << p
                if F.foldable(mf):
                    order = F.order()
                    assert check_order(2, n, order, mf)[0]
                    st[k] = True
                    fold_lines.append(' '.join(map(str, [k] + order)))
                else:
                    st[k] = False
                    sub_nf = any(not status[n - 1].get(canon1(n - 1, sub_mask(n, k, c0)), False)
                                 for c0 in (0, 1))
                    if not sub_nf:
                        nmin += 1
                        cert_blocks.append(f'# {k}\n' + lrat(n, k, base))
            F.s.delete()
        status[n] = {k: v for k, v in st.items() if v}
        open(f'{OUT}/fold{n}.txt', 'w').write('\n'.join(fold_lines) + '\n')
        open(f'{OUT}/cert{n}.txt', 'w').write(''.join(cert_blocks))
        orbit_fold = sum(st.values())
        print(f'n={n} maekawa={len(masks)} orbits={len(reps)} fold_orbits={orbit_fold} '
              f'certs={len(cert_blocks)} cert_bytes={sum(map(len, cert_blocks))} t={time.time() - t0:.1f}s',
              flush=True)


main()
