"""Part (b)/(c): census of Maekawa-valid m x n patterns up to symmetry, minimal obstructions, witness shapes.
Usage: python census.py 3x5 [4x4 ...]   -> out/census_<m>x<n>.json and a printed summary.
One process, one core (CaDiCaL incremental with assumptions)."""
import json
import sys
import time

import numpy as np

from mapfold import Folder, ascii_map, creases, maekawa_masks, sub_mask, symmetry_perms

FOLDERS = {}
MEMO = {}


def folder(h, w):
    if (h, w) not in FOLDERS:
        FOLDERS[(h, w)] = Folder(h, w)
    return FOLDERS[(h, w)]


def foldable(h, w, mask):
    key = (h, w, mask)
    if key not in MEMO:
        if h == 1 or w == 1:
            MEMO[key] = True  # unit 1-D strips always fold (Arkin et al. Sec. 3); also checked by SAT below
        else:
            MEMO[key] = folder(h, w).foldable(mask)
    return MEMO[key]


def is_minimal(m, n, mask):
    """Non-foldable and all four maximal proper sub-rectangles foldable (sub-rectangle foldability is
    monotone: restricting a valid order to a sub-rectangle stays valid)."""
    if foldable(m, n, mask):
        return False
    subs = []
    if m > 2:
        subs += [(r0, 0, m - 1, n) for r0 in (0, 1)]
    if n > 2:
        subs += [(0, c0, m, n - 1) for c0 in (0, 1)]
    return all(foldable(h, w, sub_mask(m, n, mask, r0, c0, h, w)) for r0, c0, h, w in subs)


def minimal_witnesses(m, n, mask):
    """All minimal non-foldable sub-rectangles (shape, position) of a non-foldable pattern."""
    out = []
    for h in range(2, m + 1):
        for w in range(2, n + 1):
            for r0 in range(m - h + 1):
                for c0 in range(n - w + 1):
                    sm = sub_mask(m, n, mask, r0, c0, h, w)
                    if is_minimal(h, w, sm):
                        out.append((h, w, r0, c0, sm))
    return out


def canon_reps(masks, E, G):
    arr = np.array(masks, dtype=np.int64)
    imgs = []
    for perm, comp in G:
        out = np.zeros_like(arr)
        for k in range(E):
            out |= ((arr >> k) & 1) << perm[k]
        if comp:
            out ^= (1 << E) - 1
        imgs.append(out)
    imgs = np.stack(imgs)  # |G| x M
    canon = imgs.min(axis=0)
    sel = canon == arr
    reps = arr[sel]
    rep_imgs = np.sort(imgs[:, sel], axis=0)
    orbit = 1 + (np.diff(rep_imgs, axis=0) != 0).sum(axis=0)
    return reps.tolist(), orbit.tolist()


def run(m, n):
    t0 = time.time()
    masks, E = maekawa_masks(m, n)
    G = symmetry_perms(m, n)
    reps, orbit = canon_reps(masks, E, G)
    assert sum(orbit) == len(masks)
    t1 = time.time()
    F = folder(m, n)
    nonfold = []
    ts = time.time()
    for mk, o in zip(reps, orbit):
        f = F.foldable(mk)
        MEMO[(m, n, mk)] = f
        if not f:
            nonfold.append((mk, o))
    t_sat = time.time() - ts
    minimal = []
    shapes = {}
    for mk, o in nonfold:
        wit = minimal_witnesses(m, n, mk)
        key = ' '.join(sorted(set('%dx%d' % (h, w) for h, w, *_ in wit)))
        shapes[key] = shapes.get(key, [0, 0])
        shapes[key][0] += 1
        shapes[key][1] += o
        if any(h == m and w == n for h, w, *_ in wit):
            minimal.append((mk, o))
    t2 = time.time()
    res = dict(size=f'{m}x{n}', E=E, maekawa_valid=len(masks), orbits=len(reps),
               nonfoldable=sum(o for _, o in nonfold), nonfoldable_orbits=len(nonfold),
               foldable=len(masks) - sum(o for _, o in nonfold),
               foldable_orbits=len(reps) - len(nonfold),
               minimal=sum(o for _, o in minimal), minimal_orbits=len(minimal),
               witness_shapes=shapes, minimal_reps=[mk for mk, _ in minimal],
               nonfold_reps=[mk for mk, _ in nonfold],
               t_enum_sym=round(t1 - t0, 2), t_sat=round(t_sat, 2), sat_calls=len(reps),
               ms_per_call=round(1000 * t_sat / max(1, len(reps)), 3), t_witness=round(t2 - t1 - t_sat, 2),
               t_total=round(t2 - t0, 2))
    with open(f'out/census_{m}x{n}.json', 'w') as fh:
        json.dump(res, fh)
    print(f"{m}x{n}: E={E} Maekawa-valid={len(masks)} (orbits {len(reps)}) foldable={res['foldable']} "
          f"(orbits {res['foldable_orbits']}) NONfoldable={res['nonfoldable']} (orbits {len(nonfold)}) "
          f"MINIMAL={res['minimal']} (orbits {len(minimal)}) | sym {res['t_enum_sym']}s sat {res['t_sat']}s "
          f"({res['ms_per_call']} ms/call) witness {res['t_witness']}s", flush=True)
    for k, (a, b) in sorted(shapes.items()):
        print(f'   minimal-witness shapes [{k}]: {a} orbits / {b} patterns', flush=True)
    for mk in res['minimal_reps'][:3]:
        print('   minimal obstruction:\n     ' + ascii_map(m, n, mk).replace('\n', '\n     '), flush=True)
    return res


if __name__ == '__main__':
    for arg in sys.argv[1:]:
        m, n = map(int, arg.split('x'))
        run(m, n)
