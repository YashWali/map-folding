"""Part (a) validation of the MapFold SAT encoding. Usage: python validate.py > out/validate.txt"""
import itertools
import subprocess
import sys
import time

from mapfold import (Folder, ascii_map, check_order, creases, enumerate_states, maekawa_masks, maekawa_ok,
                     simple_foldable, symmetry_perms, apply_sym, sub_mask, taco_tortilla_constraints, mask_to_mv)

OK = True


def check(cond, msg):
    global OK
    print(('PASS ' if cond else 'FAIL ') + msg, flush=True)
    OK &= bool(cond)


# OEIS folded-state counts (Lunnon 1968/1971): A001415 (2xn), A001416 (3xn), A001418 (nxn), A000136 (1xn)
OEIS = {(1, 4): 16, (1, 5): 50, (1, 6): 144, (2, 1): 2, (2, 2): 8, (2, 3): 60, (2, 4): 320, (2, 5): 1980,
        (2, 6): 10512, (3, 1): 6, (3, 2): 60, (3, 3): 1368, (3, 4): 15552, (3, 5): 201240, (4, 4): 300608}

print('== 1. taco-tortilla constraints are vacuous for unit maps (computed from geometry)')
for m, n in [(2, 2), (3, 5), (4, 4)]:
    check(taco_tortilla_constraints(m, n) == [], f'{m}x{n}: 0 taco-tortilla constraints')

print('\n== 2. brute-force folded-state enumeration (no SAT) vs OEIS map-folding counts')
ENUM = {}
for (m, n), want in OEIS.items():
    t = time.time()
    cnt = enumerate_states(m, n)
    ENUM[(m, n)] = cnt
    got = sum(cnt.values())
    check(got == want, f'{m}x{n}: {got} folded states (OEIS {want}); {len(cnt)} distinct M/V patterns; '
                       f'{time.time() - t:.1f}s')

print('\n== 3. SAT (CaDiCaL 1.9.5 via pysat) vs brute force, pattern by pattern')
for m, n in [(2, 2), (2, 3), (2, 4), (2, 5), (3, 3), (3, 4)]:
    F = Folder(m, n)
    E = F.E
    t = time.time()
    agree = bad_orders = 0
    nonmk_fold = 0
    for mask in range(1 << E):
        s = F.foldable(mask)
        b = mask in ENUM[(m, n)]
        agree += (s == b)
        if s:
            v, _ = check_order(m, n, F.order(), mask)
            bad_orders += (not v)
            nonmk_fold += (not maekawa_ok(m, n, mask))
    check(agree == 1 << E and bad_orders == 0 and nonmk_fold == 0,
          f'{m}x{n}: all {1 << E} patterns agree ({agree}); SAT orders re-checked independently, '
          f'{bad_orders} invalid; {nonmk_fold} non-Maekawa patterns SAT; {time.time() - t:.1f}s')
for m, n in [(2, 6), (3, 5), (4, 4)]:
    F = Folder(m, n)
    masks, E = maekawa_masks(m, n)
    t = time.time()
    agree = sum(F.foldable(mk) == (mk in ENUM[(m, n)]) for mk in masks)
    inside = all(maekawa_ok(m, n, mk) for mk in ENUM[(m, n)])
    check(agree == len(masks) and inside, f'{m}x{n}: all {len(masks)} Maekawa-valid patterns agree; every '
                                          f'brute-force pattern is Maekawa-valid; {time.time() - t:.1f}s')

print('\n== 4. Arkin et al. (cs/0011026) Figure 12: two 3x3 maps that fold flat but not by simple folds')
# overlap numbers as printed (rows top to bottom); M/V as read from the figure (dashed = valley, dot-dashed = mtn)
FIG12 = [([[2, 1, 7], [4, 5, 6], [3, 9, 8]],
          dict(H10='M', H11='V', H12='V', H20='M', H21='M', H22='V', V01='V', V11='V', V21='M', V02='V',
               V12='M', V22='M')),
         ([[5, 4, 6], [2, 3, 7], [1, 9, 8]],
          dict(H10='V', H11='M', H12='M', H20='M', H21='M', H22='V', V01='V', V11='V', V21='M', V02='V',
               V12='M', V22='M'))]
C = creases(3, 3)
F33 = Folder(3, 3)
for i, (num, mv) in enumerate(FIG12):
    read = 0
    for k, cr in enumerate(C):
        if mv['%s%d%d' % cr[:3]] == 'M':
            read |= 1 << k
    faces_by_num = sorted(range(9), key=lambda f: num[f // 3][f % 3])
    res = []
    for order in (faces_by_num, faces_by_num[::-1]):  # '1' = bottom or top
        v, derived = check_order(3, 3, order)
        res.append((v, derived))
    v0, d0 = res[0]
    v1, d1 = res[1]
    full = (1 << len(C)) - 1
    match = read in (d0, d1, d0 ^ full, d1 ^ full)
    check(v0 and v1, f'Fig12 map {i + 1}: printed overlap order is a valid folded state under our constraints')
    check(match, f'Fig12 map {i + 1}: M/V read off the figure equals the pattern induced by the printed order '
                 f'(up to the global flip)')
    sf, _ = simple_foldable(3, 3, read)
    check(F33.foldable(read) and not sf, f'Fig12 map {i + 1}: SAT foldable, NOT all-layers simple-foldable')
    print(ascii_map(3, 3, read))

print('\n== 5. simple folds vs flat folds (all Maekawa-valid patterns)')
for m, n in [(2, 2), (2, 3), (2, 4), (2, 5), (3, 3), (3, 4)]:
    F = Folder(m, n)
    masks, E = maekawa_masks(m, n)
    t = time.time()
    nf = ns = viol = 0
    examples = []
    for mk in masks:
        f = F.foldable(mk)
        s, order = simple_foldable(m, n, mk)
        if s:
            ok = check_order(m, n, order, mk)[0] or check_order(m, n, order[::-1], mk)[0]
            viol += (not ok) or (not f)
        nf += f
        ns += s
        if f and not s and len(examples) < 1:
            examples.append(mk)
    check(viol == 0, f'{m}x{n}: Maekawa-valid {len(masks)}, flat-foldable {nf}, all-layers simple-foldable {ns}, '
                     f'flat-but-not-simple {nf - ns}; simple folds always give a SAT-valid order ({viol} viol); '
                     f'{time.time() - t:.1f}s')
    if examples and (m, n) == (2, 4):
        print('  2x4 example that folds flat but not by all-layers simple folds:')
        print('  ' + ascii_map(m, n, examples[0]).replace('\n', '\n  '))

print('\n== 6. Nishat (2013): non-foldable (locally flat-foldable) 2xn patterns exist for every n >= 5')
for n in range(2, 10):
    F = Folder(2, n)
    masks, E = maekawa_masks(2, n)
    t = time.time()
    nf = sum(not F.foldable(mk) for mk in masks)
    print(f'  2x{n}: Maekawa-valid {len(masks)}, non-foldable {nf}  ({time.time() - t:.1f}s)', flush=True)
    if n <= 4:
        check(nf == 0, f'2x{n} has no non-foldable pattern')
    else:
        check(nf > 0, f'2x{n} has non-foldable patterns')

print('\n== 7. foldability is invariant under the symmetry group (D2/D4 x complement)')
for m, n in [(3, 3), (3, 4), (4, 4)]:
    masks, E = maekawa_masks(m, n)
    fold = set(ENUM[(m, n)])
    G = symmetry_perms(m, n)
    inv = all(((apply_sym(mk, p, c, E) in fold) == (mk in fold)) for mk in masks for p, c in G)
    check(inv, f'{m}x{n}: invariant under {len(G)} group elements')

print('\n== 8. cross-check against the earlier z3 probe (probe_z3.py)')
for m, n, nf_expect in [(2, 4, 0), (2, 5, 8), (3, 3, 4)]:
    out = subprocess.run([sys.executable, 'probe_z3.py', str(m), str(n)], capture_output=True, text=True).stdout
    line = out.splitlines()[0]
    nf_z3 = int(line.split('nonfoldable ')[1].split(',')[0])
    masks, E = maekawa_masks(m, n)
    F = Folder(m, n)
    nf = sum(not F.foldable(mk) for mk in masks)
    check(nf == nf_z3 == nf_expect, f'{m}x{n}: z3 probe non-foldable {nf_z3}, SAT {nf}  [{line}]')

print('\nALL PASS' if OK else '\nSOME CHECKS FAILED')
