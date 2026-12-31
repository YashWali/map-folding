"""Certifies the counts: every pattern that folds and every pattern that does not.

Usage: python certify.py <drat-trim> [--keep] 2x1 2x2 ... 3x7 4x5   -> out/cert/<size>.json + one summary line per size
  --keep: keep every CNF and DRAT proof of a non-foldable representative in out/cert/proofs/<m>x<n>_<mask>.{cnf,drat}
          (by default they are deleted after drat-trim accepts them; the proofs for all sizes up to 2x11 take many GB).
          To check one representative again without keeping everything, rerun the size with --keep, or regenerate
          the CNF with mapfold.Folder(m, n).cnf_for(mask) and any DRAT-producing solver.

For each size m x n (sizes must be given in increasing order so that smaller sizes are certified first):
  1. enumerate all 2^(mn-1) Maekawa-valid patterns; orbit representatives under (D2|D4) x complement;
  2. every orbit representative:
       foldable     -> SAT model decoded to a face order, re-checked by mapfold.check_order (independent
                       laminar-interval checker, also checks the induced M/V equals the pattern);
       non-foldable -> fresh CaDiCaL run on the plain CNF (base clauses + unit clauses for the pattern) with a DRAT
                       proof, verified by drat-trim;
  3. orbit counts expanded to raw counts and cross-checked (i) against the census JSON (out/census_<size>.json, if
     present) and (ii) against an independent raw pass that SAT-solves every one of the 2^(mn-1) patterns (no
     symmetry reduction);
  4. minimality of every non-foldable orbit representative:
       minimal      -> each maximal proper sub-rectangle with >= 2 rows and columns gets a checked order
                       (1-row/1-column strips always fold: Arkin et al. Thm, unit strips);
       not minimal  -> some maximal proper sub-rectangle is non-foldable: its canonical form must be in the set of
                       certified non-foldable representatives of the smaller size (certified earlier in this run, or
                       loaded from out/cert/<size>_nonfold.json of an earlier run of this script).
"""
import json
import os
import subprocess
import sys
import tempfile
import time
import resource

from pysat.solvers import Solver

from census import canon_reps
from mapfold import Folder, check_order, maekawa_masks, sub_mask, symmetry_perms, apply_sym, creases

DRAT = sys.argv[1]
KEEP = '--keep' in sys.argv[2:]
SIZES = [a for a in sys.argv[2:] if a != '--keep']
os.makedirs('out/cert', exist_ok=True)
if KEEP:
    TMP = 'out/cert/proofs'
    os.makedirs(TMP, exist_ok=True)
else:
    TMP = tempfile.mkdtemp(prefix='cert_', dir='out/cert')
NONFOLD = {}   # (m,n) -> set of certified non-foldable canonical masks
FOLD_OK = {}   # (m,n) -> set of canonical masks certified foldable
GROUPS = {}


def group(m, n):
    if (m, n) not in GROUPS:
        GROUPS[(m, n)] = (symmetry_perms(m, n), len(creases(m, n)))
    return GROUPS[(m, n)]


def canon(m, n, mask):
    G, E = group(m, n)
    return min(apply_sym(mask, p, c, E) for p, c in G)


def load_prev(m, n):
    p = f'out/cert/{m}x{n}_nonfold.json'
    if (m, n) not in NONFOLD and os.path.exists(p):
        d = json.load(open(p))
        NONFOLD[(m, n)] = set(d['nonfold'])
        FOLD_OK[(m, n)] = None  # foldable side handled by fresh checked orders below
    return NONFOLD.get((m, n))


def drat_verify(F, mask, tag):
    cnf = os.path.join(TMP, tag + '.cnf')
    prf = os.path.join(TMP, tag + '.drat')
    cls = F.cnf_for(mask)
    with open(cnf, 'w') as fh:
        fh.write(f'p cnf {F.nvars} {len(cls)}\n')
        fh.write(''.join(' '.join(map(str, c)) + ' 0\n' for c in cls))
    with Solver(name='cadical195', bootstrap_with=cls, with_proof=True) as s:
        sat = s.solve()
        if sat:
            return False
        proof = s.get_proof()
    with open(prf, 'w') as fh:
        fh.write('\n'.join(proof) + '\n')
    r = subprocess.run([DRAT, cnf, prf], capture_output=True, text=True)
    ok = 's VERIFIED' in r.stdout
    if not KEEP:
        os.remove(cnf)
        os.remove(prf)
    return ok


SUBF = {}


def transpose(h, w, mask):
    Ct = creases(w, h)
    key = {frozenset(((a // h, a % h), (b // h, b % h))): k for k, (_, _, _, a, b, _) in enumerate(Ct)}
    out = 0
    for k, (_, _, _, a, b, _) in enumerate(creases(h, w)):
        if (mask >> k) & 1:
            out |= 1 << key[frozenset(((a % w, a // w), (b % w, b // w)))]
    return out


def checked_order(h, w, mask):
    """True iff SAT finds an order for the h x w pattern and the independent checker accepts it."""
    if h == 1 or w == 1:
        return True
    if (h, w) not in SUBF:
        SUBF[(h, w)] = Folder(h, w)
    F = SUBF[(h, w)]
    if not F.foldable(mask):
        return False
    return check_order(h, w, F.order(), mask)[0]


def run(m, n):
    t0 = time.time()
    masks, E = maekawa_masks(m, n)
    assert len(masks) == 1 << (m * n - 1)
    G, _ = group(m, n)
    reps, orbit = canon_reps(masks, E, G)
    assert sum(orbit) == len(masks)
    F = Folder(m, n)
    t1 = time.time()
    fold_reps = nonfold_reps = 0
    fold_raw = nonfold_raw = 0
    bad = []
    nonfold = []
    for i, (mk, o) in enumerate(zip(reps, orbit)):
        if F.foldable(mk):
            if check_order(m, n, F.order(), mk)[0]:
                fold_reps += 1
                fold_raw += o
            else:
                bad.append(('order', mk))
        else:
            if drat_verify(F, mk, f'{m}x{n}_{mk}'):
                nonfold_reps += 1
                nonfold_raw += o
                nonfold.append((mk, o))
            else:
                bad.append(('drat', mk))
    t2 = time.time()
    # independent raw pass: every Maekawa-valid pattern, no symmetry
    raw_fold = sum(1 for mk in masks if F.foldable(mk))
    t3 = time.time()
    NONFOLD[(m, n)] = set(mk for mk, _ in nonfold)
    # minimality
    min_reps = min_raw = 0
    min_list = []
    for mk, o in nonfold:
        subs = []
        if m > 2:
            subs += [(r0, 0, m - 1, n) for r0 in (0, 1)]
        if n > 2:
            subs += [(0, c0, m, n - 1) for c0 in (0, 1)]
        status = []
        for r0, c0, h, w in subs:
            sm = sub_mask(m, n, mk, r0, c0, h, w)
            if checked_order(h, w, sm):
                status.append('F')
            else:
                # must be a certified non-foldable pattern of the smaller size (up to symmetry)
                if h > w:  # transpose (face (r,c) -> (c,r); parity of r+c kept, so foldability is kept)
                    sm, h, w = transpose(h, w, sm), w, h
                prev = load_prev(h, w)
                if prev is None:
                    raise SystemExit(f'size {h}x{w} not certified before {m}x{n}')
                status.append('N' if canon(h, w, sm) in prev else '?')
        if '?' in status:
            bad.append(('sub', mk))
        elif all(s == 'F' for s in status):
            min_reps += 1
            min_raw += o
            min_list.append(mk)
    t4 = time.time()
    cen = None
    if os.path.exists(f'out/census_{m}x{n}.json'):
        cen = json.load(open(f'out/census_{m}x{n}.json'))
    res = dict(size=f'{m}x{n}', maekawa_valid=len(masks), orbits=len(reps),
               foldable_raw=fold_raw, foldable_orbits=fold_reps, nonfoldable_raw=nonfold_raw,
               nonfoldable_orbits=nonfold_reps, minimal_raw=min_raw, minimal_orbits=min_reps,
               raw_pass_foldable=raw_fold, failures=len(bad), failures_sample=bad[:10],
               census_match=(None if cen is None else (cen['foldable'] == fold_raw and cen['nonfoldable'] == nonfold_raw
                                                      and cen['minimal'] == min_raw
                                                      and cen['nonfoldable_orbits'] == nonfold_reps
                                                      and cen['minimal_orbits'] == min_reps)),
               raw_pass_match=(raw_fold == fold_raw),
               t_enum=round(t1 - t0, 1), t_certify=round(t2 - t1, 1), t_raw_pass=round(t3 - t2, 1),
               t_minimal=round(t4 - t3, 1),
               peak_rss_mb=round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 2 ** 20, 1))
    res['all_verified'] = (not bad) and res['raw_pass_match'] and res['census_match'] is not False \
        and fold_raw + nonfold_raw == len(masks)
    json.dump(res, open(f'out/cert/{m}x{n}.json', 'w'))
    json.dump(dict(nonfold=sorted(NONFOLD[(m, n)]), minimal=min_list), open(f'out/cert/{m}x{n}_nonfold.json', 'w'))
    print(json.dumps(res), flush=True)
    F.s.delete()


if __name__ == '__main__':
    for arg in SIZES:
        m, n = map(int, arg.split('x'))
        run(m, n)
    if not KEEP:
        os.rmdir(TMP)
