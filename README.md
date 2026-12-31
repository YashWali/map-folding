# Maps that never fold flat: code, proofs and results

This goes with the paper "Maps that never fold flat: a family for every even width, and counts for small maps" by Yash Wali.
Paper: https://doi.org/10.5281/zenodo.25830750

A map here is a grid of squares with every crease marked mountain or valley. The code decides whether a marked map folds flat,
counts the ones that do, and checks each answer. The Lean files prove that the family in the paper never folds and that every
smaller rectangle cut from it does.

## What is here

- `lean/`: the Lean 4 proofs. Theorem 1 of the paper is `W_minimal` in `lean/MapFold/Main.lean`. The hand proof for every even
  width is `lean/MapFold/ShortProof.lean`. The 2-row counts are `A403307_terms` in `lean/MapFold/TwoRowMain.lean`.
- `mapfold.py`: the folding rules, the solver encoding, and the separate checker for stacking orders.
- `certify.py`: makes the counts in Table 1 and checks every one.
- `census.py`: the first count, which `certify.py` is compared with.
- `validate.py`: tests the encoding against a brute force search and four known OEIS sequences.
- `brute_force.py`: a separate brute force for the smallest maps. It shares no code with the rest.
- `checks/short_proof_check.py`: checks each step of the hand proof by listing every order, for widths 4 to 20.
- `results/`: the output of `certify.py` for each map size. `..._nonfold.json` lists the patterns that don't fold.

## Run it

Python 3.11 with `pip install -r requirements.txt`, and [drat-trim](https://github.com/marijnheule/drat-trim) built from source.

    python certify.py path/to/drat-trim 2x1 2x2 2x3 2x4 2x5 2x6 3x1 3x2 3x3 3x4
    python brute_force.py
    python checks/short_proof_check.py .

Give the sizes smallest first, because each size uses the smaller ones. These take under a minute. The biggest size, 2x11, took 50
minutes. `certify.py` deletes each solver proof once drat-trim has accepted it. Add `--keep` after the drat-trim path to keep them.

For the Lean proofs, install [elan](https://github.com/leanprover/elan), then:

    cd lean
    lake build

It uses Lean 4.36.0 and no other libraries. The full build takes a while. The 2 x 11 count alone took about 12
minutes.

## Notes

- A pattern is stored as a number. Bit k is 1 if crease k is a mountain. The order of the creases is in `mapfold.py`.
- `W_minimal` is checked by the Lean kernel alone. The 2-row counts use `native_decide`, so they also trust the Lean compiler.
- Some Lean comments mention `PROOF.txt`. Those are working notes and are not included. The Lean files don't need them.
