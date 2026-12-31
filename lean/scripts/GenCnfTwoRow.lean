/-
Writes the DIMACS of `flatCNF 2 n (decode n k)` for k = 0 (base, used by gen_tworow.py, which replaces
the trailing M/V unit clauses) and for k = 12345 mod 2^(3n-2) (a cross-check of that replacement), n = 1..12.
Run from lean/:  lake env lean scripts/GenCnfTwoRow.lean
-/
import MapFold.TwoRow
open MapFold MapFold.TwoRow

#eval do
  IO.FS.createDirAll ".lake/cnf"
  for n in [1:13] do
    IO.FS.writeFile s!".lake/cnf/tworow_base_{n}.cnf" (flatCNF 2 n (decode n 0)).dimacs
    let k := 12345 % 2 ^ E n
    IO.FS.writeFile s!".lake/cnf/tworow_check_{n}_{k}.cnf" (flatCNF 2 n (decode n k)).dimacs
