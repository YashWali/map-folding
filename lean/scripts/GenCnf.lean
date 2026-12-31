/-
Writes the DIMACS files of every CNF that has a certificate in certs/ into .lake/cnf/.
Run from lean/:  lake env lean scripts/GenCnf.lean
(WindowStates.lean must exist for the s* files; regenerate it with scripts/enum_states.py from the
G*.cnf / Q6.cnf files written here.)
-/
import MapFold.Cnf
import MapFold.Family
import MapFold.WindowStates
open MapFold

def out (name : String) (c : Std.Sat.CNF Nat) : IO Unit := do
  IO.FS.createDirAll ".lake/cnf"
  IO.FS.writeFile s!".lake/cnf/{name}.cnf" c.dimacs

#eval do
  out "obs33" (flatCNF 3 3 obs33)
  out "W4" (flatCNF 3 4 (W 4))
  out "W6" (flatCNF 3 6 (W 6))
  out "G1" (flatCNF 3 4 ((W 20).restrict 0 1))
  out "G2" (flatCNF 3 4 ((W 20).restrict 0 2))
  out "Gend" (flatCNF 3 4 ((W 20).restrict 0 16))
  out "Q6" (flatCNF 3 6 ((W 20).restrict 0 0))
  out "sG1" (statesCNF 3 4 ((W 20).restrict 0 1) statesG1)
  out "sG2" (statesCNF 3 4 ((W 20).restrict 0 2) statesG2)
  out "sGend" (statesCNF 3 4 ((W 20).restrict 0 16) statesGend)
  out "sQ6" (statesCNF 3 6 ((W 20).restrict 0 0) statesQ6)
