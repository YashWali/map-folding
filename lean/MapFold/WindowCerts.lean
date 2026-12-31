/-
MapFold: certified complete enumerations of the flat states of the window maps used in the window
induction for W_n (PROOF.txt Section 4 with K = 3, w0 = 6): the two periodic 3 x 4 windows, the end
window, and the prefix Q_6. Certificates: `certs/s*.lrat` (route (b)).
-/
import MapFold.Cnf
import MapFold.Family
import MapFold.WindowStates

namespace MapFold

/-- Periodic window starting in an odd column (columns 1..4 of W_20). -/
theorem statesG1_complete {p : Heights} (hp : IsFlatState 3 4 ((W 20).restrict 0 1) p) :
    ∃ σ ∈ statesG1, wellFormed 3 4 σ = true ∧ Increasing p σ :=
  states_complete_of_cert (include_str "../certs/sG1.lrat") (by native_decide) hp

/-- Periodic window starting in an even column (columns 2..5 of W_20). -/
theorem statesG2_complete {p : Heights} (hp : IsFlatState 3 4 ((W 20).restrict 0 2) p) :
    ∃ σ ∈ statesG2, wellFormed 3 4 σ = true ∧ Increasing p σ :=
  states_complete_of_cert (include_str "../certs/sG2.lrat") (by native_decide) hp

/-- End window (columns n-4..n-1 of W_n, here n = 20). -/
theorem statesGend_complete {p : Heights} (hp : IsFlatState 3 4 ((W 20).restrict 0 16) p) :
    ∃ σ ∈ statesGend, wellFormed 3 4 σ = true ∧ Increasing p σ :=
  states_complete_of_cert (include_str "../certs/sGend.lrat") (by native_decide) hp

/-- The prefix Q_6 (columns 0..5) has exactly the 4 listed flat states. -/
theorem statesQ6_complete {p : Heights} (hp : IsFlatState 3 6 ((W 20).restrict 0 0) p) :
    ∃ σ ∈ statesQ6, wellFormed 3 6 σ = true ∧ Increasing p σ :=
  states_complete_of_cert (include_str "../certs/sQ6.lrat") (by native_decide) hp

end MapFold
