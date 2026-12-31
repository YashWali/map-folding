/-
MapFold: PROOF.txt Lemma 6.1, sub-rectangle columns 1..n-1 (`hLeft`) of W_n: (TT) for pairs of vertical
creases whose first crease lies in row 2, for every even n >= 4 (see MinTac.lean).
-/
import MapFold.MinLeftVV1

namespace MapFold

set_option maxHeartbeats 1000000 in
theorem left_tt_VV2 (n : Nat) (hn : 4 ≤ n) (he : n % 2 = 0) (r c r' c' : Nat) (hr : r = 2)
    (hk : Crease.Valid 3 (n - 1) (.V r c)) (hl : Crease.Valid 3 (n - 1) (.V r' c'))
    (hs : c % 2 = c' % 2) :
    NoCross (hLeft n) (.V r c) (.V r' c') := by
  simp only [Crease.Valid] at hk hl
  case_tac hLeft

end MapFold
