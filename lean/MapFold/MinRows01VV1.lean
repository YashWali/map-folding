/-
MapFold: PROOF.txt Lemma 6.1, sub-rectangle rows 0-1 (`hRows01`) of W_n: (TT) for pairs of vertical
creases whose first crease lies in row 1, for every even n >= 4 (see MinTac.lean).
-/
import MapFold.MinRows01VV0

namespace MapFold

set_option maxHeartbeats 1000000 in
theorem rows01_tt_VV1 (n : Nat) (hn : 4 ≤ n) (he : n % 2 = 0) (r c r' c' : Nat) (hr : r = 1)
    (hk : Crease.Valid 2 n (.V r c)) (hl : Crease.Valid 2 n (.V r' c'))
    (hs : c % 2 = c' % 2) :
    NoCross (hRows01 n) (.V r c) (.V r' c') := by
  simp only [Crease.Valid] at hk hl
  case_tac hRows01

end MapFold
