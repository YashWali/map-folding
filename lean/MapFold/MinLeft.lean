/-
MapFold: PROOF.txt Lemma 6.1, sub-rectangle columns 1..n-1 (`hLeft`) of W_n: injectivity, (MV) and (TT) for
horizontal creases, for every even n >= 4 (see MinTac.lean). (TT) for vertical creases: MinLeftVV*.lean.
-/
import MapFold.MinRightVV2

namespace MapFold

set_option maxHeartbeats 1000000 in
theorem left_inj (n : Nat) (hn : 4 ≤ n) (he : n % 2 = 0) :
    ∀ f ∈ faces 3 (n - 1), ∀ g ∈ faces 3 (n - 1), hLeft n f = hLeft n g → f = g := by
  intro f hf g hg h
  rw [mem_faces] at hf hg
  obtain ⟨r, c⟩ := f; obtain ⟨r', c'⟩ := g
  dsimp only at hf hg
  case_tac hLeft

set_option maxHeartbeats 1000000 in
theorem left_mv_H (n : Nat) (hn : 4 ≤ n) (he : n % 2 = 0) (r c : Nat)
    (hk : Crease.Valid 3 (n - 1) (.H r c)) : MVOk ((W n).restrict 0 1) (hLeft n) (.H r c) := by
  simp only [Crease.Valid] at hk
  mv_tac hLeft

set_option maxHeartbeats 1000000 in
theorem left_mv_V (n : Nat) (hn : 4 ≤ n) (he : n % 2 = 0) (r c : Nat)
    (hk : Crease.Valid 3 (n - 1) (.V r c)) : MVOk ((W n).restrict 0 1) (hLeft n) (.V r c) := by
  simp only [Crease.Valid] at hk
  mv_tac hLeft

set_option maxHeartbeats 1000000 in
theorem left_tt_HH (n : Nat) (hn : 4 ≤ n) (he : n % 2 = 0) (r c r' c' : Nat)
    (hk : Crease.Valid 3 (n - 1) (.H r c)) (hl : Crease.Valid 3 (n - 1) (.H r' c'))
    (hs : r % 2 = r' % 2) :
    NoCross (hLeft n) (.H r c) (.H r' c') := by
  simp only [Crease.Valid] at hk hl
  case_tac hLeft

end MapFold
