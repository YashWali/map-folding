/-
MapFold: PROOF.txt Lemma 6.1, sub-rectangle rows 0-1 (`hRows01`) of W_n: injectivity, (MV) and (TT) for
horizontal creases, for every even n >= 4 (see MinTac.lean). (TT) for vertical creases: MinRows01VV*.lean.
-/
import MapFold.MinLeftVV2

namespace MapFold

set_option maxHeartbeats 1000000 in
theorem rows01_inj (n : Nat) (hn : 4 ≤ n) (he : n % 2 = 0) :
    ∀ f ∈ faces 2 n, ∀ g ∈ faces 2 n, hRows01 n f = hRows01 n g → f = g := by
  intro f hf g hg h
  rw [mem_faces] at hf hg
  obtain ⟨r, c⟩ := f; obtain ⟨r', c'⟩ := g
  dsimp only at hf hg
  case_tac hRows01

set_option maxHeartbeats 1000000 in
theorem rows01_mv_H (n : Nat) (hn : 4 ≤ n) (he : n % 2 = 0) (r c : Nat)
    (hk : Crease.Valid 2 n (.H r c)) : MVOk ((W n).restrict 0 0) (hRows01 n) (.H r c) := by
  simp only [Crease.Valid] at hk
  mv_tac hRows01

set_option maxHeartbeats 1000000 in
theorem rows01_mv_V (n : Nat) (hn : 4 ≤ n) (he : n % 2 = 0) (r c : Nat)
    (hk : Crease.Valid 2 n (.V r c)) : MVOk ((W n).restrict 0 0) (hRows01 n) (.V r c) := by
  simp only [Crease.Valid] at hk
  mv_tac hRows01

set_option maxHeartbeats 1000000 in
theorem rows01_tt_HH (n : Nat) (hn : 4 ≤ n) (he : n % 2 = 0) (r c r' c' : Nat)
    (hk : Crease.Valid 2 n (.H r c)) (hl : Crease.Valid 2 n (.H r' c'))
    (hs : r % 2 = r' % 2) :
    NoCross (hRows01 n) (.H r c) (.H r' c') := by
  simp only [Crease.Valid] at hk hl
  case_tac hRows01

end MapFold
