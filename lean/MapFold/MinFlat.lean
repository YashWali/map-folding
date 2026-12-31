/-
MapFold: PROOF.txt Lemma 6.1 for the sub-rectangles columns 0..n-2, columns 1..n-1 and rows 0-1,
assembled from the small lemmas of MinRight*.lean, MinLeft*.lean, MinRows01*.lean (one Lean process
per file keeps the memory footprint low). These files import each other in a chain
(MinTac <- MinRight <- MinRightVV0 <- ... <- MinRows01VV1 <- MinFlat) only to make Lake build them one
after the other: Lake has no -j option, and in parallel they would stack their memory.
-/
import MapFold.MinRows01VV1

namespace MapFold

theorem right_flat (n : Nat) (hn : 4 ≤ n) (he : n % 2 = 0) :
    IsFlatState 3 (n - 1) ((W n).restrict 0 0) (hRight n) := by
  refine flat_of_parts (right_inj n hn he) (right_mv_H n hn he) (right_mv_V n hn he)
    (right_tt_HH n hn he) ?_
  intro r c r' c' hk hl hs
  have hr : r < 3 := hk.1
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
  · exact right_tt_VV0 n hn he _ c r' c' rfl hk hl hs
  · exact right_tt_VV1 n hn he _ c r' c' rfl hk hl hs
  · exact right_tt_VV2 n hn he _ c r' c' rfl hk hl hs

theorem left_flat (n : Nat) (hn : 4 ≤ n) (he : n % 2 = 0) :
    IsFlatState 3 (n - 1) ((W n).restrict 0 1) (hLeft n) := by
  refine flat_of_parts (left_inj n hn he) (left_mv_H n hn he) (left_mv_V n hn he)
    (left_tt_HH n hn he) ?_
  intro r c r' c' hk hl hs
  have hr : r < 3 := hk.1
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
  · exact left_tt_VV0 n hn he _ c r' c' rfl hk hl hs
  · exact left_tt_VV1 n hn he _ c r' c' rfl hk hl hs
  · exact left_tt_VV2 n hn he _ c r' c' rfl hk hl hs

theorem rows01_flat (n : Nat) (hn : 4 ≤ n) (he : n % 2 = 0) :
    IsFlatState 2 n ((W n).restrict 0 0) (hRows01 n) := by
  refine flat_of_parts (rows01_inj n hn he) (rows01_mv_H n hn he) (rows01_mv_V n hn he)
    (rows01_tt_HH n hn he) ?_
  intro r c r' c' hk hl hs
  have hr : r < 2 := hk.1
  rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
  · exact rows01_tt_VV0 n hn he _ c r' c' rfl hk hl hs
  · exact rows01_tt_VV1 n hn he _ c r' c' rfl hk hl hs

end MapFold
