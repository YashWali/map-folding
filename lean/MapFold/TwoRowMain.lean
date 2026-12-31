/-
MapFold phase 3: the Lean-verified terms of OEIS A403307 (2 x n map, flat-foldable mountain-valley
assignments), n = 0..11. Method and statement: TwoRow.lean; one `native_decide` per n (TwoRowSmall.lean,
TwoRow9/10/11.lean).
-/
import MapFold.TwoRow11

namespace MapFold
namespace TwoRow

/-- The mask encoding is a bijection between masks `k < 2 ^ (3n - 2)` and assignments of the 2 x n map:
`bitIdx n` sends the list `creases 2 n` (no repeats, exactly the creases of the map, `mem_creases`)
onto `0, 1, ..., 3n - 3` in this order. Checked by the kernel for the sizes used here. -/
theorem bitIdx_perm : ∀ n, n < 12 → bitIdxPerm n = true := by decide

/-- A403307(n) for n = 0..11: the number of mountain-valley assignments of the 2 x n map that fold flat. -/
theorem A403307_terms :
    [foldCount 0, foldCount 1, foldCount 2, foldCount 3, foldCount 4, foldCount 5, foldCount 6,
      foldCount 7, foldCount 8, foldCount 9, foldCount 10, foldCount 11] =
    [1, 2, 8, 32, 128, 504, 1964, 7560, 28832, 109032, 409456, 1528428] := by
  rw [tworow0.2.1, tworow1.2.1, tworow2.2.1, tworow3.2.1, tworow4.2.1, tworow5.2.1, tworow6.2.1, tworow7.2.1,
    tworow8.2.1, tworow9.2.1, tworow10.2.1, tworow11.2.1]

/-- The Maekawa-valid assignments of the 2 x n map that do not fold, n = 0..11 (OEIS A403307,
second %F line: 8, 84, 632, 3936, 22040, 114832, 568724 for n = 5..11). -/
theorem A403307_nonfoldable_terms :
    [nonFoldCount 0, nonFoldCount 1, nonFoldCount 2, nonFoldCount 3, nonFoldCount 4, nonFoldCount 5,
      nonFoldCount 6, nonFoldCount 7, nonFoldCount 8, nonFoldCount 9, nonFoldCount 10, nonFoldCount 11] =
    [0, 0, 0, 0, 0, 8, 84, 632, 3936, 22040, 114832, 568724] := by
  rw [tworow0.2.2, tworow1.2.2, tworow2.2.2, tworow3.2.2, tworow4.2.2, tworow5.2.2, tworow6.2.2,
    tworow7.2.2, tworow8.2.2, tworow9.2.2, tworow10.2.2, tworow11.2.2]

end TwoRow
end MapFold
