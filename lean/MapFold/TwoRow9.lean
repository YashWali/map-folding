/-
MapFold phase 3: A403307(9) (see TwoRow.lean for the statement and the method).
-/
import MapFold.TwoRowSmall

namespace MapFold
namespace TwoRow

def D9 : Data :=
  parseData 9 (include_str "../certs/tworow/fold9.txt") (include_str "../certs/tworow/cert9.txt")

/-- A403307(9) = 109032; 22040 Maekawa-valid assignments of the 2 x 9 map do not fold; and
`clsWith 9 D9.foldSet` decides foldability of the 2 x 9 masks. -/
theorem tworow9 :
    Sound 9 (clsWith 9 D9.foldSet) ∧ foldCount 9 = 109032 ∧ nonFoldCount 9 = 22040 :=
  certify_sound (Dp := D8) (fun _ => tworow8.1) (by native_decide)

end TwoRow
end MapFold
