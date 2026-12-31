/-
MapFold phase 3: A403307(11) (see TwoRow.lean for the statement and the method).
-/
import MapFold.TwoRow10

namespace MapFold
namespace TwoRow

def D11 : Data :=
  parseData 11 (include_str "../certs/tworow/fold11.txt") (include_str "../certs/tworow/cert11.txt")

/-- A403307(11) = 1528428; 568724 Maekawa-valid assignments of the 2 x 11 map do not fold; and
`clsWith 11 D11.foldSet` decides foldability of the 2 x 11 masks. -/
theorem tworow11 :
    Sound 11 (clsWith 11 D11.foldSet) ∧ foldCount 11 = 1528428 ∧ nonFoldCount 11 = 568724 :=
  certify_sound (Dp := D10) (fun _ => tworow10.1) (by native_decide)

end TwoRow
end MapFold
