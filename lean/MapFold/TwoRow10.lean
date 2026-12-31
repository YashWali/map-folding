/-
MapFold phase 3: A403307(10) (see TwoRow.lean for the statement and the method).
-/
import MapFold.TwoRow9

namespace MapFold
namespace TwoRow

def D10 : Data :=
  parseData 10 (include_str "../certs/tworow/fold10.txt") (include_str "../certs/tworow/cert10.txt")

/-- A403307(10) = 409456; 114832 Maekawa-valid assignments of the 2 x 10 map do not fold; and
`clsWith 10 D10.foldSet` decides foldability of the 2 x 10 masks. -/
theorem tworow10 :
    Sound 10 (clsWith 10 D10.foldSet) ∧ foldCount 10 = 409456 ∧ nonFoldCount 10 = 114832 :=
  certify_sound (Dp := D9) (fun _ => tworow9.1) (by native_decide)

end TwoRow
end MapFold
