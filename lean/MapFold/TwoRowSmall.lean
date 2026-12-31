/-
MapFold phase 3: A403307(n) for small n (see TwoRow.lean for the statement and the method).
-/
import MapFold.TwoRow

namespace MapFold
namespace TwoRow

def D0 : Data :=
  parseData 0 (include_str "../certs/tworow/fold0.txt") (include_str "../certs/tworow/cert0.txt")

/-- A403307(0) = 1; 0 Maekawa-valid assignments of the 2 x 0 map do not fold; and
`clsWith 0 D0.foldSet` decides foldability of the 2 x 0 masks. -/
theorem tworow0 :
    Sound 0 (clsWith 0 D0.foldSet) ∧ foldCount 0 = 1 ∧ nonFoldCount 0 = 0 :=
  certify_sound (Dp := D0) (fun h => absurd h (by decide)) (by native_decide)

def D1 : Data :=
  parseData 1 (include_str "../certs/tworow/fold1.txt") (include_str "../certs/tworow/cert1.txt")

/-- A403307(1) = 2; 0 Maekawa-valid assignments of the 2 x 1 map do not fold; and
`clsWith 1 D1.foldSet` decides foldability of the 2 x 1 masks. -/
theorem tworow1 :
    Sound 1 (clsWith 1 D1.foldSet) ∧ foldCount 1 = 2 ∧ nonFoldCount 1 = 0 :=
  certify_sound (Dp := D0) (fun h => absurd h (by decide)) (by native_decide)

def D2 : Data :=
  parseData 2 (include_str "../certs/tworow/fold2.txt") (include_str "../certs/tworow/cert2.txt")

/-- A403307(2) = 8; 0 Maekawa-valid assignments of the 2 x 2 map do not fold; and
`clsWith 2 D2.foldSet` decides foldability of the 2 x 2 masks. -/
theorem tworow2 :
    Sound 2 (clsWith 2 D2.foldSet) ∧ foldCount 2 = 8 ∧ nonFoldCount 2 = 0 :=
  certify_sound (Dp := D1) (fun _ => tworow1.1) (by native_decide)

def D3 : Data :=
  parseData 3 (include_str "../certs/tworow/fold3.txt") (include_str "../certs/tworow/cert3.txt")

/-- A403307(3) = 32; 0 Maekawa-valid assignments of the 2 x 3 map do not fold; and
`clsWith 3 D3.foldSet` decides foldability of the 2 x 3 masks. -/
theorem tworow3 :
    Sound 3 (clsWith 3 D3.foldSet) ∧ foldCount 3 = 32 ∧ nonFoldCount 3 = 0 :=
  certify_sound (Dp := D2) (fun _ => tworow2.1) (by native_decide)

def D4 : Data :=
  parseData 4 (include_str "../certs/tworow/fold4.txt") (include_str "../certs/tworow/cert4.txt")

/-- A403307(4) = 128; 0 Maekawa-valid assignments of the 2 x 4 map do not fold; and
`clsWith 4 D4.foldSet` decides foldability of the 2 x 4 masks. -/
theorem tworow4 :
    Sound 4 (clsWith 4 D4.foldSet) ∧ foldCount 4 = 128 ∧ nonFoldCount 4 = 0 :=
  certify_sound (Dp := D3) (fun _ => tworow3.1) (by native_decide)

def D5 : Data :=
  parseData 5 (include_str "../certs/tworow/fold5.txt") (include_str "../certs/tworow/cert5.txt")

/-- A403307(5) = 504; 8 Maekawa-valid assignments of the 2 x 5 map do not fold; and
`clsWith 5 D5.foldSet` decides foldability of the 2 x 5 masks. -/
theorem tworow5 :
    Sound 5 (clsWith 5 D5.foldSet) ∧ foldCount 5 = 504 ∧ nonFoldCount 5 = 8 :=
  certify_sound (Dp := D4) (fun _ => tworow4.1) (by native_decide)

def D6 : Data :=
  parseData 6 (include_str "../certs/tworow/fold6.txt") (include_str "../certs/tworow/cert6.txt")

/-- A403307(6) = 1964; 84 Maekawa-valid assignments of the 2 x 6 map do not fold; and
`clsWith 6 D6.foldSet` decides foldability of the 2 x 6 masks. -/
theorem tworow6 :
    Sound 6 (clsWith 6 D6.foldSet) ∧ foldCount 6 = 1964 ∧ nonFoldCount 6 = 84 :=
  certify_sound (Dp := D5) (fun _ => tworow5.1) (by native_decide)

def D7 : Data :=
  parseData 7 (include_str "../certs/tworow/fold7.txt") (include_str "../certs/tworow/cert7.txt")

/-- A403307(7) = 7560; 632 Maekawa-valid assignments of the 2 x 7 map do not fold; and
`clsWith 7 D7.foldSet` decides foldability of the 2 x 7 masks. -/
theorem tworow7 :
    Sound 7 (clsWith 7 D7.foldSet) ∧ foldCount 7 = 7560 ∧ nonFoldCount 7 = 632 :=
  certify_sound (Dp := D6) (fun _ => tworow6.1) (by native_decide)

def D8 : Data :=
  parseData 8 (include_str "../certs/tworow/fold8.txt") (include_str "../certs/tworow/cert8.txt")

/-- A403307(8) = 28832; 3936 Maekawa-valid assignments of the 2 x 8 map do not fold; and
`clsWith 8 D8.foldSet` decides foldability of the 2 x 8 masks. -/
theorem tworow8 :
    Sound 8 (clsWith 8 D8.foldSet) ∧ foldCount 8 = 28832 ∧ nonFoldCount 8 = 3936 :=
  certify_sound (Dp := D7) (fun _ => tworow7.1) (by native_decide)

end TwoRow
end MapFold
