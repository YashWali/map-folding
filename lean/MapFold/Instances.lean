/-
MapFold: small instances by route (b) (LRAT certificates checked by Lean's verified checker) and by
the executable order checker. Certificates in `certs/` were produced from the Lean-generated CNF
(`flatCNF`, written with `Std.Sat.CNF.dimacs`) by CaDiCaL 1.9.5 (pysat) and `drat-trim -L`.
-/
import MapFold.Cnf
import MapFold.Family

namespace MapFold

/-- The 3 x 3 obstruction does not fold. -/
theorem obs33_not_foldable : ¬ Foldable 3 3 obs33 :=
  not_foldable_of_cert (include_str "../certs/obs33.lrat") (by native_decide)

/-- Theorem 5.1 for n = 4. -/
theorem W4_not_foldable : ¬ Foldable 3 4 (W 4) :=
  not_foldable_of_cert (include_str "../certs/W4.lrat") (by native_decide)

/-- Theorem 5.1 for n = 6. -/
theorem W6_not_foldable : ¬ Foldable 3 6 (W 6) :=
  not_foldable_of_cert (include_str "../certs/W6.lrat") (by native_decide)

end MapFold
