/-
MapFold: tactics and glue for the symbolic proofs of Lemma 6.1 (MinRight, MinLeft, MinRows01).
Each `IsFlatState` goal is split into small lemmas (injectivity, (MV) for horizontal / vertical
creases, (TT) for horizontal / vertical crease pairs, the latter per row of the first crease), and
each lemma is closed by case splits on the rows and the column parities followed by `omega`.
This keeps every Lean process under about 2 GB (one big tactic call per sub-rectangle exceeded 3 GB).
-/
import MapFold.Minimality

namespace MapFold

theorem par_cases (c : Nat) : ∃ j, c = 2 * j ∨ c = 2 * j + 1 := ⟨c / 2, by omega⟩

set_option hygiene false in
/-- Split rows `r`, `r'` into concrete values and columns `c`, `c'` by parity, then evaluate every
`if` that omega can decide, split the rest and close each branch by omega. -/
macro "case_tac" hp:ident : tactic => `(tactic| (
  obtain ⟨j, rfl | rfl⟩ := par_cases c <;> obtain ⟨j', rfl | rfl⟩ := par_cases c' <;>
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;>
  rcases (by omega : r' = 0 ∨ r' = 1 ∨ r' = 2) with rfl | rfl | rfl <;>
  (try (exfalso; omega)) <;>
  simp (disch := omega) only [$hp:ident, NoCross, Between, Crease.fst, Crease.snd, ite_eq_left,
    ite_eq_right, ↓reduceIte, Prod.mk.injEq, true_and, and_true, Nat.add_sub_cancel] at * <;>
  repeat' (first | omega | split at * )))

set_option hygiene false in
/-- The same for the (MV) condition of one crease (row `r`, column `c`) of the sub-rectangle with
top-left face (r0, c0) of W_n. -/
macro "mv_tac" hp:ident : tactic => `(tactic| (
  obtain ⟨j, rfl | rfl⟩ := par_cases c <;>
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;>
  (try (exfalso; omega)) <;>
  simp (disch := omega) only [$hp:ident, MVOk, Assignment.restrict, Crease.shift, W, Crease.upFace,
    Crease.downFace, Face.up, Crease.fst, Crease.snd, beq_iff_eq, Bool.or_eq_true, Bool.and_eq_true,
    ite_eq_left, ite_eq_right, ↓reduceIte, Prod.mk.injEq, true_and, and_true, Nat.add_zero, Nat.zero_add,
    Nat.add_sub_cancel] at * <;>
  repeat' (first | omega | (split at * <;> try simp only [Bool.false_eq_true, Bool.true_eq_false,
    beq_iff_eq, false_implies, imp_false, ↓reduceIte] at *))))

/-- Assemble a flat state from the per-crease-type lemmas. -/
theorem flat_of_parts {m w : Nat} {A : Assignment} {p : Heights}
    (hinj : ∀ f ∈ faces m w, ∀ g ∈ faces m w, p f = p g → f = g)
    (hmvH : ∀ r c, Crease.Valid m w (.H r c) → MVOk A p (.H r c))
    (hmvV : ∀ r c, Crease.Valid m w (.V r c) → MVOk A p (.V r c))
    (hHH : ∀ r c r' c', Crease.Valid m w (.H r c) → Crease.Valid m w (.H r' c') → r % 2 = r' % 2 →
      NoCross p (.H r c) (.H r' c'))
    (hVV : ∀ r c r' c', Crease.Valid m w (.V r c) → Crease.Valid m w (.V r' c') → c % 2 = c' % 2 →
      NoCross p (.V r c) (.V r' c')) :
    IsFlatState m w A p := by
  refine ⟨hinj, ?_, ?_⟩
  · intro k hk; rw [mem_creases] at hk
    cases k with
    | H r c => exact hmvH r c hk
    | V r c => exact hmvV r c hk
  · intro k hk l hl _ hs; rw [mem_creases] at hk hl
    cases k <;> cases l <;> simp only [Crease.SameSide] at hs
    · exact hHH _ _ _ _ hk hl hs
    · exact hVV _ _ _ _ hk hl hs

end MapFold
