/-
MapFold: the main statements of PROOF.txt in Lean (see LEAN_NOTES.txt for the line-by-line
correspondence, the trust statement and how to rebuild). Everything is proved, no `sorry`:
* Lemma 2.1 (restriction) and Lemma 2.2 (symmetry): Symmetry.lean.
* W_n is Maekawa-valid: `W_maekawa`.
* Theorem 5.1 (W_n never folds): `theorem_5_1_short` (ShortProof.lean), a direct proof for every even n >= 4 that the
  kernel checks alone. `W_minimal` and `corollary_7_1` use this one. An older second proof, `theorem_5_1`, is kept:
  n = 4, 6 by LRAT certificates (Instances.lean), n >= 8 by window induction (Window.lean, WindowCerts.lean).
* Lemma 6.1 (explicit flat states of the four maximal proper sub-rectangles), symbolic for all even
  n >= 4: Minimality.lean (rows 1-2) and MinFlat.lean (the other three). Lemma 6.2 is not needed.
* Theorem 6.3, W_n minimal, Corollary 7.1: below.
`#print axioms` for `W_minimal` and `corollary_7_1`: propext, Classical.choice, Quot.sound. Only the older `theorem_5_1`
also has six `native_decide` axioms, one for each certificate check.
-/
import MapFold.Symmetry
import MapFold.Family
import MapFold.Instances
import MapFold.Minimality
import MapFold.MinFlat
import MapFold.Window
import MapFold.ShortProof

namespace MapFold

/-- PROOF.txt Lemma 2.1 (restriction), proved in `IsFlatState.restrict`. -/
theorem lemma_2_1 {m n : Nat} {A : Assignment} {p : Heights} (hp : IsFlatState m n A p)
    {r0 c0 h w : Nat} (hs : IsSubRect m n r0 c0 h w) :
    IsFlatState h w (A.restrict r0 c0)
      (p.pull (fun f => (f.1 + r0, f.2 + c0)) (decide ((r0 + c0) % 2 = 1))) :=
  hp.restrict hs

/-- PROOF.txt Lemma 2.2 (symmetry): complement, the two mirror images, transposition. -/
theorem lemma_2_2 {m n : Nat} {A : Assignment} :
    (Foldable m n A.compl ↔ Foldable m n A) ∧
    (Foldable m n (fun k => A (colFlipC n k)) ↔ Foldable m n A) ∧
    (Foldable m n (fun k => A (rowFlipC m k)) ↔ Foldable m n A) ∧
    (Foldable n m (fun k => A (transposeC k)) ↔ Foldable m n A) :=
  ⟨foldable_compl_iff, foldable_colFlip_iff, foldable_rowFlip_iff, foldable_transpose_iff⟩

/-- W_n is Maekawa-valid (PROOF.txt Definition 5.0, last sentence). -/
theorem W_maekawa (n : Nat) (hn : 4 ≤ n) (he : n % 2 = 0) : MaekawaValid 3 n (W n) := by
  intro r hr1 hr3 c hc1 hcn
  have hr : r = 1 ∨ r = 2 := by omega
  rcases hr with rfl | rfl <;>
  · simp only [W]
    by_cases h1 : c = 1
    · subst h1
      have : (1 == n - 1) = false := by simp; omega
      simp [this]
    · by_cases h2 : c = n - 1
      · subst h2
        have e1 : (n - 1 - 1 == n - 1) = false := by simp; omega
        have e2 : (n - 1 - 1 == 0) = false := by simp; omega
        have e3 : (n - 1 == 1) = false := by simp; omega
        have e4 : (n - 1 - 1) % 2 = 0 := by omega
        simp [e1, e2, e3, e4]
      · have e1 : (c - 1 == n - 1) = false := by simp; omega
        have e2 : (c == n - 1) = false := by simp; omega
        have e3 : (c == 1) = false := by simp; omega
        have e4 : (c == 0) = false := by simp; omega
        by_cases h3 : c = 2
        · subst h3; simp [e1, e2, e3, e4]
        · have e5 : (c - 1 == 0) = false := by simp; omega
          rcases Nat.mod_two_eq_zero_or_one c with h4 | h4
          · have h5 : (c - 1) % 2 = 1 := by omega
            simp [e1, e2, e3, e4, e5, h4, h5]
          · have h5 : (c - 1) % 2 = 0 := by omega
            simp [e1, e2, e3, e4, e5, h4, h5]

/-- PROOF.txt Theorem 5.1: for every even n >= 4, W_n is not flat-foldable.
n = 4, 6 by LRAT certificates (`W4_not_foldable`, `W6_not_foldable`), n >= 8 by the window
induction of Section 4 (`W_not_foldable_ge8`, Window.lean). -/
theorem theorem_5_1 (n : Nat) (hn : 4 ≤ n) (he : n % 2 = 0) : ¬ Foldable 3 n (W n) := by
  rcases (by omega : n = 4 ∨ n = 6 ∨ 8 ≤ n) with rfl | rfl | h8
  · exact W4_not_foldable
  · exact W6_not_foldable
  · exact W_not_foldable_ge8 n h8 he

theorem Crease.shift_shift (k : Crease) (r c R C : Nat) :
    (k.shift r c).shift R C = k.shift (R + r) (C + c) := by
  cases k <;> simp only [Crease.shift, Crease.H.injEq, Crease.V.injEq] <;> omega

/-- A sub-rectangle of a foldable sub-rectangle folds (Lemma 2.1 applied twice). -/
theorem Foldable.restrict_restrict {m n : Nat} {A : Assignment} {R C : Nat}
    (hA : Foldable m n (A.restrict R C)) {r c h w : Nat} (hs : IsSubRect m n r c h w) :
    Foldable h w (A.restrict (R + r) (C + c)) :=
  (hA.restrict hs).congr fun k _ => by
    simp only [Assignment.restrict, Crease.shift_shift]

/-- PROOF.txt Theorem 6.3: for every even n >= 4, every proper sub-rectangle of W_n is
flat-foldable. Via the four maximal proper sub-rectangles (Minimality.lean) and Lemma 2.1. -/
theorem theorem_6_3 (n : Nat) (hn : 4 ≤ n) (he : n % 2 = 0) :
    ∀ r0 c0 h w, IsProperSubRect 3 n r0 c0 h w → Foldable h w ((W n).restrict r0 c0) := by
  rintro r0 c0 h w ⟨⟨hs1, hs2⟩, hp | hp⟩
  · by_cases hr : r0 = 0
    · subst hr
      have := Foldable.restrict_restrict (⟨_, rows01_flat n hn he⟩ : Foldable 2 n ((W n).restrict 0 0))
        (r := 0) (c := c0) (h := h) (w := w) ⟨by omega, by omega⟩
      simpa using this
    · have := Foldable.restrict_restrict (⟨_, rows12_flat n hn he⟩ : Foldable 2 n ((W n).restrict 1 0))
        (r := r0 - 1) (c := c0) (h := h) (w := w) ⟨by omega, by omega⟩
      rwa [show 1 + (r0 - 1) = r0 by omega, Nat.zero_add] at this
  · by_cases hc : c0 = 0
    · subst hc
      have := Foldable.restrict_restrict (⟨_, right_flat n hn he⟩ : Foldable 3 (n - 1) ((W n).restrict 0 0))
        (r := r0) (c := 0) (h := h) (w := w) ⟨by omega, by omega⟩
      simpa using this
    · have := Foldable.restrict_restrict (⟨_, left_flat n hn he⟩ : Foldable 3 (n - 1) ((W n).restrict 0 1))
        (r := r0) (c := c0 - 1) (h := h) (w := w) ⟨by omega, by omega⟩
      rwa [show 1 + (c0 - 1) = c0 by omega, Nat.zero_add] at this

/-- PROOF.txt Theorem 6.3, second sentence: W_n is a minimal obstruction for every even n >= 4. -/
theorem W_minimal (n : Nat) (hn : 4 ≤ n) (he : n % 2 = 0) : MinimalObstruction 3 n (W n) :=
  ⟨W_maekawa n hn he, theorem_5_1_short n hn he, theorem_6_3 n hn he⟩

/-- PROOF.txt Corollary 7.1.
(1) infinitely many minimal obstructions of height 3, of unbounded width;
(2) none of them contains a non-foldable 2-row sub-map;
(3) there is no bound B such that every Maekawa-valid non-foldable 3-row assignment has a
    non-foldable sub-rectangle (of any height, so 1-, 2- and 3-row windows are all allowed) of
    width <= B. -/
theorem corollary_7_1 :
    (∀ N, ∃ n, N ≤ n ∧ MinimalObstruction 3 n (W n)) ∧
    (∀ n, 4 ≤ n → n % 2 = 0 → ∀ r0 c0 w, IsSubRect 3 n r0 c0 2 w →
      Foldable 2 w ((W n).restrict r0 c0)) ∧
    ¬ ∃ B, ∀ n A, MaekawaValid 3 n A → ¬ Foldable 3 n A →
      ∃ r0 c0 h w, IsSubRect 3 n r0 c0 h w ∧ w ≤ B ∧ ¬ Foldable h w (A.restrict r0 c0) := by
  refine ⟨fun N => ⟨2 * N + 4, by omega, W_minimal _ (by omega) (by omega)⟩, ?_, ?_⟩
  · intro n hn he r0 c0 w hs
    exact theorem_6_3 n hn he r0 c0 2 w ⟨hs, Or.inl (by omega)⟩
  · rintro ⟨B, hB⟩
    have hn : 4 ≤ 2 * B + 4 := by omega
    have he : (2 * B + 4) % 2 = 0 := by omega
    obtain ⟨r0, c0, h, w, hs, hw, hnf⟩ :=
      hB _ _ (W_maekawa _ hn he) (theorem_5_1_short _ hn he)
    exact hnf (theorem_6_3 _ hn he r0 c0 h w ⟨hs, Or.inr (by omega)⟩)

end MapFold
