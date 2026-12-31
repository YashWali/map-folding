/-
MapFold: Lemma 2.1 (restriction) and Lemma 2.2 (symmetry) of PROOF.txt, both from
`IsFlatState.transport`.
-/
import MapFold.Basic

namespace MapFold

/-- Foldability only depends on the labels of the creases of the map. -/
theorem IsFlatState.congr {m n : Nat} {A B : Assignment} {p : Heights} (h : IsFlatState m n A p)
    (hAB : ∀ k ∈ creases m n, A k = B k) : IsFlatState m n B p := by
  refine ⟨h.inj, fun k hk => ?_, h.tt⟩
  have := h.mv k hk
  unfold MVOk at this ⊢
  rw [← hAB k hk]; exact this

theorem Foldable.congr {m n : Nat} {A B : Assignment} (h : Foldable m n A)
    (hAB : ∀ k ∈ creases m n, A k = B k) : Foldable m n B := by
  obtain ⟨p, hp⟩ := h; exact ⟨p, hp.congr hAB⟩

/-! ### Lemma 2.1 (restriction) -/

/-- PROOF.txt Lemma 2.1. The restriction of a flat state to a sub-rectangle with top-left face
(r0, c0) is a flat state of the sub-rectangle (as a map in its own right) if r0 + c0 is even; if
r0 + c0 is odd, the reversed restriction is. -/
theorem IsFlatState.restrict {m n : Nat} {A : Assignment} {p : Heights} (hp : IsFlatState m n A p)
    {r0 c0 h w : Nat} (hs : IsSubRect m n r0 c0 h w) :
    IsFlatState h w (A.restrict r0 c0)
      (p.pull (fun f => (f.1 + r0, f.2 + c0)) (decide ((r0 + c0) % 2 = 1))) := by
  obtain ⟨hs1, hs2⟩ := hs
  refine hp.transport (fun f => (f.1 + r0, f.2 + c0)) (Crease.shift r0 c0) _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro f hf; rw [mem_faces] at hf ⊢; dsimp only; omega
  · intro f hf g hg hfg
    simp only [Prod.mk.injEq] at hfg
    exact Prod.ext (by omega) (by omega)
  · intro k hk; rw [mem_creases] at hk ⊢
    cases k <;> simp only [Crease.Valid, Crease.shift] at hk ⊢ <;> omega
  · intro k _ l _ hkl
    cases k <;> cases l <;> simp only [Crease.shift, Crease.H.injEq, Crease.V.injEq,
      reduceCtorEq] at hkl ⊢ <;> omega
  · intro k hk; rw [mem_creases] at hk
    left
    cases k <;> simp only [Crease.Valid] at hk <;>
      simp only [Crease.shift, Crease.fst, Crease.snd, Prod.mk.injEq, and_true, true_and] <;> omega
  · intro f _
    simp only [Face.up]
    rcases Nat.mod_two_eq_zero_or_one (f.1 + f.2) with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one (r0 + c0) with h2 | h2 <;> simp [h1, h2] <;> omega
  · intro k _ l _
    cases k <;> cases l <;> simp only [Crease.SameSide, Crease.shift] <;> omega

/-- Corollary of Lemma 2.1: if a map folds, every sub-rectangle folds. -/
theorem Foldable.restrict {m n : Nat} {A : Assignment} (hA : Foldable m n A)
    {r0 c0 h w : Nat} (hs : IsSubRect m n r0 c0 h w) : Foldable h w (A.restrict r0 c0) := by
  obtain ⟨p, hp⟩ := hA; exact ⟨_, hp.restrict hs⟩

/-! ### Lemma 2.2 (symmetry) -/

/-- Complement: the reversed order is a flat state of the complemented assignment. -/
theorem IsFlatState.compl {m n : Nat} {A : Assignment} {p : Heights} (hp : IsFlatState m n A p) :
    IsFlatState m n A.compl p.rev := by
  refine ⟨fun f hf g hg h => hp.inj f hf g hg (by unfold Heights.rev at h; omega),
    fun k hk => ?_, fun k hk l hl hkl hs => ?_⟩
  · have := hp.mv k hk
    unfold MVOk at this ⊢; unfold Assignment.compl Heights.rev
    cases hA : A k <;> simp_all <;> omega
  · have := hp.tt k hk l hl hkl hs
    rw [noCross_iff] at this ⊢; unfold Heights.rev
    exact noCrossV_neg.2 this

theorem foldable_compl_iff {m n : Nat} {A : Assignment} : Foldable m n A.compl ↔ Foldable m n A := by
  constructor
  · rintro ⟨p, hp⟩
    have := hp.compl
    exact ⟨_, this.congr (fun k _ => by simp [Assignment.compl])⟩
  · rintro ⟨p, hp⟩; exact ⟨_, hp.compl⟩

/-- Mirror image in the vertical axis: column c goes to column n-1-c. -/
def colFlipC (n : Nat) : Crease → Crease
  | .H r c => .H r (n - 1 - c)
  | .V r c => .V r (n - c)

/-- Mirror image in the horizontal axis: row r goes to row m-1-r. -/
def rowFlipC (m : Nat) : Crease → Crease
  | .H r c => .H (m - r) c
  | .V r c => .V (m - 1 - r) c

/-- Transposition: face (r, c) of the n x m map is face (c, r) of the m x n map. -/
def transposeC : Crease → Crease
  | .H r c => .V c r
  | .V r c => .H c r

theorem IsFlatState.colFlip {m n : Nat} {A : Assignment} {p : Heights} (hp : IsFlatState m n A p) :
    IsFlatState m n (fun k => A (colFlipC n k))
      (p.pull (fun f => (f.1, n - 1 - f.2)) (decide (n % 2 = 0))) := by
  refine hp.transport _ (colFlipC n) _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro f hf; rw [mem_faces] at hf ⊢; dsimp only; omega
  · intro f hf g hg hfg; rw [mem_faces] at hf hg
    simp only [Prod.mk.injEq] at hfg
    exact Prod.ext (by omega) (by omega)
  · intro k hk; rw [mem_creases] at hk ⊢
    cases k <;> simp only [Crease.Valid, colFlipC] at hk ⊢ <;> omega
  · intro k hk l hl hkl; rw [mem_creases] at hk hl
    cases k <;> cases l <;> simp only [Crease.Valid, colFlipC, Crease.H.injEq, Crease.V.injEq,
      reduceCtorEq] at hk hl hkl ⊢ <;> omega
  · intro k hk; rw [mem_creases] at hk
    cases k with
    | H r c =>
      left; simp only [Crease.Valid] at hk
      simp [colFlipC, Crease.fst, Crease.snd]
    | V r c =>
      right; simp only [Crease.Valid] at hk
      simp only [colFlipC, Crease.fst, Crease.snd, Prod.mk.injEq, and_true, true_and]; omega
  · intro f hf; rw [mem_faces] at hf
    simp only [Face.up]
    rcases Nat.mod_two_eq_zero_or_one (f.1 + f.2) with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one n with h2 | h2 <;> simp [h1, h2] <;> omega
  · intro k hk l hl; rw [mem_creases] at hk hl
    cases k <;> cases l <;> simp only [Crease.Valid, Crease.SameSide, colFlipC] at hk hl ⊢ <;> omega

theorem IsFlatState.rowFlip {m n : Nat} {A : Assignment} {p : Heights} (hp : IsFlatState m n A p) :
    IsFlatState m n (fun k => A (rowFlipC m k))
      (p.pull (fun f => (m - 1 - f.1, f.2)) (decide (m % 2 = 0))) := by
  refine hp.transport _ (rowFlipC m) _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro f hf; rw [mem_faces] at hf ⊢; dsimp only; omega
  · intro f hf g hg hfg; rw [mem_faces] at hf hg
    simp only [Prod.mk.injEq] at hfg
    exact Prod.ext (by omega) (by omega)
  · intro k hk; rw [mem_creases] at hk ⊢
    cases k <;> simp only [Crease.Valid, rowFlipC] at hk ⊢ <;> omega
  · intro k hk l hl hkl; rw [mem_creases] at hk hl
    cases k <;> cases l <;> simp only [Crease.Valid, rowFlipC, Crease.H.injEq, Crease.V.injEq,
      reduceCtorEq] at hk hl hkl ⊢ <;> omega
  · intro k hk; rw [mem_creases] at hk
    cases k with
    | H r c =>
      right; simp only [Crease.Valid] at hk
      simp only [rowFlipC, Crease.fst, Crease.snd, Prod.mk.injEq, and_true, true_and]; omega
    | V r c =>
      left; simp only [Crease.Valid] at hk
      simp [rowFlipC, Crease.fst, Crease.snd]
  · intro f hf; rw [mem_faces] at hf
    simp only [Face.up]
    rcases Nat.mod_two_eq_zero_or_one (f.1 + f.2) with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one m with h2 | h2 <;> simp [h1, h2] <;> omega
  · intro k hk l hl; rw [mem_creases] at hk hl
    cases k <;> cases l <;> simp only [Crease.Valid, Crease.SameSide, rowFlipC] at hk hl ⊢ <;> omega

theorem IsFlatState.transpose {m n : Nat} {A : Assignment} {p : Heights} (hp : IsFlatState m n A p) :
    IsFlatState n m (fun k => A (transposeC k)) (p.pull (fun f => (f.2, f.1)) false) := by
  refine hp.transport _ transposeC _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro f hf; rw [mem_faces] at hf ⊢; dsimp only; omega
  · intro f _ g _ hfg
    simp only [Prod.mk.injEq] at hfg
    exact Prod.ext hfg.2 hfg.1
  · intro k hk; rw [mem_creases] at hk ⊢
    cases k <;> simp only [Crease.Valid, transposeC] at hk ⊢ <;> omega
  · intro k _ l _ hkl
    cases k <;> cases l <;> simp only [transposeC, Crease.H.injEq, Crease.V.injEq,
      reduceCtorEq] at hkl ⊢ <;> omega
  · intro k hk
    left
    cases k <;> simp [transposeC, Crease.fst, Crease.snd]
  · intro f _
    simp only [Face.up, Bool.bne_false]; rw [Nat.add_comm]
  · intro k _ l _
    cases k <;> cases l <;> simp only [Crease.SameSide, transposeC]

/-- PROOF.txt Lemma 2.2, for the generators: foldability is invariant under complementing all
labels, the two mirror images and transposition (the latter also covers the 8 symmetries of a
square map). -/
theorem foldable_colFlip_iff {m n : Nat} {A : Assignment} :
    Foldable m n (fun k => A (colFlipC n k)) ↔ Foldable m n A := by
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨_, hp.colFlip.congr fun k hk => ?_⟩
    rw [mem_creases] at hk
    cases k <;> simp only [Crease.Valid] at hk <;> simp only [colFlipC] <;> congr 2 <;> omega
  · rintro ⟨p, hp⟩; exact ⟨_, hp.colFlip⟩

theorem foldable_rowFlip_iff {m n : Nat} {A : Assignment} :
    Foldable m n (fun k => A (rowFlipC m k)) ↔ Foldable m n A := by
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨_, hp.rowFlip.congr fun k hk => ?_⟩
    rw [mem_creases] at hk
    cases k <;> simp only [Crease.Valid] at hk <;> simp only [rowFlipC] <;> congr 2 <;> omega
  · rintro ⟨p, hp⟩; exact ⟨_, hp.rowFlip⟩

theorem foldable_transpose_iff {m n : Nat} {A : Assignment} :
    Foldable n m (fun k => A (transposeC k)) ↔ Foldable m n A := by
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨_, hp.transpose.congr fun k _ => ?_⟩
    cases k <;> rfl
  · rintro ⟨p, hp⟩; exact ⟨_, hp.transpose⟩

end MapFold
