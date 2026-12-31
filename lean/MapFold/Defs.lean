/-
MapFold, definitions: the combinatorial flat-folding model of an m x n map with a mountain-valley
assignment, as in PROOF.txt Section 1 and `mapfold.py` (`creases`, `check_order`).

The model is stated, not derived from 3-D geometry. References for the model: J. Justin, "Toward a
mathematical theory of origami" (1997); M. Bern and B. Hayes, "The complexity of flat origami" (SODA 1996);
E. Arkin, M. Bender, E. Demaine, M. Demaine, J. Mitchell, S. Sethia, S. Skiena, "When can you fold a map?"
(Comput. Geom. 2004, cs/0011026).

Conventions (identical to mapfold.py):
* face (r, c), 0 <= r < m, 0 <= c < n; face (r, c) is face-up iff r + c is even;
* `Crease.H r c`: horizontal crease on line y = r (1 <= r < m) between faces (r-1, c) and (r, c);
  `Crease.V r c`: vertical crease on line x = c (1 <= c < n) between faces (r, c-1) and (r, c);
* an assignment maps creases to `true` (mountain) or `false` (valley); values on creases outside the map
  are ignored;
* a layer order is a height function `Face → ℤ` (larger = higher), injective on the faces of the map.
  A total order of the faces and an injective height function carry the same information; heights make
  restriction (composition) and reversal (negation) one-liners.
-/

namespace MapFold

/-- Face `(r, c)`: row `r`, column `c`. -/
abbrev Face := Nat × Nat

/-- Face-up in the folded state iff `r + c` is even. -/
def Face.up (f : Face) : Bool := (f.1 + f.2) % 2 == 0

/-- All faces of the m x n map, row by row. -/
def faces (m n : Nat) : List Face :=
  (List.range m).flatMap fun r => (List.range n).map fun c => (r, c)

inductive Crease where
  /-- horizontal crease on line y = r between faces (r-1, c) and (r, c) -/
  | H (r c : Nat)
  /-- vertical crease on line x = c between faces (r, c-1) and (r, c) -/
  | V (r c : Nat)
  deriving DecidableEq, Repr

namespace Crease

/-- The crease lies in the m x n map. -/
def Valid (m n : Nat) : Crease → Prop
  | H r c => 1 ≤ r ∧ r < m ∧ c < n
  | V r c => r < m ∧ 1 ≤ c ∧ c < n

instance (m n : Nat) (k : Crease) : Decidable (k.Valid m n) := by
  cases k <;> unfold Valid <;> infer_instance

/-- First face of the crease (smaller row resp. column). -/
def fst : Crease → Face
  | H r c => (r - 1, c)
  | V r c => (r, c - 1)

/-- Second face of the crease. -/
def snd : Crease → Face
  | H r c => (r, c)
  | V r c => (r, c)

/-- The face-up face of the crease. -/
def upFace (k : Crease) : Face := if k.fst.up then k.fst else k.snd

/-- The face-down face of the crease. -/
def downFace (k : Crease) : Face := if k.fst.up then k.snd else k.fst

/-- Two creases fold onto the same side of the unit square: horizontal creases on lines y = r, y = r'
with r ≡ r' (mod 2), or vertical creases on lines x = c, x = c' with c ≡ c' (mod 2). -/
def SameSide : Crease → Crease → Prop
  | H r _, H r' _ => r % 2 = r' % 2
  | V _ c, V _ c' => c % 2 = c' % 2
  | _, _ => False

instance (k l : Crease) : Decidable (k.SameSide l) := by
  cases k <;> cases l <;> unfold SameSide <;> infer_instance

/-- Translate a crease by `r0` rows and `c0` columns. -/
def shift (r0 c0 : Nat) : Crease → Crease
  | H r c => H (r + r0) (c + c0)
  | V r c => V (r + r0) (c + c0)

end Crease

/-- All creases of the m x n map (the same set as `mapfold.creases`). -/
def creases (m n : Nat) : List Crease :=
  ((List.range m).flatMap fun r => (List.range n).filterMap fun c =>
      if 1 ≤ r then some (Crease.H r c) else none) ++
  ((List.range m).flatMap fun r => (List.range n).filterMap fun c =>
      if 1 ≤ c then some (Crease.V r c) else none)

/-- Mountain (`true`) / valley (`false`) labels. -/
abbrev Assignment := Crease → Bool

/-- Layer heights: face `f` lies below face `g` iff `p f < p g`. -/
abbrev Heights := Face → Int

/-- `x` lies strictly between `a` and `b`. -/
def Between (x a b : Int) : Prop := min a b < x ∧ x < max a b

instance (x a b : Int) : Decidable (Between x a b) := by unfold Between; infer_instance

/-- (MV): a valley puts the face-up face below the face-down face, a mountain puts it above. -/
def MVOk (A : Assignment) (p : Heights) (k : Crease) : Prop :=
  if A k then p k.downFace < p k.upFace else p k.upFace < p k.downFace

instance (A : Assignment) (p : Heights) (k : Crease) : Decidable (MVOk A p k) := by
  unfold MVOk; split <;> infer_instance

/-- (TT) taco-taco: the intervals spanned by the two creases are nested or disjoint
(the laminar test of `mapfold.check_order`). -/
def NoCross (p : Heights) (k l : Crease) : Prop :=
  Between (p l.fst) (p k.fst) (p k.snd) ↔ Between (p l.snd) (p k.fst) (p k.snd)

instance (p : Heights) (k l : Crease) : Decidable (NoCross p k l) := by
  unfold NoCross; infer_instance

/-- `p` is a flat folded state of the m x n map with assignment `A` (PROOF.txt Section 1).
Taco-tortilla constraints are empty for unit maps and tortilla-tortilla constraints are vacuous
(PROOF.txt Section 1), so they do not appear. -/
structure IsFlatState (m n : Nat) (A : Assignment) (p : Heights) : Prop where
  inj : ∀ f ∈ faces m n, ∀ g ∈ faces m n, p f = p g → f = g
  mv : ∀ k ∈ creases m n, MVOk A p k
  tt : ∀ k ∈ creases m n, ∀ l ∈ creases m n, k ≠ l → k.SameSide l → NoCross p k l

instance (m n : Nat) (A : Assignment) (p : Heights) : Decidable (IsFlatState m n A p) :=
  if h : (∀ f ∈ faces m n, ∀ g ∈ faces m n, p f = p g → f = g) ∧ (∀ k ∈ creases m n, MVOk A p k) ∧
      (∀ k ∈ creases m n, ∀ l ∈ creases m n, k ≠ l → k.SameSide l → NoCross p k l) then
    isTrue ⟨h.1, h.2.1, h.2.2⟩
  else isFalse fun H => h ⟨H.inj, H.mv, H.tt⟩

/-- The assignment folds flat: some layer order is a flat state. -/
def Foldable (m n : Nat) (A : Assignment) : Prop := ∃ p : Heights, IsFlatState m n A p

/-- Maekawa validity: at each interior vertex (r, c), 1 <= r < m, 1 <= c < n, an odd number of the
four incident creases are mountains. -/
def MaekawaValid (m n : Nat) (A : Assignment) : Prop :=
  ∀ r, 1 ≤ r → r < m → ∀ c, 1 ≤ c → c < n →
    ((A (.H r (c - 1))).toNat + (A (.H r c)).toNat + (A (.V (r - 1) c)).toNat + (A (.V r c)).toNat) % 2 = 1

/-- The assignment of the h x w sub-rectangle with top-left face (r0, c0), as a map in its own right. -/
def Assignment.restrict (A : Assignment) (r0 c0 : Nat) : Assignment := fun k => A (k.shift r0 c0)

/-- Global M/V complement. -/
def Assignment.compl (A : Assignment) : Assignment := fun k => !A k

/-- Heights of the faces of a sub-rectangle with top-left face (r0, c0). -/
def Heights.restrict (p : Heights) (r0 c0 : Nat) : Heights := fun f => p (f.1 + r0, f.2 + c0)

/-- The reversed order (the folded stack turned over). -/
def Heights.rev (p : Heights) : Heights := fun f => - p f

/-- Rows `r0 .. r0+h-1`, columns `c0 .. c0+w-1` form a sub-rectangle of the m x n map. -/
def IsSubRect (m n r0 c0 h w : Nat) : Prop := r0 + h ≤ m ∧ c0 + w ≤ n

/-- A proper sub-rectangle (not the whole map). -/
def IsProperSubRect (m n r0 c0 h w : Nat) : Prop := IsSubRect m n r0 c0 h w ∧ (h < m ∨ w < n)

/-- Minimal obstruction (PROOF.txt Section 1): Maekawa-valid, not flat-foldable, every proper
sub-rectangle flat-foldable. -/
def MinimalObstruction (m n : Nat) (A : Assignment) : Prop :=
  MaekawaValid m n A ∧ ¬ Foldable m n A ∧
    ∀ r0 c0 h w, IsProperSubRect m n r0 c0 h w → Foldable h w (A.restrict r0 c0)

/-! ### Executable checker -/

/-- Heights from a bottom-to-top list of faces (position in the list). -/
def Heights.ofList (order : List Face) : Heights := fun f => (order.idxOf f : Int)

/-- Bool-valued check that a bottom-to-top list of faces is a flat state: the counterpart of
`mapfold.check_order`. The list must be a permutation of the faces. -/
def checkOrder (m n : Nat) (A : Assignment) (order : List Face) : Bool :=
  order.Nodup && order.length == m * n && order.all (fun f => f.1 < m && f.2 < n) &&
    decide (IsFlatState m n A (Heights.ofList order))

end MapFold
