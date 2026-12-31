/-
MapFold: PROOF.txt Lemma 6.1 for every even n >= 4, stated symbolically (no type-transfer lemma
needed): the four maximal proper sub-rectangles of W_n have explicit flat states. Rows 1-2 is
proved here; the other three in MinRight/MinLeft/MinRows01.lean. The heights are
the sort keys of `family_minimality.py` (`key_*`, also `keyRightDeleted` etc. in Family.lean)
flattened to one integer: key [a, b, t] becomes a*M + b*K + t with K = 2n+2, M = 8n+8; shorter keys
are placed below their extensions. Each case is closed by `omega` after splitting all `if`s.
-/
import MapFold.Basic
import MapFold.Family

namespace MapFold

/-- Columns 0..n-2 (`key_right_deleted`); local coordinates = W_n coordinates. -/
def hRight (n : Nat) (f : Face) : Int :=
  let M : Int := 8 * n + 8; let K : Int := 2 * n + 2; let c : Int := f.2
  if f.1 = 2 ∧ f.2 = 0 then -K
  else if f.1 = 0 then (if f.2 = 0 then M + 2 * K else if f.2 % 2 = 0 then M + c else M + K - c)
  else if f.1 = 1 then (if f.2 = 0 then 2 * M else if f.2 % 2 = 1 then 2 * M + K + c else 2 * M + 2 * K - c)
  else (if f.2 % 2 = 0 then 3 * M + c else 3 * M + K - c)

/-- Columns 1..n-1 (`key_left_deleted`); local column f.2 is W_n column f.2 + 1. -/
def hLeft (n : Nat) (f : Face) : Int :=
  let M : Int := 8 * n + 8; let K : Int := 2 * n + 2; let c : Int := f.2 + 1
  if f.1 = 2 then (if (f.2 + 1) % 2 = 1 then -c else K + c)
  else if f.1 = 1 then
    (if f.2 + 1 = n - 1 then 3 * M - K else if (f.2 + 1) % 2 = 0 then M - c else M + K + c)
  else (if f.2 + 1 = n - 1 then 2 * M + 2 * K else if (f.2 + 1) % 2 = 1 then 2 * M - c else 2 * M + K + c)

/-- Rows 0-1 (`key_rows01`). -/
def hRows01 (n : Nat) (f : Face) : Int :=
  let M : Int := 8 * n + 8; let K : Int := 2 * n + 2; let c : Int := f.2; let N : Int := n
  if f.1 = 1 ∧ f.2 = n - 1 then -K
  else if f.1 = 0 then
    (if f.2 = n - 1 then M - K else if f.2 = 0 then 2 * M + 2 * K - N - 1
     else if f.2 = 1 then 2 * M + K - N - 1 else if f.2 % 2 = 0 then 2 * M - c else 2 * M + 3 * K + c)
  else
    (if f.2 = 0 then 3 * M + K - N - 1 else if f.2 = 1 then 3 * M + 2 * K - N - 1
     else if f.2 % 2 = 1 then 3 * M - c else 3 * M + 3 * K + c)

/-- Rows 1-2 (`key_rows12`); local row f.1 is W_n row f.1 + 1. -/
def hRows12 (n : Nat) (f : Face) : Int :=
  let M : Int := 4 * n + 4; let K : Int := 2 * n + 2; let c : Int := f.2
  if f.1 = 1 then (if f.2 = 0 then 3 * M else if f.2 % 2 = 1 then c else K - c)
  else (if f.2 = 0 then 2 * M else if f.2 % 2 = 0 then M + c else M + K - c)

/-- Closes `IsFlatState` goals for explicit piecewise-linear heights. -/
macro "flat_state_tac" hp:ident : tactic => `(tactic| (
  refine ⟨?_, ?_, ?_⟩
  · intro f hf g hg h
    rw [mem_faces] at hf hg
    obtain ⟨r, c⟩ := f; obtain ⟨r', c'⟩ := g
    simp only [$hp:ident] at h hf hg
    refine Prod.ext ?_ ?_ <;> dsimp only <;> repeat' (first | split at h | omega)
  · intro k hk
    rw [mem_creases] at hk
    cases k <;> simp only [Crease.Valid] at hk <;>
      simp only [MVOk, Assignment.restrict, Crease.shift, W, Crease.upFace, Crease.downFace,
        Crease.fst, Crease.snd, Face.up, $hp:ident, beq_iff_eq, Bool.or_eq_true, Bool.and_eq_true] <;>
      repeat' (first | omega | split | simp_all)
  · intro k hk l hl _ hs
    rw [mem_creases] at hk hl
    cases k <;> cases l <;> simp only [Crease.SameSide] at hs <;>
      simp only [Crease.Valid] at hk hl <;>
      simp only [NoCross, Between, Crease.fst, Crease.snd, $hp:ident] <;>
      repeat' (first | omega | split)))

set_option maxHeartbeats 4000000 in
/-- Proved for every even n >= 4 (about 22 s, 1.3 GB peak footprint). -/
theorem rows12_flat (n : Nat) (hn : 4 ≤ n) (he : n % 2 = 0) :
    IsFlatState 2 n ((W n).restrict 1 0) (hRows12 n) := by
  flat_state_tac hRows12

/-! The other three sub-rectangles (`right_flat`, `left_flat`, `rows01_flat`) are proved in
MinRight.lean, MinLeft.lean and MinRows01.lean with the same method split into small lemmas
(the one-shot tactic above exceeds a 3 GB memory cap on them). -/

end MapFold
