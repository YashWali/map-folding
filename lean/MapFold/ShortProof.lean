/-
MapFold: a short proof of Theorem 5.1 (W_n does not fold, every even n >= 4) that uses only the two
rules of the model, (MV) and (TT), on a handful of faces. It replaces the window-state induction of
Window.lean and the LRAT certificates for n = 4, 6; it needs no `native_decide` and no case split on n.

Notation as in the paper: a_i, b_i, c_i = faces (0, i), (1, i), (2, i); "x < y" = x lies below y.
The argument:
* left end: c0 < b0 < b1 < b2 < c2 < c1, c2 < c3, b3 < b2 (all (MV));
* b1 < b3 (three (TT) pairs, `b1_lt_b3`);
* propagation: b_i < b_{i+2} for odd i, b_{i+2} < b_i for even i, for 1 <= i <= n-3
  (one (MV) and one (TT) per step, `step_odd`, `step_even`, `propagate`);
* right end: b_{n-1} < a_{n-1} < a_{n-2} < a_{n-3} < b_{n-3} (all (MV)), against b_{n-3} < b_{n-1}.
-/
import MapFold.Defs
import MapFold.Basic
import MapFold.Family

namespace MapFold
namespace ShortProof

variable {n : Nat} {p : Heights}

/-! ### The two rules, read off for single creases of W_n -/

/-- (MV) for the vertical crease between (r, c) and (r, c+1): (r, c) is below (r, c+1) exactly
when the label is M and (r, c) faces down, or V and (r, c) faces up. -/
theorem vLT (hp : IsFlatState 3 n (W n) p) {r c : Nat} (hr : r < 3) (hc : c + 1 < n)
    (hW : W n (.V r (c + 1)) = ((r + c) % 2 == 1)) : p (r, c) < p (r, c + 1) := by
  have h := hp.mv (.V r (c + 1)) (mem_creases.2 ⟨hr, by omega, hc⟩)
  simp only [MVOk, Crease.upFace, Crease.downFace, Crease.fst, Crease.snd, Face.up,
    Nat.add_sub_cancel, hW] at h
  by_cases hpar : (r + c) % 2 = 1 <;> simp_all

theorem vGT (hp : IsFlatState 3 n (W n) p) {r c : Nat} (hr : r < 3) (hc : c + 1 < n)
    (hW : W n (.V r (c + 1)) = !((r + c) % 2 == 1)) : p (r, c + 1) < p (r, c) := by
  have h := hp.mv (.V r (c + 1)) (mem_creases.2 ⟨hr, by omega, hc⟩)
  simp only [MVOk, Crease.upFace, Crease.downFace, Crease.fst, Crease.snd, Face.up,
    Nat.add_sub_cancel, hW] at h
  by_cases hpar : (r + c) % 2 = 1 <;> simp_all

/-- (MV) for the horizontal crease between (r, c) and (r+1, c). -/
theorem hLT (hp : IsFlatState 3 n (W n) p) {r c : Nat} (hr : r + 1 < 3) (hc : c < n)
    (hW : W n (.H (r + 1) c) = ((r + c) % 2 == 1)) : p (r, c) < p (r + 1, c) := by
  have h := hp.mv (.H (r + 1) c) (mem_creases.2 ⟨by omega, hr, hc⟩)
  simp only [MVOk, Crease.upFace, Crease.downFace, Crease.fst, Crease.snd, Face.up,
    Nat.add_sub_cancel, hW] at h
  by_cases hpar : (r + c) % 2 = 1
  · simp_all
  · have : (r + 1 + c) % 2 = 1 := by omega
    simp_all

theorem hGT (hp : IsFlatState 3 n (W n) p) {r c : Nat} (hr : r + 1 < 3) (hc : c < n)
    (hW : W n (.H (r + 1) c) = !((r + c) % 2 == 1)) : p (r + 1, c) < p (r, c) := by
  have h := hp.mv (.H (r + 1) c) (mem_creases.2 ⟨by omega, hr, hc⟩)
  simp only [MVOk, Crease.upFace, Crease.downFace, Crease.fst, Crease.snd, Face.up,
    Nat.add_sub_cancel, hW] at h
  by_cases hpar : (r + c) % 2 = 1
  · simp_all
  · have : (r + 1 + c) % 2 = 1 := by omega
    simp_all

/-- (TT) for two distinct vertical creases on lines x = c+1 and x = c'+1 with c ≡ c' (mod 2):
a face of the second lies strictly between the faces of the first iff the other one does. -/
theorem ttV (hp : IsFlatState 3 n (W n) p) {r c r' c' : Nat} (hr : r < 3) (hc : c + 1 < n)
    (hr' : r' < 3) (hc' : c' + 1 < n) (hne : r ≠ r' ∨ c ≠ c') (hs : c % 2 = c' % 2) :
    (Between (p (r', c')) (p (r, c)) (p (r, c + 1)) ↔
      Between (p (r', c' + 1)) (p (r, c)) (p (r, c + 1))) := by
  have h := hp.tt (.V r (c + 1)) (mem_creases.2 ⟨hr, by omega, hc⟩)
    (.V r' (c' + 1)) (mem_creases.2 ⟨hr', by omega, hc'⟩)
    (by intro h; cases h; omega) (by simp only [Crease.SameSide]; omega)
  simpa only [NoCross, Crease.fst, Crease.snd, Nat.add_sub_cancel] using h

/-- (TT) for two distinct horizontal creases on lines y = r+1 and y = r'+1 with r ≡ r' (mod 2). -/
theorem ttH (hp : IsFlatState 3 n (W n) p) {r c r' c' : Nat} (hr : r + 1 < 3) (hc : c < n)
    (hr' : r' + 1 < 3) (hc' : c' < n) (hne : r ≠ r' ∨ c ≠ c') (hs : r % 2 = r' % 2) :
    (Between (p (r', c')) (p (r, c)) (p (r + 1, c)) ↔
      Between (p (r' + 1, c')) (p (r, c)) (p (r + 1, c))) := by
  have h := hp.tt (.H (r + 1) c) (mem_creases.2 ⟨by omega, hr, hc⟩)
    (.H (r' + 1) c') (mem_creases.2 ⟨by omega, hr', hc'⟩)
    (by intro h; cases h; omega) (by simp only [Crease.SameSide]; omega)
  simpa only [NoCross, Crease.fst, Crease.snd, Nat.add_sub_cancel] using h

/-- Distinct faces have distinct heights. -/
theorem inj (hp : IsFlatState 3 n (W n) p) {f g : Face} (hf : f.1 < 3 ∧ f.2 < n)
    (hg : g.1 < 3 ∧ g.2 < n) (hne : f ≠ g) : p f ≠ p g :=
  fun h => hne (hp.inj f (mem_faces.2 hf) g (mem_faces.2 hg) h)

/-! ### Left end -/

/-- c0 < b0 < b1 < b2 < c2 < c1, c2 < c3 and b3 < b2, each by (MV) at one crease. -/
theorem left_end (hp : IsFlatState 3 n (W n) p) (hn : 4 ≤ n) :
    p (2, 0) < p (1, 0) ∧ p (1, 0) < p (1, 1) ∧ p (1, 1) < p (1, 2) ∧ p (1, 2) < p (2, 2) ∧
    p (2, 2) < p (2, 1) ∧ p (2, 2) < p (2, 3) ∧ p (1, 3) < p (1, 2) := by
  have h2 : (2 == n - 1) = false := by simp; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hGT hp (r := 1) (c := 0) (by omega) (by omega) (by simp [W])   -- H(2,0) = V
  · exact vLT hp (r := 1) (c := 0) (by omega) (by omega) (by simp [W])   -- V(1,1) = M
  · exact vLT hp (r := 1) (c := 1) (by omega) (by omega) (by simp [W])   -- V(1,2) = V
  · exact hLT hp (r := 1) (c := 2) (by omega) (by omega) (by simp [W, h2]) -- H(2,2) = M
  · exact vGT hp (r := 2) (c := 1) (by omega) (by omega) (by simp [W])   -- V(2,2) = V
  · exact vLT hp (r := 2) (c := 2) (by omega) (by omega) (by simp [W])   -- V(2,3) = V
  · exact vGT hp (r := 1) (c := 2) (by omega) (by omega) (by simp [W])   -- V(1,3) = V

/-- b1 < b3. Suppose b3 < b1. Then b3 < b0: otherwise b0 < b3 < b1 < b2, and the creases b0b1 and
b2b3 (lines x = 1 and x = 3) interleave. If c0 < b3, then c0 < b3 < b0 < c3 (b0 < c2 < c3), and
c0b0, b3c3 (line y = 2) interleave. Otherwise b3 < c0 < b2 < c1 (c0 < b0 < b2 < c2 < c1), and b3b2,
c0c1 (lines x = 3 and x = 1) interleave. -/
theorem b1_lt_b3 (hp : IsFlatState 3 n (W n) p) (hn : 4 ≤ n) : p (1, 1) < p (1, 3) := by
  obtain ⟨hc0b0, hb0b1, hb1b2, hb2c2, hc2c1, hc2c3, hb3b2⟩ := left_end hp hn
  have h13 := inj hp (f := (1, 1)) (g := (1, 3)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by simp)
  refine Classical.byContradiction fun hcon => ?_
  have hb3b1 : p (1, 3) < p (1, 1) := by omega
  -- b3 < b0
  have hb3b0 : p (1, 3) < p (1, 0) := by
    have hx := ttV hp (r := 1) (c := 0) (r' := 1) (c' := 2) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)                                   -- V(1,1), V(1,3)
    have h30 := inj hp (f := (1, 3)) (g := (1, 0)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by simp)
    simp only [Nat.reduceAdd] at hx
    unfold Between at hx; omega
  have h3c := inj hp (f := (1, 3)) (g := (2, 0)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by simp)
  rcases Int.lt_or_gt_of_ne h3c with hb3c0 | hc0b3
  · -- b3 < c0 < b2 < c1: V(1,3) and V(2,1) interleave
    have hx := ttV hp (r := 1) (c := 2) (r' := 2) (c' := 0) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    simp only [Nat.reduceAdd] at hx
    unfold Between at hx; omega
  · -- c0 < b3 < b0 < c3: H(2,0) and H(2,3) interleave
    have hx := ttH hp (r := 1) (c := 0) (r' := 1) (c' := 3) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    simp only [Nat.reduceAdd] at hx
    unfold Between at hx; omega

/-! ### Propagation along row 1 -/

/-- Odd i: from b_i < b_{i+2}, get b_{i+3} < b_{i+1}. The valley V(1, i+2) gives b_{i+2} < b_{i+1}
(b_{i+2} faces up). If b_{i+1} < b_{i+3}, then b_i < b_{i+2} < b_{i+1} < b_{i+3}, and the creases
b_i b_{i+1}, b_{i+2} b_{i+3} (lines x = i+1, i+3) interleave. -/
theorem step_odd (hp : IsFlatState 3 n (W n) p) {i : Nat} (hi : i % 2 = 1) (h3 : i + 3 < n)
    (h : p (1, i) < p (1, i + 2)) : p (1, i + 3) < p (1, i + 1) := by
  have hv : p (1, i + 1 + 1) < p (1, i + 1) :=
    vGT hp (r := 1) (c := i + 1) (by omega) (by omega) (by rw [Bool.eq_iff_iff]; simp [W] <;> omega)
  have hx := ttV hp (r := 1) (c := i) (r' := 1) (c' := i + 2) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have hne := inj hp (f := (1, i + 1)) (g := (1, i + 3)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    (by simp)
  simp only [Nat.add_assoc, Nat.reduceAdd] at hv hx
  unfold Between at hx; omega

/-- Even i: from b_{i+2} < b_i, get b_{i+1} < b_{i+3} (the mirror image of `step_odd`). -/
theorem step_even (hp : IsFlatState 3 n (W n) p) {i : Nat} (hi : i % 2 = 0) (h3 : i + 3 < n)
    (h : p (1, i + 2) < p (1, i)) : p (1, i + 1) < p (1, i + 3) := by
  have hv : p (1, i + 1) < p (1, i + 1 + 1) :=
    vLT hp (r := 1) (c := i + 1) (by omega) (by omega) (by rw [Bool.eq_iff_iff]; simp [W] <;> omega)
  have hx := ttV hp (r := 1) (c := i) (r' := 1) (c' := i + 2) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have hne := inj hp (f := (1, i + 1)) (g := (1, i + 3)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    (by simp)
  simp only [Nat.add_assoc, Nat.reduceAdd] at hv hx
  unfold Between at hx; omega

/-- The alternating relation between b_i and b_{i+2}. -/
def Alt (p : Heights) (i : Nat) : Prop :=
  (i % 2 = 1 → p (1, i) < p (1, i + 2)) ∧ (i % 2 = 0 → p (1, i + 2) < p (1, i))

/-- `Alt p i` for every 1 <= i <= n-3, by induction on i from `b1_lt_b3`. -/
theorem propagate (hp : IsFlatState 3 n (W n) p) (hn : 4 ≤ n) :
    ∀ j, j + 1 + 3 ≤ n → Alt p (j + 1) := by
  intro j
  induction j with
  | zero => intro _; exact ⟨fun _ => b1_lt_b3 hp hn, fun h => by omega⟩
  | succ j ih =>
    intro hj
    obtain ⟨hodd, heven⟩ := ih (by omega)
    refine ⟨fun hpar => ?_, fun hpar => ?_⟩
    · exact step_even hp (i := j + 1) (by omega) (by omega) (heven (by omega))
    · exact step_odd hp (i := j + 1) (by omega) (by omega) (hodd (by omega))

/-! ### Right end -/

/-- With n = m + 4, m even: b_{n-1} < a_{n-1} < a_{n-2} < a_{n-3} < b_{n-3}, each by (MV). -/
theorem right_end {m : Nat} (hp : IsFlatState 3 (m + 4) (W (m + 4)) p) (hm : m % 2 = 0) :
    p (1, m + 3) < p (1, m + 1) := by
  -- H(1, n-1) = V, b_{n-1} faces up
  have h1 : p (0 + 1, m + 3) < p (0, m + 3) :=
    hGT hp (r := 0) (c := m + 3) (by omega) (by omega) (by rw [Bool.eq_iff_iff]; simp [W] <;> omega)
  -- V(0, n-1) = M, a_{n-2} faces up
  have h2 : p (0, m + 2 + 1) < p (0, m + 2) :=
    vGT hp (r := 0) (c := m + 2) (by omega) (by omega) (by rw [Bool.eq_iff_iff]; simp [W] <;> omega)
  -- V(0, n-2) = V, a_{n-2} faces up
  have h3 : p (0, m + 1 + 1) < p (0, m + 1) :=
    vGT hp (r := 0) (c := m + 1) (by omega) (by omega) (by rw [Bool.eq_iff_iff]; simp [W] <;> omega)
  -- H(1, n-3) = M (n-3 odd), b_{n-3} faces up
  have h4 : p (0, m + 1) < p (0 + 1, m + 1) :=
    hLT hp (r := 0) (c := m + 1) (by omega) (by omega) (by rw [Bool.eq_iff_iff]; simp [W] <;> omega)
  simp only [Nat.zero_add, Nat.add_assoc, Nat.reduceAdd] at h1 h2 h3 h4
  omega

/-! ### Theorem 5.1 -/

/-- Theorem 5.1, short proof: for every even n >= 4, W_n does not fold. -/
theorem theorem_5_1_short (n : Nat) (hn : 4 ≤ n) (he : n % 2 = 0) : ¬ Foldable 3 n (W n) := by
  rintro ⟨p, hp⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  -- p = n - 3 = m + 1 is odd, so b_{n-3} < b_{n-1}
  have hprop := (propagate hp hn m (by omega)).1 (by omega)
  have hend := right_end hp (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at hprop
  omega

end ShortProof

export ShortProof (theorem_5_1_short)

end MapFold
