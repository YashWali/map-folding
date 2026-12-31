/-
MapFold: PROOF.txt Theorem 5.1 for n >= 8 by the window-abstraction induction of Section 4
(Lemmas 4.2-4.4) for the family W_n, with window size K = 3 and start width w0 = 6.

* `Winf`: the infinite periodic assignment I (W_n without its right-end special cases). The first
  n-1 columns of W_n are the prefix Q_{n-1} of I (`W_prefix`); every 4-column window of I starting
  in column c0 >= 1 is the window of W_20 starting in column 1 or 2 (same parity, `Winf_window`); the
  last 4 columns of W_n are the last 4 columns of W_20 (`W_end`).
* An abstraction (`Abs`, Definition 4.1) is the list of the faces of the last K = 3 columns of Q_w in
  bottom-to-top order (window coordinates: row, column - (w-3)), together with a list of pairs of
  window faces that are adjacent in the whole stack (the gaps without a star). `Matches p w s` says
  that the abstraction describes the flat state p of Q_w. Only this direction is needed: a star may
  hide no face at all, which only weakens the information.
* The finite facts (Lemma 4.3 closure, base case Q_6, Lemma 4.4 end check) are Bool checks on the
  certified window state lists (WindowStates.lean, WindowCerts.lean), closed by `decide`.
* Lemma 4.2 (step) is `matches_step`; the induction is `matches_of_flat`; the end is
  `W_not_foldable_ge8`.
The abstraction set R (3 elements, `R0` for even w, `R1` for odd w) is the one printed by
`python window_proof.py F3 3 6` (out/window_proof_F3.txt).
-/
import MapFold.Symmetry
import MapFold.WindowCerts

namespace MapFold

/-! ### The infinite periodic assignment and its windows -/

/-- The infinite periodic assignment I of PROOF.txt Theorem 5.1 (columns c >= 1 periodic). -/
def Winf : Assignment
  | .V r c => (r == 0 && c == 1) || (r == 1 && c == 1)
  | .H r c => if c == 0 then false else if r == 1 then c % 2 == 1 else c % 2 == 0

/-- The first n-1 columns of W_n are the prefix Q_{n-1} of I. -/
theorem W_prefix (n : Nat) : ∀ k ∈ creases 3 (n - 1), (W n).restrict 0 0 k = Winf k := by
  intro k hk
  rw [mem_creases] at hk
  cases k with
  | V r c =>
    simp only [Crease.Valid] at hk
    have e : (c == n - 1) = false := by simp; omega
    simp [Assignment.restrict, Crease.shift, W, Winf, e]
  | H r c =>
    simp only [Crease.Valid] at hk
    have e : (c == n - 1) = false := by simp; omega
    simp [Assignment.restrict, Crease.shift, W, Winf, e]

/-- Q_6 is the 3 x 6 prefix of W_20. -/
theorem Q6_eq : ∀ k ∈ creases 3 6, Winf k = (W 20).restrict 0 0 k := by
  intro k hk
  have := W_prefix 20 k (by
    rw [mem_creases] at hk ⊢; cases k <;> simp only [Crease.Valid] at hk ⊢ <;> omega)
  exact this.symm

/-- The 4-column window of I starting in column c0 >= 1 is the window of W_20 starting in column 1
(c0 odd) or 2 (c0 even). -/
theorem Winf_window (c0 : Nat) (h1 : 1 ≤ c0) :
    ∀ k ∈ creases 3 4, Winf.restrict 0 c0 k = (W 20).restrict 0 (2 - c0 % 2) k := by
  intro k hk
  rw [mem_creases] at hk
  cases k with
  | V r c =>
    simp only [Crease.Valid] at hk
    have e1 : (c + c0 == 1) = false := by simp; omega
    have e2 : (c + (2 - c0 % 2) == 1) = false := by simp; omega
    have e3 : (c + (2 - c0 % 2) == 20 - 1) = false := by simp; omega
    simp [Assignment.restrict, Crease.shift, W, Winf, e1, e2, e3]
  | H r c =>
    simp only [Crease.Valid] at hk
    have e1 : (c + c0 == 0) = false := by simp; omega
    have e2 : (c + (2 - c0 % 2) == 0) = false := by simp; omega
    have e3 : (c + (2 - c0 % 2) == 20 - 1) = false := by simp; omega
    have e4 : (c + c0) % 2 = (c + (2 - c0 % 2)) % 2 := by omega
    simp [Assignment.restrict, Crease.shift, W, Winf, e1, e2, e3, e4]

theorem beqF {a b : Nat} (h : a ≠ b) : (a == b) = false := by simp [h]

/-- The last 4 columns of W_n (n >= 8 even) are the last 4 columns of W_20. -/
theorem W_end (n : Nat) (h8 : 8 ≤ n) (he : n % 2 = 0) :
    ∀ k ∈ creases 3 4, (W n).restrict 0 (n - 4) k = (W 20).restrict 0 16 k := by
  intro k hk
  rw [mem_creases] at hk
  cases k with
  | V r c =>
    simp only [Crease.Valid] at hk
    have e3 : (c + (n - 4) == n - 1) = (c + 16 == 19) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; omega
    show ((r == 0 && (c + (n - 4) == 1 || c + (n - 4) == n - 1)) || (r == 1 && c + (n - 4) == 1)) =
      ((r == 0 && (c + 16 == 1 || c + 16 == 19)) || (r == 1 && c + 16 == 1))
    rw [beqF (a := c + (n - 4)) (b := 1) (by omega), beqF (a := c + 16) (b := 1) (by omega), e3]
  | H r c =>
    simp only [Crease.Valid] at hk
    have e3 : (c + (n - 4) == n - 1) = (c + 16 == 19) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; omega
    have e4 : (c + (n - 4)) % 2 = (c + 16) % 2 := by omega
    show (if (c + (n - 4) == 0 || c + (n - 4) == n - 1) = true then false
        else if (r == 1) = true then (c + (n - 4)) % 2 == 1 else (c + (n - 4)) % 2 == 0) =
      (if (c + 16 == 0 || c + 16 == 19) = true then false
        else if (r == 1) = true then (c + 16) % 2 == 1 else (c + 16) % 2 == 0)
    rw [beqF (a := c + (n - 4)) (b := 0) (by omega), beqF (a := c + 16) (b := 0) (by omega), e3, e4]

/-! ### Increasing lists -/

theorem incr_get {q : Face → Int} {σ : List Face} (h : Increasing q σ) (i : Nat)
    (hi : i + 1 < σ.length) : q σ[i] < q σ[i + 1] := by
  refine h (σ[i], σ[i + 1]) ?_
  rw [List.mem_iff_getElem]
  exact ⟨i, by simp; omega, by simp⟩

theorem incr_of_get {q : Face → Int} {σ : List Face}
    (h : ∀ i (hi : i + 1 < σ.length), q σ[i] < q σ[i + 1]) : Increasing q σ := by
  intro x hx
  rw [List.mem_iff_getElem] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  simp only [List.length_zip, List.length_tail] at hi
  simp only [List.getElem_zip, List.getElem_tail]
  exact h i (by omega)

theorem incr_lt {q : Face → Int} {σ : List Face} (h : Increasing q σ) :
    ∀ j i (hij : i < j) (hj : j < σ.length), q σ[i] < q σ[j] := by
  intro j
  induction j with
  | zero => intro i hij; omega
  | succ j ih =>
    intro i hij hj
    have h2 := incr_get h j hj
    by_cases hij' : i = j
    · subst hij'; exact h2
    · have := ih i (by omega) (by omega); omega

theorem incr_idx {q : Face → Int} {σ : List Face} (h : Increasing q σ) {u v : Face} (hu : u ∈ σ)
    (hv : v ∈ σ) (huv : σ.idxOf u < σ.idxOf v) : q u < q v := by
  have hlu := List.idxOf_lt_length_of_mem hu
  have hlv := List.idxOf_lt_length_of_mem hv
  have := incr_lt h _ _ huv hlv
  rwa [List.getElem_idxOf hlu, List.getElem_idxOf hlv] at this

theorem incr_idx_le {q : Face → Int} {σ : List Face} (h : Increasing q σ) {u v : Face} (hu : u ∈ σ)
    (hv : v ∈ σ) (huv : σ.idxOf u ≤ σ.idxOf v) : q u ≤ q v := by
  rcases Nat.lt_or_eq_of_le huv with h1 | h1
  · exact Int.le_of_lt (incr_idx h hu hv h1)
  · have hlu := List.idxOf_lt_length_of_mem hu
    have hlv := List.idxOf_lt_length_of_mem hv
    have e : σ[σ.idxOf u] = σ[σ.idxOf v] := by simp only [h1]
    rw [List.getElem_idxOf hlu, List.getElem_idxOf hlv] at e
    rw [e]; exact Int.le_refl _

/-- Two faces adjacent in an increasing list have no listed face between them. -/
theorem incr_adjacent {q : Face → Int} {σ : List Face} (h : Increasing q σ) {u v z : Face}
    (hu : u ∈ σ) (hv : v ∈ σ) (hz : z ∈ σ) (huv : σ.idxOf v = σ.idxOf u + 1) :
    ¬ (q u < q z ∧ q z < q v) := by
  rintro ⟨h1, h2⟩
  rcases Nat.lt_or_ge (σ.idxOf z) (σ.idxOf u + 1) with h3 | h3
  · have := incr_idx_le h hz hu (by omega); omega
  · have := incr_idx_le h hv hz (by omega); omega

theorem incr_reverse {q : Face → Int} {σ : List Face} (h : Increasing (fun f => - q f) σ) :
    Increasing q σ.reverse := by
  apply incr_of_get
  intro i hi
  simp only [List.length_reverse] at hi
  have := incr_get h (σ.length - 1 - (i + 1)) (by omega)
  simp only [List.getElem_reverse]
  have e : σ.length - 1 - (i + 1) + 1 = σ.length - 1 - i := by omega
  simp only [e] at this
  omega

/-! ### Abstractions (Definition 4.1) and the finite checks -/

/-- An abstraction: window faces bottom to top, and the pairs of window faces with no star between
them (adjacent in the whole stack). Window coordinates (row, column - (w-3)). -/
structure Abs where
  order : List Face
  adj : List (Face × Face)

/-- Window coordinates to map coordinates. -/
def win (c0 : Nat) (f : Face) : Face := (f.1, f.2 + c0)

/-- `s` describes the flat state `p` of Q_w (window = columns w-3 .. w-1). -/
def Matches (p : Heights) (w : Nat) (s : Abs) : Prop :=
  Increasing (fun f => p (win (w - 3) f)) s.order ∧
  ∀ xy ∈ s.adj, ∀ z ∈ faces 3 w, ¬ (p (win (w - 3) xy.1) < p z ∧ p z < p (win (w - 3) xy.2))

/-- R for even w (out/window_proof_F3.txt: `* a1 a2 a0 * b0 b2 b1 * c1 c2 c0 *` and the same without
the star between a0 and b0). -/
def R0 : List Abs :=
  [⟨[(0, 1), (0, 2), (0, 0), (1, 0), (1, 2), (1, 1), (2, 1), (2, 2), (2, 0)],
    [((0, 1), (0, 2)), ((0, 2), (0, 0)), ((1, 0), (1, 2)), ((1, 2), (1, 1)), ((2, 1), (2, 2)),
     ((2, 2), (2, 0))]⟩,
   ⟨[(0, 1), (0, 2), (0, 0), (1, 0), (1, 2), (1, 1), (2, 1), (2, 2), (2, 0)],
    [((0, 1), (0, 2)), ((0, 2), (0, 0)), ((0, 0), (1, 0)), ((1, 0), (1, 2)), ((1, 2), (1, 1)),
     ((2, 1), (2, 2)), ((2, 2), (2, 0))]⟩]

/-- R for odd w (`* a0 a2 a1 * b1 b2 b0 * c0 c2 c1 *`). -/
def R1 : List Abs :=
  [⟨[(0, 0), (0, 2), (0, 1), (1, 1), (1, 2), (1, 0), (2, 0), (2, 2), (2, 1)],
    [((0, 0), (0, 2)), ((0, 2), (0, 1)), ((1, 1), (1, 2)), ((1, 2), (1, 0)), ((2, 0), (2, 2)),
     ((2, 2), (2, 1))]⟩]

def Rof (w : Nat) : List Abs := if w % 2 = 0 then R0 else R1

/-- `u` strictly below `v` in the list `σ` (both listed). -/
def before (σ : List Face) (u v : Face) : Bool :=
  decide (u ∈ σ) && decide (v ∈ σ) && decide (σ.idxOf u < σ.idxOf v)

/-- `v` directly above `u` in `σ` (both listed). -/
def nextTo (σ : List Face) (u v : Face) : Bool :=
  decide (u ∈ σ) && decide (v ∈ σ) && decide (σ.idxOf v = σ.idxOf u + 1)

def sh1 (f : Face) : Face := (f.1, f.2 + 1)

/-- The window order σ contradicts the order of the abstraction (the consistency test of Lemma 4.2 (ii)). -/
def inconsistent (s : Abs) (σ : List Face) : Bool :=
  (s.order.zip s.order.tail).any fun xy => before σ xy.2 xy.1

/-- `t` is a correct abstraction of the extended state (Lemma 4.2 (iii)): its order is σ's order
(new window = window columns 1..3), and each of its star-free pairs is adjacent in σ and lies inside
a star-free gap of `s`. -/
def validStep (s : Abs) (σ : List Face) (t : Abs) : Bool :=
  (t.order.zip t.order.tail).all (fun xy => before σ (sh1 xy.1) (sh1 xy.2)) &&
  t.adj.all fun xy => nextTo σ (sh1 xy.1) (sh1 xy.2) &&
    s.adj.any fun ab => decide (ab.1 ∈ σ) && decide (ab.2 ∈ σ) &&
      decide (σ.idxOf ab.1 ≤ σ.idxOf (sh1 xy.1)) && decide (σ.idxOf (sh1 xy.2) ≤ σ.idxOf ab.2)

/-- σ lists exactly the faces of the 3 x 4 window. -/
def winOK (σ : List Face) : Bool :=
  (faces 3 4).all (fun f => decide (f ∈ σ)) && σ.all (fun f => decide (f ∈ faces 3 4))

/-- Lemma 4.3 (closure), one parity: every window state is inconsistent with each abstraction or
leads to an abstraction of the other parity. -/
def closureCheck (Rfrom Rto : List Abs) (L : List (List Face)) : Bool :=
  L.all fun σ => winOK σ && Rfrom.all fun s => inconsistent s σ || Rto.any fun t => validStep s σ t

/-- Base: every flat state of Q_6 has an abstraction in R0. -/
def baseCheck : Bool :=
  statesQ6.all fun σ => (faces 3 6).all (fun f => decide (f ∈ σ)) && R0.any fun s =>
    (s.order.zip s.order.tail).all (fun xy => before σ (win 3 xy.1) (win 3 xy.2)) &&
    s.adj.all fun xy => nextTo σ (win 3 xy.1) (win 3 xy.2)

/-- Lemma 4.4 (end check): no state of the end window is consistent with an abstraction of odd w. -/
def endCheck : Bool := statesGend.all fun σ => R1.all fun s => inconsistent s σ

theorem closure_even : closureCheck R0 R1 (statesG1.map List.reverse) = true := by decide
theorem closure_odd : closureCheck R1 R0 statesG2 = true := by decide
theorem base_ok : baseCheck = true := by decide
theorem end_ok : endCheck = true := by decide

/-! ### Lemma 4.2 (step) -/

theorem before_lt {q : Face → Int} {σ : List Face} (h : Increasing q σ) {u v : Face}
    (hb : before σ u v = true) : q u < q v := by
  simp only [before, Bool.and_eq_true, decide_eq_true_eq] at hb
  exact incr_idx h hb.1.1 hb.1.2 hb.2

theorem not_inconsistent {q : Face → Int} {σ : List Face} {s : Abs} (hs : Increasing q s.order)
    (hσ : Increasing q σ) : inconsistent s σ = false := by
  rw [inconsistent, Bool.eq_false_iff]
  intro h
  rw [List.any_eq_true] at h
  obtain ⟨xy, hxy, hb⟩ := h
  have h1 := hs xy hxy
  have h2 := before_lt hσ hb
  omega

/-- Lemma 4.2 (iii) as used: a valid successor abstraction describes the extended state. -/
theorem matches_step {w : Nat} (hw : 6 ≤ w) {τ : Heights} {s t : Abs} (hs : Matches τ w s)
    {σ : List Face} (hσ : Increasing (fun f => τ (win (w - 3) f)) σ) (hwin : winOK σ = true)
    (hv : validStep s σ t = true) : Matches τ (w + 1) t := by
  have hwin' := hwin
  simp only [winOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwin'
  have hsh : ∀ f, win (w + 1 - 3) f = win (w - 3) (sh1 f) := by
    intro f; simp only [win, sh1]; refine Prod.ext rfl ?_; dsimp only; omega
  simp only [validStep, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at hv
  obtain ⟨hord, hadj⟩ := hv
  refine ⟨?_, ?_⟩
  · intro xy hxy
    simp only [hsh]
    exact before_lt hσ (hord xy hxy)
  · intro xy hxy z hz
    obtain ⟨hnext, ab, hab, hab'⟩ := hadj xy hxy
    simp only [nextTo, Bool.and_eq_true, decide_eq_true_eq] at hnext
    simp only [decide_eq_true_eq] at hab'
    obtain ⟨⟨⟨ha, hb⟩, hau⟩, hvb⟩ := hab'
    simp only [hsh]
    rw [mem_faces] at hz
    by_cases hzc : w - 3 ≤ z.2
    · -- z is a face of the window: σ lists it
      have hzw : z = win (w - 3) (z.1, z.2 - (w - 3)) := by
        simp only [win]; refine Prod.ext rfl ?_; dsimp only; omega
      have hzσ : (z.1, z.2 - (w - 3)) ∈ σ := hwin'.1 _ (by rw [mem_faces]; dsimp only; omega)
      rw [hzw]
      exact incr_adjacent hσ hnext.1.1 hnext.1.2 hzσ hnext.2
    · -- z is an old face outside the window: it is outside the star-free gap (ab.1, ab.2) of s
      have hz' : z ∈ faces 3 w := by rw [mem_faces]; omega
      have hgap := hs.2 ab hab z hz'
      have h1 := incr_idx_le hσ ha hnext.1.1 hau
      have h2 := incr_idx_le hσ hnext.1.2 hb hvb
      omega

/-! ### Lemma 4.3 (induction) and Lemma 4.4 (end) -/

theorem Assignment.restrict00 (A : Assignment) : A.restrict 0 0 = A := by
  funext k; cases k <;> simp [Assignment.restrict, Crease.shift]

theorem IsFlatState.restrict00 {m n w : Nat} {A : Assignment} {p : Heights}
    (hp : IsFlatState m n A p) (hw : w ≤ n) : IsFlatState m w A p := by
  have h := hp.restrict (r0 := 0) (c0 := 0) (h := m) (w := w) ⟨by omega, by omega⟩
  have e1 : A.restrict 0 0 = A := by
    funext k; cases k <;> simp [Assignment.restrict, Crease.shift]
  have e2 : p.pull (fun f => (f.1 + 0, f.2 + 0)) (decide ((0 + 0) % 2 = 1)) = p := by
    funext f; simp [Heights.pull]
  rw [e1, e2] at h; exact h

/-- Lemma 4.3: every flat state of Q_w (w >= 6) has its abstraction in R. -/
theorem matches_of_flat (w : Nat) (hw : 6 ≤ w) :
    ∀ τ, IsFlatState 3 w Winf τ → ∃ s ∈ Rof w, Matches τ w s := by
  obtain ⟨k, rfl⟩ : ∃ k, w = 6 + k := ⟨w - 6, by omega⟩
  clear hw
  induction k with
  | zero =>
    show ∀ τ, IsFlatState 3 6 Winf τ → ∃ s ∈ Rof 6, Matches τ 6 s
    intro τ hτ
    obtain ⟨σ, hσL, -, hσ⟩ := statesQ6_complete (hτ.congr Q6_eq)
    have hb := base_ok
    simp only [baseCheck, List.all_eq_true, Bool.and_eq_true, List.any_eq_true,
      decide_eq_true_eq] at hb
    obtain ⟨hall, s, hsR, hord, hadj⟩ := hb σ hσL
    refine ⟨s, by simpa [Rof] using hsR, ?_, ?_⟩
    · intro xy hxy; exact before_lt hσ (hord xy hxy)
    · intro xy hxy z hz
      have hn := hadj xy hxy
      simp only [nextTo, Bool.and_eq_true, decide_eq_true_eq] at hn
      exact incr_adjacent hσ hn.1.1 hn.1.2 (hall z hz) hn.2
  | succ k ih =>
    show ∀ τ, IsFlatState 3 (6 + k + 1) Winf τ → ∃ s ∈ Rof (6 + k + 1), Matches τ (6 + k + 1) s
    have hw : 6 ≤ 6 + k := by omega
    generalize 6 + k = w at ih hw ⊢
    intro τ hτ
    obtain ⟨s, hsR, hs⟩ := ih τ (hτ.restrict00 (by omega))
    have hwin := hτ.restrict (r0 := 0) (c0 := w - 3) (h := 3) (w := 4) ⟨by omega, by omega⟩
    have hwin2 := hwin.congr (Winf_window (w - 3) (by omega))
    rcases Nat.mod_two_eq_zero_or_one w with he | ho
    · -- w even: the window starts in an odd column and sees the order upside down
      have e1 : 2 - (w - 3) % 2 = 1 := by omega
      have e2 : decide ((0 + (w - 3)) % 2 = 1) = true := by simp; omega
      rw [e1, e2] at hwin2
      obtain ⟨σ, hσL, -, hσ⟩ := statesG1_complete hwin2
      have hσ' : Increasing (fun f => τ (win (w - 3) f)) σ.reverse := by
        apply incr_reverse
        intro x hx; have := hσ x hx; simpa [Heights.pull, win] using this
      have hc := closure_even
      simp only [closureCheck, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true,
        List.any_eq_true] at hc
      have hsR0 : s ∈ R0 := by simpa [Rof, he] using hsR
      obtain ⟨hwok, hcs⟩ := hc σ.reverse (List.mem_map.2 ⟨σ, hσL, rfl⟩)
      rcases hcs s hsR0 with hi | ⟨t, htR, hv⟩
      · rw [not_inconsistent hs.1 hσ'] at hi; exact absurd hi Bool.false_ne_true
      · exact ⟨t, by simpa [Rof, show (w + 1) % 2 = 1 by omega] using htR,
          matches_step hw hs hσ' hwok hv⟩
    · -- w odd: the window starts in an even column
      have e1 : 2 - (w - 3) % 2 = 2 := by omega
      have e2 : decide ((0 + (w - 3)) % 2 = 1) = false := by simp; omega
      rw [e1, e2] at hwin2
      obtain ⟨σ, hσL, -, hσ⟩ := statesG2_complete hwin2
      have hσ' : Increasing (fun f => τ (win (w - 3) f)) σ := by
        intro x hx; have := hσ x hx; simpa [Heights.pull, win] using this
      have hc := closure_odd
      simp only [closureCheck, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true,
        List.any_eq_true] at hc
      have hsR1 : s ∈ R1 := by simpa [Rof, ho] using hsR
      obtain ⟨hwok, hcs⟩ := hc σ hσL
      rcases hcs s hsR1 with hi | ⟨t, htR, hv⟩
      · rw [not_inconsistent hs.1 hσ'] at hi; exact absurd hi Bool.false_ne_true
      · exact ⟨t, by simpa [Rof, show (w + 1) % 2 = 0 by omega] using htR,
          matches_step hw hs hσ' hwok hv⟩

/-- PROOF.txt Theorem 5.1 for n >= 8 (Lemma 4.4 with the end window = last 4 columns of W_n). -/
theorem W_not_foldable_ge8 (n : Nat) (h8 : 8 ≤ n) (he : n % 2 = 0) : ¬ Foldable 3 n (W n) := by
  rintro ⟨τ, hτ⟩
  have hq : IsFlatState 3 (n - 1) Winf τ := (hτ.restrict00 (w := n - 1) (by omega)).congr (fun k hk => by
    have := W_prefix n k hk; rwa [Assignment.restrict00] at this)
  obtain ⟨s, hsR, hs⟩ := matches_of_flat (n - 1) (by omega) τ hq
  have hsR1 : s ∈ R1 := by simpa [Rof, show (n - 1) % 2 = 1 by omega] using hsR
  have hend := (hτ.restrict (r0 := 0) (c0 := n - 4) (h := 3) (w := 4) ⟨by omega, by omega⟩).congr
    (W_end n h8 he)
  have e2 : decide ((0 + (n - 4)) % 2 = 1) = false := by simp; omega
  rw [e2] at hend
  obtain ⟨σ, hσL, -, hσ⟩ := statesGend_complete hend
  have hσ' : Increasing (fun f => τ (win (n - 1 - 3) f)) σ := by
    intro x hx; have := hσ x hx
    simpa [Heights.pull, win, show n - 1 - 3 = n - 4 by omega] using this
  have hc := end_ok
  simp only [endCheck, List.all_eq_true] at hc
  have hi := hc σ hσL s hsR1
  rw [not_inconsistent hs.1 hσ'] at hi
  exact Bool.false_ne_true hi

end MapFold
