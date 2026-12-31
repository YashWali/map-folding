/-
MapFold: a CNF encoding of "the m x n map with assignment A has a flat state", generated in Lean
(the same clauses as `mapfold.Folder.base_clauses` plus the assignment as unit clauses), and the
soundness theorem `not_foldable_of_cert`: an LRAT refutation of this CNF, checked by Lean's verified
LRAT checker (`Std.Tactic.BVDecide.Reflect.verifyCert`, proved sound in Lean core), proves ¬ Foldable.

Variables: for face indices i < j (index of face (r, c) is r * n + c, N = m * n), variable j + i * N
means "face i is below face j". Clauses are generated only for tuples of pairwise distinct faces;
the guards keep the soundness proof short and never drop a clause of the intended encoding.
-/
import MapFold.Basic
import Std.Tactic.BVDecide

open Std.Sat Std.Tactic.BVDecide.Reflect

namespace MapFold

abbrev Lit := Nat × Bool

def Face.idx (n : Nat) (f : Face) : Nat := f.1 * n + f.2

def faceOfIdx (n : Nat) (i : Nat) : Face := (i / n, i % n)

/-- The literal "face f is below face g" (m x n map, N = m * n). -/
def ltLit (n N : Nat) (f g : Face) : Lit :=
  if f.idx n < g.idx n then (g.idx n + f.idx n * N, true) else (f.idx n + g.idx n * N, false)

def negLit (l : Lit) : Lit := (l.1, !l.2)

/-- Transitivity: f < g and g < h imply f < h. -/
def transClauses (m n : Nat) : List (List Lit) :=
  let F := faces m n; let N := m * n
  F.flatMap fun f => F.flatMap fun g => F.filterMap fun h =>
    if f ≠ g ∧ g ≠ h ∧ f ≠ h then
      some [negLit (ltLit n N f g), negLit (ltLit n N g h), ltLit n N f h]
    else none

/-- (MV) as unit clauses. -/
def mvClauses (m n : Nat) (A : Assignment) : List (List Lit) :=
  (creases m n).filterMap fun k =>
    if k.upFace ≠ k.downFace then
      some [if A k then ltLit n (m * n) k.downFace k.upFace else ltLit n (m * n) k.upFace k.downFace]
    else none

/-- (TT): never a < c < b < d for same-side creases {a, b} and {c, d}. -/
def ttClauses (m n : Nat) : List (List Lit) :=
  let C := creases m n; let N := m * n
  C.flatMap fun k => C.flatMap fun l =>
    if k ≠ l ∧ k.SameSide l then
      ([(k.fst, k.snd), (k.snd, k.fst)].flatMap fun (a, b) =>
        [(l.fst, l.snd), (l.snd, l.fst)].filterMap fun (c, d) =>
          if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then
            some [negLit (ltLit n N a c), negLit (ltLit n N c b), negLit (ltLit n N b d)]
          else none)
    else []

def flatClauses (m n : Nat) (A : Assignment) : List (List Lit) :=
  transClauses m n ++ ttClauses m n ++ mvClauses m n A

def toCNF (cls : List (List Lit)) : CNF Nat := ⟨(cls.map CNF.Clause.ofLiterals).toArray⟩

def flatCNF (m n : Nat) (A : Assignment) : CNF Nat := toCNF (flatClauses m n A)

/-! ### Soundness -/

/-- The assignment of the order variables induced by heights `p`. -/
def assignOf (m n : Nat) (p : Heights) : Nat → Bool := fun v =>
  decide (p (faceOfIdx n (v / (m * n))) < p (faceOfIdx n (v % (m * n))))

def litVal (a : Nat → Bool) (l : Lit) : Bool := a l.1 == l.2

theorem eval_toCNF (a : Nat → Bool) (cls : List (List Lit)) :
    (toCNF cls).eval a = cls.all (fun c => c.any (litVal a)) := by
  simp only [toCNF, CNF.eval, List.all_toArray, List.all_map]
  congr 1; funext c
  simp only [Function.comp, CNF.Clause.eval, CNF.Clause.literals_ofLiterals]; rfl

theorem faceOfIdx_idx {m n : Nat} {f : Face} (hf : f ∈ faces m n) : faceOfIdx n (f.idx n) = f := by
  rw [mem_faces] at hf
  obtain ⟨r, c⟩ := f
  simp only [faceOfIdx, Face.idx] at *
  have hn : 0 < n := by omega
  refine Prod.ext ?_ ?_
  · show (r * n + c) / n = r
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hf.2, Nat.zero_add]
  · show (r * n + c) % n = c
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hf.2]

theorem idx_lt {m n : Nat} {f : Face} (hf : f ∈ faces m n) : f.idx n < m * n := by
  rw [mem_faces] at hf
  simp only [Face.idx]
  have : (f.1 + 1) * n ≤ m * n := Nat.mul_le_mul_right n (by omega)
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

theorem decode_var {m n : Nat} {f g : Face} (hf : f ∈ faces m n) (hg : g ∈ faces m n) :
    faceOfIdx n ((g.idx n + f.idx n * (m * n)) / (m * n)) = f ∧
    faceOfIdx n ((g.idx n + f.idx n * (m * n)) % (m * n)) = g := by
  have hN : 0 < m * n := by have := idx_lt hf; omega
  constructor
  · rw [Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt (idx_lt hg), Nat.zero_add, faceOfIdx_idx hf]
  · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (idx_lt hg), faceOfIdx_idx hg]

/-- The literal "f below g" evaluates to `p f < p g` for distinct faces of a flat state. -/
theorem litVal_ltLit {m n : Nat} {A : Assignment} {p : Heights} (hp : IsFlatState m n A p)
    {f g : Face} (hf : f ∈ faces m n) (hg : g ∈ faces m n) (hfg : f ≠ g) :
    litVal (assignOf m n p) (ltLit n (m * n) f g) = decide (p f < p g) := by
  have hne : p f ≠ p g := fun h => hfg (hp.inj f hf g hg h)
  unfold ltLit litVal assignOf
  split
  · obtain ⟨h1, h2⟩ := decode_var (m := m) hf hg
    simp only [h1, h2, beq_true]
  · obtain ⟨h1, h2⟩ := decode_var (m := m) hg hf
    simp only [h1, h2]
    cases h : decide (p g < p f) <;> simp_all <;> omega

theorem litVal_neg (a : Nat → Bool) (l : Lit) : litVal a (negLit l) = !litVal a l := by
  unfold litVal negLit; cases a l.1 <;> cases l.2 <;> rfl

theorem flatCNF_sat {m n : Nat} {A : Assignment} {p : Heights} (hp : IsFlatState m n A p) :
    (flatCNF m n A).eval (assignOf m n p) = true := by
  rw [flatCNF, eval_toCNF, List.all_eq_true]
  intro c hc
  simp only [flatClauses, List.mem_append] at hc
  rw [List.any_eq_true]
  rcases hc with (hc | hc) | hc
  · -- transitivity
    simp only [transClauses, List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some,
      Option.some.injEq] at hc
    obtain ⟨f, hf, g, hg, h, hh, ⟨hfg, hgh, hfh⟩, rfl⟩ := hc
    by_cases h1 : p f < p g
    · by_cases h2 : p g < p h
      · exact ⟨ltLit n (m * n) f h, by simp, by rw [litVal_ltLit hp hf hh hfh]; simp; omega⟩
      · exact ⟨negLit (ltLit n (m * n) g h), by simp, by rw [litVal_neg, litVal_ltLit hp hg hh hgh]; simp [h2]⟩
    · exact ⟨negLit (ltLit n (m * n) f g), by simp, by rw [litVal_neg, litVal_ltLit hp hf hg hfg]; simp [h1]⟩
  · -- taco-taco
    simp only [ttClauses, List.mem_flatMap] at hc
    obtain ⟨k, hk, l, hl, hc⟩ := hc
    split at hc
    · rename_i hkl
      have hnc := hp.tt k hk l hl hkl.1 hkl.2
      rw [noCross_iff] at hnc
      have hkf := fst_mem hk; have hks := snd_mem hk; have hlf := fst_mem hl; have hls := snd_mem hl
      simp only [List.mem_flatMap, List.mem_cons, List.mem_filterMap, Option.ite_none_right_eq_some,
        Option.some.injEq] at hc
      obtain ⟨⟨a, b⟩, hab, ⟨c', d⟩, hcd, ⟨h1, h2, h3, h4, h5, h6⟩, rfl⟩ := hc
      have key : a ∈ faces m n ∧ b ∈ faces m n ∧ c' ∈ faces m n ∧ d ∈ faces m n ∧
          NoCrossV (p a) (p b) (p c') (p d) := by
        simp only [Prod.mk.injEq, List.not_mem_nil, or_false] at hab hcd
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hkf, hks, hlf, hls, hnc⟩
        · exact ⟨hkf, hks, hls, hlf, noCrossV_swap2.1 hnc⟩
        · exact ⟨hks, hkf, hlf, hls, noCrossV_swap1.1 hnc⟩
        · exact ⟨hks, hkf, hls, hlf, noCrossV_swap2.1 (noCrossV_swap1.1 hnc)⟩
      obtain ⟨ha, hb, hc, hd, hn⟩ := key
      simp only at h1 h2 h3 h4 h5 h6 ⊢
      unfold NoCrossV Between at hn
      by_cases q1 : p a < p c'
      · by_cases q2 : p c' < p b
        · refine ⟨negLit (ltLit n (m * n) b d), by simp, ?_⟩
          rw [litVal_neg, litVal_ltLit hp hb hd h5]; simp; omega
        · refine ⟨negLit (ltLit n (m * n) c' b), by simp, ?_⟩
          rw [litVal_neg, litVal_ltLit hp hc hb (Ne.symm h4)]; simp [q2]
      · refine ⟨negLit (ltLit n (m * n) a c'), by simp, ?_⟩
        rw [litVal_neg, litVal_ltLit hp ha hc h2]; simp [q1]
    · simp at hc
  · -- MV
    simp only [mvClauses, List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq] at hc
    obtain ⟨k, hk, hne, rfl⟩ := hc
    have hmv := hp.mv k hk
    unfold MVOk at hmv
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    cases hA : A k <;> simp only [hA, Bool.false_eq_true, ↓reduceIte] at hmv ⊢
    · rw [litVal_ltLit hp (upFace_mem hk) (downFace_mem hk) hne]; simpa using hmv
    · rw [litVal_ltLit hp (downFace_mem hk) (upFace_mem hk) (Ne.symm hne)]; simpa using hmv

/-- Route (b): an LRAT certificate for the Lean-generated CNF proves non-foldability. -/
theorem not_foldable_of_cert {m n : Nat} {A : Assignment} (cert : String)
    (h : verifyCert (flatCNF m n A) cert = true) : ¬ Foldable m n A := by
  rintro ⟨p, hp⟩
  have := verifyCert_correct _ _ h (assignOf m n p)
  rw [flatCNF_sat hp] at this
  exact Bool.false_ne_true this.symm

/-! ### Complete enumeration of flat states (blocking clauses) -/

/-- `σ` is increasing for the heights `p` (each face lies below the next one). With transitivity,
an increasing list of all faces is the layer order of `p`. -/
def Increasing (p : Heights) (σ : List Face) : Prop := ∀ x ∈ σ.zip σ.tail, p x.1 < p x.2

/-- σ lists faces of the map, adjacent entries distinct. -/
def wellFormed (m n : Nat) (σ : List Face) : Bool :=
  σ.all (fun f => decide (f ∈ faces m n)) && (σ.zip σ.tail).all (fun x => decide (x.1 ≠ x.2))

/-- The clause excluding every state for which σ is increasing. -/
def blockClause (n N : Nat) (σ : List Face) : List Lit :=
  (σ.zip σ.tail).map fun x => negLit (ltLit n N x.1 x.2)

def statesCNF (m n : Nat) (A : Assignment) (L : List (List Face)) : CNF Nat :=
  toCNF (flatClauses m n A ++ (L.filter (wellFormed m n)).map (blockClause n (m * n)))

/-- Route (b), enumeration form: if the flat-state CNF plus one blocking clause per listed order is
refuted by an LRAT certificate, every flat state follows one of the listed orders. -/
theorem states_complete_of_cert {m n : Nat} {A : Assignment} {L : List (List Face)} (cert : String)
    (h : verifyCert (statesCNF m n A L) cert = true) {p : Heights} (hp : IsFlatState m n A p) :
    ∃ σ ∈ L, wellFormed m n σ = true ∧ Increasing p σ := by
  have hu := verifyCert_correct _ _ h (assignOf m n p)
  rw [statesCNF, eval_toCNF, List.all_append] at hu
  have h1 := flatCNF_sat hp
  rw [flatCNF, eval_toCNF] at h1
  rw [h1, Bool.true_and, List.all_eq_false] at hu
  obtain ⟨c, hc, hcf⟩ := hu
  simp only [List.mem_map, List.mem_filter] at hc
  obtain ⟨σ, ⟨hσ, hwf⟩, rfl⟩ := hc
  refine ⟨σ, hσ, hwf, ?_⟩
  intro x hx
  have hwf' := hwf
  simp only [wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf'
  have hx1 : x.1 ∈ σ := (List.of_mem_zip hx).1
  have hx2 : x.2 ∈ σ := List.mem_of_mem_tail (List.of_mem_zip hx).2
  have hval := litVal_ltLit hp (hwf'.1 _ hx1) (hwf'.1 _ hx2) (hwf'.2 x hx)
  simp only [blockClause, List.any_map, List.any_eq_true, Function.comp] at hcf
  refine Classical.byContradiction fun hlt => hcf ⟨x, hx, ?_⟩
  rw [litVal_neg, hval]; simp [hlt]

end MapFold
