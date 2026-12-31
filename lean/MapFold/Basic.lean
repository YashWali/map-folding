/-
MapFold, basic lemmas: membership in `faces`/`creases`, and a transport lemma that gives
Lemma 2.1 (restriction) and Lemma 2.2 (symmetry) of PROOF.txt.
-/
import MapFold.Defs

namespace MapFold

theorem mem_faces {m n : Nat} {f : Face} : f ∈ faces m n ↔ f.1 < m ∧ f.2 < n := by
  obtain ⟨r, c⟩ := f
  simp only [faces, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨r', hr, c', hc, rfl, rfl⟩; exact ⟨hr, hc⟩
  · rintro ⟨hr, hc⟩; exact ⟨r, hr, c, hc, rfl, rfl⟩

theorem mem_creases {m n : Nat} {k : Crease} : k ∈ creases m n ↔ k.Valid m n := by
  cases k with
  | H r c =>
    simp only [creases, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_filterMap,
      Crease.Valid]
    constructor
    · rintro (⟨r', hr, c', hc, h⟩ | ⟨r', hr, c', hc, h⟩)
      · split at h
        · simp only [Option.some.injEq, Crease.H.injEq] at h; omega
        · simp at h
      · split at h <;> simp at h
    · rintro ⟨h1, h2, h3⟩; exact Or.inl ⟨r, h2, c, h3, by simp [h1]⟩
  | V r c =>
    simp only [creases, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_filterMap,
      Crease.Valid]
    constructor
    · rintro (⟨r', hr, c', hc, h⟩ | ⟨r', hr, c', hc, h⟩)
      · split at h <;> simp at h
      · split at h
        · simp only [Option.some.injEq, Crease.V.injEq] at h; omega
        · simp at h
    · rintro ⟨h1, h2, h3⟩; exact Or.inr ⟨r, h1, c, h3, by simp [h2]⟩

theorem fst_mem {m n : Nat} {k : Crease} (hk : k ∈ creases m n) : k.fst ∈ faces m n := by
  rw [mem_creases] at hk; rw [mem_faces]
  cases k <;> simp only [Crease.Valid, Crease.fst] at hk ⊢ <;> omega

theorem snd_mem {m n : Nat} {k : Crease} (hk : k ∈ creases m n) : k.snd ∈ faces m n := by
  rw [mem_creases] at hk; rw [mem_faces]
  cases k <;> simp only [Crease.Valid, Crease.snd] at hk ⊢ <;> omega

/-- The two faces of a crease have opposite orientation. -/
theorem up_fst_snd {m n : Nat} {k : Crease} (hk : k ∈ creases m n) : k.snd.up = !k.fst.up := by
  rw [mem_creases] at hk
  cases k with
  | H r c =>
    simp only [Crease.Valid] at hk
    simp only [Crease.fst, Crease.snd, Face.up]
    have : (r + c) % 2 = 0 ↔ ¬ (r - 1 + c) % 2 = 0 := by omega
    by_cases h : (r + c) % 2 = 0 <;> simp_all
  | V r c =>
    simp only [Crease.Valid] at hk
    simp only [Crease.fst, Crease.snd, Face.up]
    have : (r + c) % 2 = 0 ↔ ¬ (r + (c - 1)) % 2 = 0 := by omega
    by_cases h : (r + c) % 2 = 0 <;> simp_all

theorem fst_ne_snd {m n : Nat} {k : Crease} (hk : k ∈ creases m n) : k.fst ≠ k.snd := by
  intro h; have := up_fst_snd hk; rw [h] at this; cases hh : k.snd.up <;> simp_all

/-! ### Up and down faces -/

theorem upFace_mem_pair (k : Crease) : k.upFace = k.fst ∨ k.upFace = k.snd := by
  unfold Crease.upFace; split <;> simp

theorem downFace_mem_pair (k : Crease) : k.downFace = k.fst ∨ k.downFace = k.snd := by
  unfold Crease.downFace; split <;> simp

theorem upFace_mem {m n : Nat} {k : Crease} (hk : k ∈ creases m n) : k.upFace ∈ faces m n := by
  rcases upFace_mem_pair k with h | h
  · rw [h]; exact fst_mem hk
  · rw [h]; exact snd_mem hk

theorem downFace_mem {m n : Nat} {k : Crease} (hk : k ∈ creases m n) : k.downFace ∈ faces m n := by
  rcases downFace_mem_pair k with h | h
  · rw [h]; exact fst_mem hk
  · rw [h]; exact snd_mem hk

theorem upFace_up {m n : Nat} {k : Crease} (hk : k ∈ creases m n) : k.upFace.up = true := by
  have := up_fst_snd hk
  unfold Crease.upFace; split <;> simp_all

theorem downFace_up {m n : Nat} {k : Crease} (hk : k ∈ creases m n) : k.downFace.up = false := by
  have := up_fst_snd hk
  unfold Crease.downFace; split <;> simp_all

theorem upFace_eq {m n : Nat} {k : Crease} (hk : k ∈ creases m n) {x : Face}
    (hx : x = k.fst ∨ x = k.snd) (hup : x.up = true) : k.upFace = x := by
  have := up_fst_snd hk
  unfold Crease.upFace; rcases hx with rfl | rfl <;> split <;> simp_all

theorem downFace_eq {m n : Nat} {k : Crease} (hk : k ∈ creases m n) {x : Face}
    (hx : x = k.fst ∨ x = k.snd) (hup : x.up = false) : k.downFace = x := by
  have := up_fst_snd hk
  unfold Crease.downFace; rcases hx with rfl | rfl <;> split <;> simp_all

/-! ### Values of the constraints -/

theorem between_comm {x a b : Int} : Between x a b ↔ Between x b a := by
  unfold Between; rw [Int.min_comm, Int.max_comm]

theorem between_neg {x a b : Int} : Between (-x) (-a) (-b) ↔ Between x a b := by
  unfold Between; omega

/-- `NoCross` as a function of the four heights. -/
def NoCrossV (a b c d : Int) : Prop := Between c a b ↔ Between d a b

theorem noCross_iff {p : Heights} {k l : Crease} :
    NoCross p k l ↔ NoCrossV (p k.fst) (p k.snd) (p l.fst) (p l.snd) := Iff.rfl

theorem noCrossV_swap1 {a b c d : Int} : NoCrossV a b c d ↔ NoCrossV b a c d := by
  unfold NoCrossV; rw [@between_comm c, @between_comm d]

theorem noCrossV_swap2 {a b c d : Int} : NoCrossV a b c d ↔ NoCrossV a b d c := by
  unfold NoCrossV; exact Iff.comm

theorem noCrossV_neg {a b c d : Int} : NoCrossV (-a) (-b) (-c) (-d) ↔ NoCrossV a b c d := by
  unfold NoCrossV; rw [between_neg, between_neg]

/-! ### Transport -/

/-- Heights pulled back along a face map, reversed if `flip`. -/
def Heights.pull (p : Heights) (φ : Face → Face) (flip : Bool) : Heights :=
  fun f => if flip then - p (φ f) else p (φ f)

/-- The two faces of `k'` are the images of the two faces of `k`, in some order. -/
def FacesMatch (φ : Face → Face) (k k' : Crease) : Prop :=
  (φ k.fst = k'.fst ∧ φ k.snd = k'.snd) ∨ (φ k.fst = k'.snd ∧ φ k.snd = k'.fst)

/-- Transport of flat states along a map of faces `φ` and creases `ψ` from an m' x n' map into an
m x n map that preserves incidence, the same-side relation, and either preserves (`flip = false`) or
reverses (`flip = true`) the orientation of every face. -/
theorem IsFlatState.transport {m n m' n' : Nat} {A : Assignment} {p : Heights}
    (hp : IsFlatState m n A p) (φ : Face → Face) (ψ : Crease → Crease) (flip : Bool)
    (hφ : ∀ f ∈ faces m' n', φ f ∈ faces m n)
    (hφinj : ∀ f ∈ faces m' n', ∀ g ∈ faces m' n', φ f = φ g → f = g)
    (hψ : ∀ k ∈ creases m' n', ψ k ∈ creases m n)
    (hψinj : ∀ k ∈ creases m' n', ∀ l ∈ creases m' n', ψ k = ψ l → k = l)
    (hmatch : ∀ k ∈ creases m' n', FacesMatch φ k (ψ k))
    (hup : ∀ f ∈ faces m' n', (φ f).up = (f.up != flip))
    (hside : ∀ k ∈ creases m' n', ∀ l ∈ creases m' n', (ψ k).SameSide (ψ l) ↔ k.SameSide l) :
    IsFlatState m' n' (fun k => A (ψ k)) (p.pull φ flip) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f hf g hg h
    apply hφinj f hf g hg
    apply hp.inj _ (hφ f hf) _ (hφ g hg)
    unfold Heights.pull at h; cases flip <;> simp_all
  · intro k hk
    have hmv := hp.mv (ψ k) (hψ k hk)
    have hk' := hψ k hk
    have hu := hup _ (upFace_mem hk)
    have hd := hup _ (downFace_mem hk)
    rw [upFace_up hk] at hu
    rw [downFace_up hk] at hd
    have hpu : φ k.upFace = (ψ k).fst ∨ φ k.upFace = (ψ k).snd := by
      rcases upFace_mem_pair k with h | h <;> rw [h] <;> rcases hmatch k hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp [h1, h2]
    have hpd : φ k.downFace = (ψ k).fst ∨ φ k.downFace = (ψ k).snd := by
      rcases downFace_mem_pair k with h | h <;> rw [h] <;> rcases hmatch k hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp [h1, h2]
    unfold MVOk at hmv ⊢
    unfold Heights.pull
    cases flip with
    | false =>
      simp only [Bool.bne_false] at hu hd
      rw [upFace_eq hk' hpu hu, downFace_eq hk' hpd hd] at hmv
      simpa using hmv
    | true =>
      simp only [Bool.bne_true, Bool.not_true, Bool.not_false] at hu hd
      rw [upFace_eq hk' hpd hd, downFace_eq hk' hpu hu] at hmv
      cases hA : A (ψ k) <;> simp_all <;> omega
  · intro k hk l hl hkl hkls
    have hnc := hp.tt (ψ k) (hψ k hk) (ψ l) (hψ l hl)
      (fun h => hkl (hψinj k hk l hl h)) ((hside k hk l hl).2 hkls)
    rw [noCross_iff] at hnc ⊢
    unfold Heights.pull
    have key : NoCrossV (p (φ k.fst)) (p (φ k.snd)) (p (φ l.fst)) (p (φ l.snd)) := by
      rcases hmatch k hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hmatch l hl with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        rw [h1, h2, h3, h4]
      · exact hnc
      · exact noCrossV_swap2.1 hnc
      · exact noCrossV_swap1.1 hnc
      · exact noCrossV_swap2.1 (noCrossV_swap1.1 hnc)
    cases flip
    · simpa using key
    · simpa using noCrossV_neg.2 key

theorem Foldable.transport {m n m' n' : Nat} {A : Assignment} (h : Foldable m n A)
    (φ : Face → Face) (ψ : Crease → Crease) (flip : Bool)
    (hφ : ∀ f ∈ faces m' n', φ f ∈ faces m n)
    (hφinj : ∀ f ∈ faces m' n', ∀ g ∈ faces m' n', φ f = φ g → f = g)
    (hψ : ∀ k ∈ creases m' n', ψ k ∈ creases m n)
    (hψinj : ∀ k ∈ creases m' n', ∀ l ∈ creases m' n', ψ k = ψ l → k = l)
    (hmatch : ∀ k ∈ creases m' n', FacesMatch φ k (ψ k))
    (hup : ∀ f ∈ faces m' n', (φ f).up = (f.up != flip))
    (hside : ∀ k ∈ creases m' n', ∀ l ∈ creases m' n', (ψ k).SameSide (ψ l) ↔ k.SameSide l) :
    Foldable m' n' (fun k => A (ψ k)) := by
  obtain ⟨p, hp⟩ := h
  exact ⟨_, hp.transport φ ψ flip hφ hφinj hψ hψinj hmatch hup hside⟩

end MapFold

namespace MapFold

/-- Soundness of the executable checker. -/
theorem foldable_of_checkOrder {m n : Nat} {A : Assignment} {order : List Face}
    (h : checkOrder m n A order = true) : Foldable m n A := by
  simp only [checkOrder, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨_, h.2⟩

end MapFold
