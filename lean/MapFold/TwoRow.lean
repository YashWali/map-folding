/-
MapFold phase 3: the 2 x n counts of OEIS A403307 ("number of mountain-valley assignments of the creases
of a 2 X n map that fold flat"), certified per n.

Statement. An assignment of the 2 x n map is encoded by a mask `k < 2 ^ (3n - 2)`: bit `bitIdx n cr` of `k`
is the label of crease `cr` (1 = mountain). `bitIdx` numbers the creases in the order of the list
`creases 2 n` (H 1 0 .. H 1 (n-1), then V 0 1 .. V 0 (n-1), then V 1 1 .. V 1 (n-1)), so the masks are in
bijection with the assignments of the map (`bitIdx_perm` in TwoRowMain.lean, kernel check for n < 12).
`foldCount n` counts the masks whose assignment is `Foldable` (Defs.lean); `nonFoldCount n` counts those
that are `MaekawaValid` and not `Foldable`. Both are classical counts, nothing computable in them.

Proof route (per n, one `native_decide` of the Bool function `certify`, soundness `certify_sound` proved
here; the per-n theorems are in TwoRowSmall.lean (n = 0..8) and TwoRow9/10/11.lean):
* every assignment is mapped to the least mask in its orbit under column mirror x row mirror x M/V
  complement (`canon`; Lemma 2.2, `foldable_symA`);
* foldable: the orbit representative has a layer order in the data file, checked by `checkOrder`;
* not foldable, one of
  - some interior vertex violates Maekawa (`foldable_maekawa`, from the 2 x 2 case `maekawa22`, proved
    by the kernel, plus Lemma 2.1);
  - the left or the right 2 x (n-1) sub-map is not foldable (Lemma 2.1, and the result for n - 1);
  - the orbit representative has an LRAT refutation of `flatCNF 2 n` in the data file (`verifyCert`).
The Bool check runs over all `2 ^ (3n - 2)` masks; untrusted data (orders, certificates, parsing) can only
make it fail. Data: certs/tworow/fold<n>.txt, cert<n>.txt, written by scripts/gen_tworow.py. The library
is built with `precompileModules = true` (lakefile.toml) so that `certify` runs as native code.
-/
import MapFold.Cnf
import MapFold.Symmetry
import Std.Data.HashSet

open Std.Sat Std.Tactic.BVDecide.Reflect

namespace MapFold
namespace TwoRow

/-! ### Encoding of assignments and the count -/

/-- Number of creases of the 2 x n map. -/
def E (n : Nat) : Nat := 3 * n - 2

/-- Bit position of a crease of the 2 x n map (its index in `creases 2 n`). -/
def bitIdx (n : Nat) : Crease → Nat
  | .H _ c => c
  | .V r c => n + r * (n - 1) + (c - 1)

/-- The assignment with mask `k`. -/
def decode (n k : Nat) : Assignment := fun cr => k.testBit (bitIdx n cr)

/-- Classical count of the `k < N` with `P k`. -/
noncomputable def natCount (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | N + 1 => natCount P N + (open Classical in if P N then 1 else 0)

/-- The number of flat-foldable mountain-valley assignments of the 2 x n map (A403307). -/
noncomputable def foldCount (n : Nat) : Nat :=
  natCount (fun k => Foldable 2 n (decode n k)) (2 ^ E n)

/-- The number of Maekawa-valid assignments of the 2 x n map that do not fold (the second %F line of
OEIS A403307). -/
noncomputable def nonFoldCount (n : Nat) : Nat :=
  natCount (fun k => MaekawaValid 2 n (decode n k) ∧ ¬ Foldable 2 n (decode n k)) (2 ^ E n)

/-! ### Loops with lemmas -/

/-- `c i && c (i+1) && ... && c (i+f-1)`, tail recursive. -/
def allFrom (c : Nat → Bool) (i : Nat) : (f : Nat) → Bool
  | 0 => true
  | f + 1 => c i && allFrom c (i + 1) f

theorem allFrom_spec {c : Nat → Bool} : ∀ {f i : Nat}, allFrom c i f = true →
    ∀ k, i ≤ k → k < i + f → c k = true
  | 0, _, _, k, h1, h2 => by omega
  | f + 1, i, h, k, h1, h2 => by
    simp only [allFrom, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with e | lt
    · subst e; exact h.1
    · exact allFrom_spec h.2 k (by omega) (by omega)

theorem allFrom_of_forall {c : Nat → Bool} : ∀ {f i : Nat},
    (∀ k, i ≤ k → k < i + f → c k = true) → allFrom c i f = true
  | 0, _, _ => rfl
  | f + 1, i, h => by
    simp only [allFrom, Bool.and_eq_true]
    exact ⟨h i (Nat.le_refl _) (by omega), allFrom_of_forall fun k h1 h2 => h k (by omega) (by omega)⟩

/-- Number of `k` in `[i, i + f)` with `c k`, plus `acc`; tail recursive. -/
def countFrom (c : Nat → Bool) (i acc : Nat) : (f : Nat) → Nat
  | 0 => acc
  | f + 1 => countFrom c (i + 1) (if c i then acc + 1 else acc) f

theorem countFrom_succ (c : Nat → Bool) : ∀ (f i acc : Nat),
    countFrom c i acc (f + 1) = countFrom c i acc f + (if c (i + f) then 1 else 0)
  | 0, i, acc => by simp [countFrom]; split <;> rfl
  | f + 1, i, acc => by
    rw [countFrom, countFrom_succ c f (i + 1), countFrom]
    rw [show i + 1 + f = i + (f + 1) by omega]

theorem natCount_eq {P : Nat → Prop} {c : Nat → Bool} :
    ∀ {N : Nat}, (∀ k < N, P k ↔ c k = true) → natCount P N = countFrom c 0 0 N
  | 0, _ => rfl
  | N + 1, h => by
    rw [natCount, countFrom_succ, natCount_eq (fun k hk => h k (by omega)), Nat.zero_add]
    have hN := h N (by omega)
    by_cases hc : c N = true
    · simp [hc, hN.2 hc]
    · have : ¬ P N := fun hp => hc (hN.1 hp)
      simp [hc, this]

/-! ### Maekawa from the 2 x 2 map -/

/-- Parity condition at the interior vertex (1, c) of a 2-row map. -/
def vertexOk (A : Assignment) (c : Nat) : Bool :=
  ((A (.H 1 (c - 1))).toNat + (A (.H 1 c)).toNat + (A (.V 0 c)).toNat + (A (.V 1 c)).toNat) % 2 == 1

/-- Maekawa's condition on the 2 x n map, as a loop. -/
def maekB (n : Nat) (A : Assignment) : Bool := allFrom (vertexOk A) 1 (n - 1)

/-- `maekB n (decode n k)` computed on the bits of `k` directly (definitionally equal). -/
def maekK (n k : Nat) : Bool :=
  allFrom (fun c => ((k.testBit (c - 1)).toNat + (k.testBit c).toNat + (k.testBit (n + 0 * (n - 1) + (c - 1))).toNat +
    (k.testBit (n + 1 * (n - 1) + (c - 1))).toNat) % 2 == 1) 1 (n - 1)

theorem maekK_eq (n k : Nat) : maekK n k = maekB n (decode n k) := rfl

/-- Maekawa for the 2 x 2 map, by the kernel: a flat state forces an odd number of mountains. -/
theorem maekawa22 {A : Assignment} (h : Foldable 2 2 A) : vertexOk A 1 = true := by
  obtain ⟨p, hp⟩ := h
  have m1 := hp.mv (.H 1 0) (by decide)
  have m2 := hp.mv (.H 1 1) (by decide)
  have m3 := hp.mv (.V 0 1) (by decide)
  have m4 := hp.mv (.V 1 1) (by decide)
  have t1 := hp.tt (.H 1 0) (by decide) (.H 1 1) (by decide) (by decide) (by decide)
  have t2 := hp.tt (.V 0 1) (by decide) (.V 1 1) (by decide) (by decide) (by decide)
  have i1 := hp.inj (0, 0) (by decide) (1, 1) (by decide)
  have i2 := hp.inj (0, 1) (by decide) (1, 0) (by decide)
  simp only [MVOk, NoCross, Between, Crease.upFace, Crease.downFace, Crease.fst, Crease.snd,
    Face.up] at m1 m2 m3 m4 t1 t2
  simp only [vertexOk]
  cases hA1 : A (.H 1 0) <;> cases hA2 : A (.H 1 1) <;> cases hA3 : A (.V 0 1) <;>
    cases hA4 : A (.V 1 1) <;> simp_all <;> omega

theorem maekB_iff {n : Nat} {A : Assignment} : maekB n A = true ↔ MaekawaValid 2 n A := by
  constructor
  · intro h r h1 h2 c h3 h4
    obtain rfl : r = 1 := by omega
    have := allFrom_spec h c h3 (by omega)
    simpa [vertexOk] using this
  · intro h
    apply allFrom_of_forall
    intro c h1 h2
    have := h 1 (Nat.le_refl 1) (by omega) c h1 (by omega)
    simpa [vertexOk] using this

/-- Lemma 2.3 of PROOF.txt for 2-row maps: a foldable assignment satisfies Maekawa's condition. -/
theorem foldable_maekawa {n : Nat} {A : Assignment} (h : Foldable 2 n A) : maekB n A = true := by
  apply allFrom_of_forall
  intro c h1 h2
  have h22 := maekawa22 (h.restrict (r0 := 0) (c0 := c - 1) (h := 2) (w := 2) ⟨by omega, by omega⟩)
  simp only [vertexOk, Assignment.restrict, Crease.shift] at h22 ⊢
  have e1 : 1 + (c - 1) = c := by omega
  have e2 : 0 + (c - 1) = c - 1 := by omega
  simpa [e1, e2] using h22

/-! ### Symmetries -/

structure Sym where
  cf : Bool
  rf : Bool
  cp : Bool
  deriving Repr

def syms : List Sym :=
  [⟨false, false, false⟩, ⟨true, false, false⟩, ⟨false, true, false⟩, ⟨true, true, false⟩,
   ⟨false, false, true⟩, ⟨true, false, true⟩, ⟨false, true, true⟩, ⟨true, true, true⟩]

def symC (n : Nat) (g : Sym) (cr : Crease) : Crease :=
  let c1 := if g.cf then colFlipC n cr else cr
  if g.rf then rowFlipC 2 c1 else c1

/-- Image of an assignment under a symmetry. -/
def symA (n : Nat) (g : Sym) (A : Assignment) : Assignment := fun cr => xor g.cp (A (symC n g cr))

theorem foldable_symA {n : Nat} {g : Sym} {A : Assignment} :
    Foldable 2 n (symA n g A) ↔ Foldable 2 n A := by
  obtain ⟨cf, rf, cp⟩ := g
  have hc : ∀ B : Assignment, Foldable 2 n (fun cr => xor cp (B cr)) ↔ Foldable 2 n B := by
    intro B; cases cp
    · simp only [Bool.false_xor]
    · simp only [Bool.true_xor]; exact foldable_compl_iff
  have hr : ∀ B : Assignment, Foldable 2 n (fun cr => B (if rf then rowFlipC 2 cr else cr)) ↔
      Foldable 2 n B := by
    intro B; cases rf
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte]; exact foldable_rowFlip_iff
  have hf : ∀ B : Assignment, Foldable 2 n (fun cr => B (if cf then colFlipC n cr else cr)) ↔
      Foldable 2 n B := by
    intro B; cases cf
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte]; exact foldable_colFlip_iff
  unfold symA symC
  exact (hc _).trans ((hf (fun cr => A (if rf then rowFlipC 2 cr else cr))).trans (hr A))

/-- Mask of an assignment of the 2 x n map. -/
def encode (n : Nat) (A : Assignment) : Nat :=
  (creases 2 n).foldl (fun acc cr => if A cr then acc + 2 ^ bitIdx n cr else acc) 0

/-- The two assignments agree on the creases of the 2 x n map. -/
def agreeB (n : Nat) (A B : Assignment) : Bool := (creases 2 n).all fun cr => A cr == B cr

theorem agree_spec {n : Nat} {A B : Assignment} (h : agreeB n A B = true) :
    ∀ k ∈ creases 2 n, A k = B k := by
  intro k hk
  simp only [agreeB, List.all_eq_true, beq_iff_eq] at h
  exact h k hk

/-- Least mask in the orbit of `k`, with a symmetry that maps `decode n k` to it. -/
def canon (n k : Nat) : Nat × Sym :=
  let A := decode n k
  syms.foldl (fun best g =>
    let v := encode n (symA n g A)
    if v < best.1 then (v, g) else best) (encode n A, ⟨false, false, false⟩)

/-! ### Data and the per-n check -/

structure Data where
  /-- orbit representatives that fold, each with a bottom-to-top layer order -/
  fold : List (Nat × List Face)
  /-- orbit representatives that are minimal non-foldable, each with an LRAT refutation of `flatCNF` -/
  cert : List (Nat × String)

def Data.foldSet (D : Data) : Std.HashSet Nat := Std.HashSet.ofList (D.fold.map (·.1))
def Data.certSet (D : Data) : Std.HashSet Nat := Std.HashSet.ofList (D.cert.map (·.1))

/-- All layer orders of the data are flat states. -/
def foldOK (n : Nat) (D : Data) : Bool := D.fold.all fun x => checkOrder 2 n (decode n x.1) x.2

/-- All certificates of the data are LRAT refutations. -/
def certOK (n : Nat) (D : Data) : Bool := D.cert.all fun x => verifyCert (flatCNF 2 n (decode n x.1)) x.2

/-- The decision: `k`'s orbit representative has a checked layer order. -/
def clsWith (n : Nat) (S : Std.HashSet Nat) (k : Nat) : Bool :=
  maekK n k &&
    (S.contains (canon n k).1 && agreeB n (decode n (canon n k).1) (symA n (canon n k).2 (decode n k)))

/-- Mask of the 2 x (n-1) sub-map at column c0. -/
def subMask (n k c0 : Nat) : Nat := encode (n - 1) ((decode n k).restrict 0 c0)

/-- `k`'s left (c0 = 0) or right (c0 = 1) 2 x (n-1) sub-map is classified as not foldable at n - 1. -/
def restrictNF (n : Nat) (Sp : Std.HashSet Nat) (k c0 : Nat) : Bool :=
  decide (2 ≤ n) &&
    (decide (subMask n k c0 < 2 ^ E (n - 1)) && !clsWith (n - 1) Sp (subMask n k c0) &&
      agreeB (n - 1) (decode (n - 1) (subMask n k c0)) ((decode n k).restrict 0 c0))

/-- Evidence that `k` does not fold. -/
def nfWith (n : Nat) (Sp C : Std.HashSet Nat) (k : Nat) : Bool :=
  !maekK n k || restrictNF n Sp k 0 || restrictNF n Sp k 1 ||
    (C.contains (canon n k).1 && agreeB n (decode n (canon n k).1) (symA n (canon n k).2 (decode n k)))

/-- The whole certificate for size n, with the claimed count `a`. -/
def certify (n : Nat) (D Dp : Data) (a b : Nat) : Bool :=
  foldOK n D && certOK n D &&
    (let S := D.foldSet
     let Sp := Dp.foldSet
     let C := D.certSet
     allFrom (fun k => !maekK n k || clsWith n S k || nfWith n Sp C k) 0 (2 ^ E n) &&
       countFrom (clsWith n S) 0 0 (2 ^ E n) == a &&
       countFrom (fun k => maekK n k && !clsWith n S k) 0 0 (2 ^ E n) == b)

/-- `c` decides foldability of the masks of size n. -/
def Sound (n : Nat) (c : Nat → Bool) : Prop := ∀ k < 2 ^ E n, Foldable 2 n (decode n k) ↔ c k = true

/-! ### Soundness -/

theorem mem_of_contains {l : List Nat} {x : Nat}
    (h : (Std.HashSet.ofList l).contains x = true) : x ∈ l := by
  rw [Std.HashSet.contains_ofList] at h
  simpa using h

theorem foldable_of_rep {n : Nat} {A : Assignment} {rep : Nat} {g : Sym}
    (hrep : Foldable 2 n (decode n rep)) (hag : agreeB n (decode n rep) (symA n g A) = true) :
    Foldable 2 n A :=
  foldable_symA.1 (hrep.congr (agree_spec hag))

theorem not_foldable_of_rep {n : Nat} {A : Assignment} {rep : Nat} {g : Sym}
    (hrep : ¬ Foldable 2 n (decode n rep)) (hag : agreeB n (decode n rep) (symA n g A) = true) :
    ¬ Foldable 2 n A := fun h =>
  hrep ((foldable_symA.2 h).congr fun k hk => (agree_spec hag k hk).symm)

theorem clsWith_sound {n : Nat} {D : Data} (hD : foldOK n D = true) {k : Nat}
    (h : clsWith n D.foldSet k = true) : Foldable 2 n (decode n k) := by
  simp only [clsWith, Bool.and_eq_true] at h
  obtain ⟨-, hc, hag⟩ := h
  have hm := mem_of_contains hc
  obtain ⟨⟨r, ord⟩, hx, hr⟩ := List.mem_map.1 hm
  simp only at hr
  rw [← hr] at hag
  simp only [foldOK, List.all_eq_true] at hD
  have h1 : checkOrder 2 n (decode n r) ord = true := hD _ hx
  exact foldable_of_rep (foldable_of_checkOrder h1) hag

theorem certSet_sound {n : Nat} {D : Data} (hD : certOK n D = true) {rep : Nat}
    (h : D.certSet.contains rep = true) : ¬ Foldable 2 n (decode n rep) := by
  have hm := mem_of_contains h
  obtain ⟨⟨r, cert⟩, hx, hr⟩ := List.mem_map.1 hm
  simp only at hr; subst hr
  simp only [certOK, List.all_eq_true] at hD
  exact not_foldable_of_cert cert (hD _ hx)

theorem restrictNF_sound {n : Nat} {Dp : Data} {k c0 : Nat} (hc0 : c0 ≤ 1)
    (hp : 2 ≤ n → Sound (n - 1) (clsWith (n - 1) Dp.foldSet))
    (h : restrictNF n Dp.foldSet k c0 = true) : ¬ Foldable 2 n (decode n k) := by
  simp only [restrictNF, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨hn, ⟨hlt, hcls⟩, hag⟩ := h
  intro hf
  have hsub := hf.restrict (r0 := 0) (c0 := c0) (h := 2) (w := n - 1) ⟨by omega, by omega⟩
  have := (hp hn _ hlt).1 (hsub.congr fun x hx => (agree_spec hag x hx).symm)
  rw [hcls] at this; exact Bool.false_ne_true this

theorem nfWith_sound {n : Nat} {D Dp : Data} (hD : certOK n D = true)
    (hp : 2 ≤ n → Sound (n - 1) (clsWith (n - 1) Dp.foldSet)) {k : Nat}
    (h : nfWith n Dp.foldSet D.certSet k = true) : ¬ Foldable 2 n (decode n k) := by
  simp only [nfWith, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at h
  rcases h with ((hm | hl) | hr) | ⟨hc, hag⟩
  · intro hf; rw [maekK_eq, foldable_maekawa hf] at hm; exact Bool.false_ne_true hm.symm
  · exact restrictNF_sound (Nat.zero_le 1) hp hl
  · exact restrictNF_sound (Nat.le_refl 1) hp hr
  · exact not_foldable_of_rep (certSet_sound hD hc) hag

/-- Soundness of `certify`: the decision procedure is exact for size n, `a` foldable assignments, and `b`
Maekawa-valid assignments that do not fold. -/
theorem certify_sound {n : Nat} {D Dp : Data} {a b : Nat}
    (hp : 2 ≤ n → Sound (n - 1) (clsWith (n - 1) Dp.foldSet)) (h : certify n D Dp a b = true) :
    Sound n (clsWith n D.foldSet) ∧ foldCount n = a ∧ nonFoldCount n = b := by
  simp only [certify, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hF, hC⟩, ⟨hall, hcount⟩, hnf⟩ := h
  have hs : Sound n (clsWith n D.foldSet) := by
    intro k hk
    refine ⟨fun hf => ?_, clsWith_sound hF⟩
    have := allFrom_spec hall k (Nat.zero_le _) (by omega)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at this
    rcases this with (h1 | h1) | h1
    · rw [maekK_eq, foldable_maekawa hf] at h1; exact absurd h1 (by decide)
    · exact h1
    · exact absurd hf (nfWith_sound hC hp h1)
  refine ⟨hs, by rw [foldCount, natCount_eq hs]; exact hcount, ?_⟩
  rw [nonFoldCount, natCount_eq (c := fun k => maekK n k && !clsWith n D.foldSet k)]
  · exact hnf
  · intro k hk
    rw [Bool.and_eq_true, Bool.not_eq_true', maekK_eq, maekB_iff]
    have := hs k hk
    cases hc : clsWith n D.foldSet k <;> simp_all

/-! ### The encoding is a bijection between masks and assignments -/

/-- The bit positions of the creases of the 2 x n map are exactly 0 .. 3n-3, each once. -/
def bitIdxPerm (n : Nat) : Bool := (creases 2 n).map (bitIdx n) == List.range (E n)

/-! ### Data parsing (untrusted: a wrong parse can only make `certify` fail) -/

/-- Fold file: one line per representative, `mask f_0 f_1 ... f_{2n-1}` (face index r * n + c, bottom
first). Cert file: blocks `# mask` followed by the LRAT lines. -/
def parseData (n : Nat) (foldTxt certTxt : String) : Data :=
  let fold := (foldTxt.splitOn "\n").filterMap fun line =>
    match (line.splitOn " ").filter (· ≠ "") with
    | [] => none
    | m :: fs => some (m.toNat!, fs.map fun s => let i := s.toNat!; (i / n, i % n))
  let cert := ((certTxt.splitOn "# ").drop 1).map fun blk =>
    match blk.splitOn "\n" with
    | [] => (0, "")
    | m :: rest => (m.trimAscii.toString.toNat!, "\n".intercalate rest)
  ⟨fold, cert⟩

end TwoRow
end MapFold
