/-
MapFold: the 3-row family W_n (PROOF.txt Definition 5.0) and the 3 x 3 obstruction.
-/
import MapFold.Defs

namespace MapFold

/-- W_n (n even >= 4), PROOF.txt Definition 5.0 / `family_minimality.W_explicit`.
Vertical line x = c, row r: row 0 is M iff c ∈ {1, n-1}; row 1 is M iff c = 1; row 2 is all V.
Horizontal line y = r, column c: V if c ∈ {0, n-1}; otherwise on y = 1, M iff c is odd, and on
y = 2, M iff c is even. -/
def W (n : Nat) : Assignment
  | .V r c => (r == 0 && (c == 1 || c == n - 1)) || (r == 1 && c == 1)
  | .H r c => if c == 0 || c == n - 1 then false else if r == 1 then c % 2 == 1 else c % 2 == 0

/-- Assignment with the listed creases as mountains, all others valleys. -/
def Assignment.ofMountains (ms : List Crease) : Assignment := fun k => ms.contains k

/-- The 3 x 3 minimal obstruction found by the census (mask 801 in mapfold.py's crease order). -/
def obs33 : Assignment := Assignment.ofMountains [.H 1 0, .H 2 2, .V 2 1, .V 0 2]

end MapFold

namespace MapFold

/-! ### Explicit flat states of the four maximal proper sub-rectangles of W_n (PROOF.txt Lemma 6.1)

Sort keys in original W_n coordinates (row r, column c), copied from `family_minimality.py`
(`key_right_deleted`, `key_left_deleted`, `key_rows01`, `key_rows12`); the order is bottom to top,
keys compared lexicographically (a proper prefix is smaller, as for Python tuples). -/

def keyRightDeleted (_n r c : Int) : List Int :=
  if r == 2 && c == 0 then [0]
  else if r == 0 then (if c == 0 then [1, 2, 0] else if c % 2 == 0 then [1, 0, c] else [1, 1, -c])
  else if r == 1 then (if c == 0 then [2, 0, 0] else if c % 2 == 1 then [2, 1, c] else [2, 2, -c])
  else (if c % 2 == 0 then [3, 0, c] else [3, 1, -c])

def keyLeftDeleted (n r c : Int) : List Int :=
  if r == 2 then (if c % 2 == 1 then [0, 0, -c] else [0, 1, c])
  else if r == 1 then (if c == n - 1 then [3] else if c % 2 == 0 then [1, 0, -c] else [1, 1, c])
  else (if c == n - 1 then [2, 2, 0] else if c % 2 == 1 then [2, 0, -c] else [2, 1, c])

def keyRows01 (n r c : Int) : List Int :=
  if r == 1 && c == n - 1 then [0]
  else if r == 0 then
    (if c == n - 1 then [1] else if c == 0 then [2, 2] else if c == 1 then [2, 1]
     else if c % 2 == 0 then [2, 0, -c] else [2, 3, c])
  else (if c == 0 then [3, 1] else if c == 1 then [3, 2] else if c % 2 == 1 then [3, 0, -c] else [3, 3, c])

def keyRows12 (_n r c : Int) : List Int :=
  if r == 2 then (if c == 0 then [3] else if c % 2 == 1 then [0, 0, c] else [0, 1, -c])
  else (if c == 0 then [2] else if c % 2 == 0 then [1, 0, c] else [1, 1, -c])

/-- Lexicographic `<` on keys. -/
def lexLt : List Int → List Int → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a < b || (a == b && lexLt as bs)

/-- Insertion sort (structural recursion, so that the kernel can evaluate it). -/
def insertBy {α : Type} (lt : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if lt y x then y :: insertBy lt x ys else x :: y :: ys

def isort {α : Type} (lt : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => insertBy lt x (isort lt xs)

/-- Bottom-to-top order of the faces of the h x w sub-rectangle at (r0, c0) of W_n, sorted by `key`
(evaluated in W_n coordinates), written in the sub-rectangle's own coordinates. -/
def keyOrder (key : Int → Int → Int → List Int) (n r0 c0 h w : Nat) : List Face :=
  isort (fun f g => lexLt (key n (f.1 + r0) (f.2 + c0)) (key n (g.1 + r0) (g.2 + c0))) (faces h w)

/-- The four maximal proper sub-rectangles of W_n with their orders (Lemma 6.1). -/
def lemma61Checks (n : Nat) : Bool :=
  checkOrder 3 (n - 1) ((W n).restrict 0 0) (keyOrder keyRightDeleted n 0 0 3 (n - 1)) &&
  checkOrder 3 (n - 1) ((W n).restrict 0 1) (keyOrder keyLeftDeleted n 0 1 3 (n - 1)) &&
  checkOrder 2 n ((W n).restrict 0 0) (keyOrder keyRows01 n 0 0 2 n) &&
  checkOrder 2 n ((W n).restrict 1 0) (keyOrder keyRows12 n 1 0 2 n)

end MapFold
