module

public import CriticalTrees.Tree.FoataFuchs.Word

/-!
# The concrete Foata--Fuchs attachment rule

This module specifies the source scan, without assuming that its edges form
a tree. Each word position creates one outgoing edge. A globally new next
label is its target; at a repeat cut or at the word endpoint the target is
the next unused zero-degree label, in ascending original-label order.

Existence of all targets, coverage, reachability, degrees and unique decoding
are proved in `DecodeTree`, `DecodeAttachments` and `DecodeConstruction`.
The decoder is selected there only after existence is established.
-/

@[expose] public section

namespace CriticalTrees.FoataFuchs

variable {n : ℕ}

/-- Number of global repeats through the current position, inclusive.
The next position is excluded: a repeat there starts the next source path. -/
def repeatsThrough (w : Fin (n - 1) → Fin n) (k : Fin (n - 1)) : ℕ :=
  (Finset.univ.filter (fun j => j.val ≤ k.val ∧ IsRepeat w j)).card

/-- An actual next word position, absent at the final word entry. -/
def nextPosition? (k : Fin (n - 1)) : Option (Fin (n - 1)) :=
  if h : k.val + 1 < n - 1 then some ⟨k.val + 1, h⟩ else none

/-- The next word position exists and is globally new. -/
def NextIsNew (w : Fin (n - 1) → Fin n) (k : Fin (n - 1)) : Prop :=
  match nextPosition? k with
  | some j => ¬ IsRepeat w j
  | none => False

/-- The next unused zero-degree label; failure remains visible as `none`. -/
def nextLeaf? (d : Fin n → ℕ) (w : Fin (n - 1) → Fin n)
    (k : Fin (n - 1)) : Option (Fin n) :=
  (Compression.zeroLabels d)[repeatsThrough w k]?

/-- Concrete source edge target, with no arbitrary fallback vertex. -/
def stepTarget (d : Fin n → ℕ) (w : Fin (n - 1) → Fin n)
    (k : Fin (n - 1)) : Option (Fin n) :=
  match nextPosition? k with
  | some j => if IsRepeat w j then nextLeaf? d w k else some (w j)
  | none => nextLeaf? d w k

/-- Source cut locations in zero-based coordinates: initial zero, the sorted
global repeat positions, and the exclusive terminal boundary `n-1`. -/
def pathCuts (w : Fin (n - 1) → Fin n) : List ℕ :=
  [0] ++ ((List.finRange (n - 1)).filter (fun j => decide (IsRepeat w j))).map Fin.val ++
    [n - 1]

/-- The source path `P_(i+1)`, when all its boundaries and terminal leaf exist.
In compressed coordinates its terminal leaf has value `m+i`. -/
def sourcePath? (d : Fin n → ℕ) (w : Fin (n - 1) → Fin n)
    (i : ℕ) : Option (List (Fin n)) :=
  match (pathCuts w)[i]?, (pathCuts w)[i + 1]?, (Compression.zeroLabels d)[i]? with
  | some a, some b, some leaf => some (((List.ofFn w).drop a).take (b - a) ++ [leaf])
  | _, _, _ => none

/-- Exact root and attachment equations of the source decoder.
The empty singleton word uses the genuine unique singleton tree. For larger
sizes the root is the first word label. Actual edges are prescribed at every
successful target; totality and coverage must be proved from valid words. -/
def Decodes {d : Fin n → ℕ} (w : WordSpace d) (T : LabeledTree n) : Prop :=
  (∀ h : n = 1, cast (congrArg LabeledTree h) T = LabeledTree.singleton) ∧
  (∀ h : 2 ≤ n, T.root = w.val ⟨0, by omega⟩) ∧
  ∀ (k : Fin (n - 1)) (v : Fin n), stepTarget d w.val k = some v →
    v ≠ T.root ∧ T.parent v = w.val k

end CriticalTrees.FoataFuchs
