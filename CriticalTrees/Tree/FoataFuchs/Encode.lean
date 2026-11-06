module

public import CriticalTrees.Tree.FoataFuchs.DecodeConstruction
public import CriticalTrees.Tree.FoataFuchs.WordMeasure

/-!
# The concrete source inverse of the Foata--Fuchs decoder

Visit the zero-degree labels in increasing order. The explored set is the root
and all root paths to previously visited leaves. Filter the current root path
to its unexplored vertices and record their parents. This is the path from
the deepest explored ancestor to the current leaf, with its leaf omitted.
The subsequent encoder modules prove length, multiplicity and this path
characterization, construct the actual word, and prove both inverse identities.
`EncodeBijection` packages the actual equivalence and uniform measure transport.
-/

@[expose] public section

namespace CriticalTrees.FoataFuchs

variable {n : ℕ}

/-- The genuine root-to-vertex chain, built from actual parent iterates. -/
noncomputable def rootPath (T : LabeledTree n) (v : Fin n) : List (Fin n) :=
  (List.ofFn (fun i : Fin (T.depth v + 1) => T.parent^[i.val] v)).reverse

/-- Vertices explored before the `i`-th zero-degree label is visited. -/
noncomputable def encoderSeenBefore (T : LabeledTree n) (i : ℕ) : Finset (Fin n) :=
  {T.root} ∪ (((Compression.zeroLabels T.degree).take i).flatMap (rootPath T)).toFinset

/-- Record one parent for each newly explored child, in root-to-leaf order. -/
noncomputable def encodeSegment (T : LabeledTree n) (i : ℕ) (leaf : Fin n) :
    List (Fin n) :=
  ((rootPath T leaf).filter (fun v => decide (v ∉ encoderSeenBefore T i))).map T.parent

/-- The source leaf-path `P_(i+1)`, including its terminal leaf. -/
noncomputable def encoderPath? (T : LabeledTree n) (i : ℕ) : Option (List (Fin n)) :=
  ((Compression.zeroLabels T.degree)[i]?).map (fun leaf => encodeSegment T i leaf ++ [leaf])

/-- The actual source encoder's list, concatenating the leaf-path segments. -/
noncomputable def encodeList (T : LabeledTree n) : List (Fin n) :=
  (((Compression.zeroLabels T.degree).zipIdx).map
    (fun p => encodeSegment T p.2 p.1)).flatten

/-- A word encodes a tree precisely when it is the list produced by the source inverse. -/
def Encodes {d : Fin n → ℕ} (T : Compression.DegreeFiber d) (w : WordSpace d) : Prop :=
  List.ofFn w.val = encodeList T.val


end CriticalTrees.FoataFuchs
