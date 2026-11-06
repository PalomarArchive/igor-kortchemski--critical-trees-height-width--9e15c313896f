module

import CriticalTrees.Tree.FoataFuchs.Encode
import CriticalTrees.Law.Labeling

open CriticalTrees MeasureTheory
open scoped BigOperators

set_option linter.unusedVariables false

namespace CriticalTrees.FoataFuchs

-- The root path is an actual parent chain with all its endpoints retained.
#check (∀ {n : ℕ} (T : LabeledTree n) (v : Fin n),
  (rootPath T v).length = T.depth v + 1 ∧
    (rootPath T v).head? = some T.root ∧ (rootPath T v).getLast? = some v)

#check (∀ {n : ℕ} (T : LabeledTree n) (leaf u v : Fin n),
  (u, v) ∈ (rootPath T leaf).zip (rootPath T leaf).tail →
    v ≠ T.root ∧ T.parent v = u)

-- The source P_i begins at the deepest explored ancestor: its first vertex
-- is explored and every following vertex is fresh on this root-path suffix.
#check (∀ {n : ℕ} (T : LabeledTree n) (hn : 2 ≤ n) (i : ℕ) (leaf : Fin n)
  (hleaf : (Compression.zeroLabels T.degree)[i]? = some leaf),
  ∃ (a : Fin n) (Q R : List (Fin n)),
    encoderPath? T i = some (a :: Q) ∧ a ∈ encoderSeenBefore T i ∧
    (∀ v ∈ Q, v ∉ encoderSeenBefore T i) ∧
    (a :: Q).getLast? = some leaf ∧ rootPath T leaf = R ++ (a :: Q))

#check (∀ {n : ℕ} (T : LabeledTree n), (encodeList T).length = n - 1)

#check (∀ {n : ℕ} (T : LabeledTree n) (v : Fin n),
  (encodeList T).count v = T.degree v)

#check (∀ {n : ℕ} (d : Fin n → ℕ) (hd : ValidDegree d)
  (T : Compression.DegreeFiber d), ∃! w : WordSpace d, Encodes T w)

-- Both inverses refer to the concrete source list, not an unexplained bijection.
#check (∀ {n : ℕ} (d : Fin n → ℕ) (hd : ValidDegree d)
  (T : Compression.DegreeFiber d) (w : WordSpace d) (h : Encodes T w),
  decode d hd w = T)

#check (∀ {n : ℕ} (d : Fin n → ℕ) (hd : ValidDegree d) (w : WordSpace d),
  Encodes (decode d hd w) w)

#check (∀ {n : ℕ} (d : Fin n → ℕ) (hd : ValidDegree d),
  ∃ e : WordSpace d ≃ Compression.DegreeFiber d,
    (∀ w, e w = decode d hd w) ∧ (∀ T, Encodes T (e.symm T)))

-- Source compressed uniform-word law through the actual decoder.
#check (∀ {n : ℕ} (d : Fin n → ℕ) (hd : ValidDegree d) (hc : IsCompressed d),
  Measure.map (fun w : WordSpace d => (decode d hd w).val)
      (Measure.uniformOfFinset (Finset.univ : Finset (WordSpace d))) =
    Measure.uniformOfFinset (Law.degreeFinset d))

end CriticalTrees.FoataFuchs
