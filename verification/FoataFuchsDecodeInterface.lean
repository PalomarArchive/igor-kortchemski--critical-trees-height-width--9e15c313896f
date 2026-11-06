module

import CriticalTrees.Tree.FoataFuchs.Decode

set_option linter.unusedVariables false
set_option pp.explicit true

open CriticalTrees
open scoped BigOperators

namespace CriticalTrees.FoataFuchs

-- Exact construction obligations, not premises in a decoder definition.
#check (∀ {n : ℕ} (d : Fin n → ℕ) (hd : ValidDegree d) (w : WordSpace d)
  (k : Fin (n - 1)), ∃ v : Fin n, stepTarget d w.val k = some v)

#check (∀ {n : ℕ} (d : Fin n → ℕ) (hd : ValidDegree d) (w : WordSpace d),
  ∃! T : Compression.DegreeFiber d, Decodes w T.val)

-- All nonroot labels are attached exactly once, including all zero labels.
#check (∀ {n : ℕ} (d : Fin n → ℕ) (hd : ValidDegree d) (w : WordSpace d)
  (T : LabeledTree n) (hT : Decodes w T),
  ∃ e : Fin (n - 1) ≃ {v : Fin n // v ≠ T.root},
    ∀ k : Fin (n - 1), stepTarget d w.val k = some (e k).val)

-- Source compressed leaves m+1,...,n become values m,...,n-1 in Fin n.
-- The inclusive repeat count gives leaf m on the first cut and n-1 at the end.
#check (∀ {n : ℕ} (d : Fin n → ℕ) (hd : ValidDegree d) (hc : IsCompressed d)
  (w : WordSpace d) (k : Fin (n - 1)) (hcut : ¬ NextIsNew w.val k),
  ∃ v : Fin n, stepTarget d w.val k = some v ∧
    v.val = Compression.positiveCount d + repeatsThrough w.val k)

-- Exact j(i)/P_i specialization: the actual directed edges are the union of
-- consecutive pairs in the source paths, including every terminal leaf edge.
#check (∀ {n : ℕ} (d : Fin n → ℕ) (hd : ValidDegree d) (hn : 2 ≤ n)
  (hc : IsCompressed d) (w : WordSpace d) (T : LabeledTree n) (hT : Decodes w T)
  (u v : Fin n),
  (u ≠ T.root ∧ T.parent u = v) ↔
    ∃ (i : ℕ) (P : List (Fin n)), sourcePath? d w.val i = some P ∧
      (v, u) ∈ P.zip P.tail)

-- No pairwise-distinct-window replacement: novelty is in the entire prefix.
#check (∀ {n : ℕ} (d : Fin n → ℕ) (hd : ValidDegree d) (w : WordSpace d)
  (T : LabeledTree n) (hT : Decodes w T) (k j : Fin (n - 1))
  (hnext : j.val = k.val + 1) (hnew : ¬ IsRepeat w.val j),
  T.parent (w.val j) = w.val k ∧ w.val j ≠ T.root)

#check (∀ {n : ℕ} (d : Fin n → ℕ) (hd : ValidDegree d) (w : WordSpace d)
  (T : LabeledTree n) (hT : Decodes w T) (k : Fin (n - 1)) (L : ℕ)
  (hend : k.val + L < n - 1)
  (hnew : ∀ j : Fin (n - 1), k.val < j.val → j.val ≤ k.val + L → ¬ IsRepeat w.val j),
  T.depth (w.val ⟨k.val + L, hend⟩) = T.depth (w.val k) + L)

#check (∀ {n : ℕ} (d : Fin n → ℕ) (hd : ValidDegree d) (w : WordSpace d)
  (T : LabeledTree n) (hT : Decodes w T) (k : Fin (n - 1)) (L : ℕ)
  (hend : k.val + L < n - 1)
  (hnew : ∀ j : Fin (n - 1), k.val < j.val → j.val ≤ k.val + L → ¬ IsRepeat w.val j),
  L ≤ T.height)

-- A complete source path includes its terminal leaf and has one edge per word entry.
#check (∀ {n : ℕ} (d : Fin n → ℕ) (hd : ValidDegree d) (w : WordSpace d)
  (T : LabeledTree n) (hT : Decodes w T) (a b : Fin (n - 1)) (hab : a ≤ b)
  (hnew : ∀ j : Fin (n - 1), a.val < j.val → j.val ≤ b.val → ¬ IsRepeat w.val j)
  (hcut : ¬ NextIsNew w.val b), b.val + 1 - a.val ≤ T.height)

end CriticalTrees.FoataFuchs
