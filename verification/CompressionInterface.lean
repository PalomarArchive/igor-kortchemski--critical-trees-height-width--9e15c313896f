module

import CriticalTrees.Tree.Labeled
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.NodupEquivFin

open scoped BigOperators

/-!
Early interface probe for the stable degree compression in
`cauchy_revision.tex`, lines 1183–1190. These are proposed types, not proofs of
the checked propositions. The probe is outside the library import closure.
-/

namespace CriticalTrees.CompressionInterface

/-- The count of non-leaf labels in the original degree vector. -/
def positiveCount {n : ℕ} (d : Fin n → ℕ) : ℕ :=
  (Finset.univ.filter (fun i => d i ≠ 0)).card

/-- Original positive labels, in their original increasing order. -/
def positiveLabels {n : ℕ} (d : Fin n → ℕ) : List (Fin n) :=
  (List.finRange n).filter (fun i => decide (d i ≠ 0))

/-- Original zero labels, also in their original increasing order. -/
def zeroLabels {n : ℕ} (d : Fin n → ℕ) : List (Fin n) :=
  (List.finRange n).filter (fun i => decide (d i = 0))

/-- The exact ordered list of old labels indexed by their new compressed labels. -/
def stableLabels {n : ℕ} (d : Fin n → ℕ) : List (Fin n) :=
  positiveLabels d ++ zeroLabels d

/-- `σ` maps old labels to new labels; its inverse must enumerate the precise
stable partition, rather than merely move arbitrary positive labels first. -/
def IsStableCompression {n : ℕ} (d : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  List.ofFn σ.symm = stableLabels d

/-- The new degree at the new label `j` is the degree at its unique old label. -/
def transportedDegrees {n : ℕ} (d : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) : Fin n → ℕ :=
  fun j => d (σ.symm j)

-- The actual finite list must enumerate every original label exactly once.
#check (∀ {n : ℕ} (d : Fin n → ℕ),
  (positiveLabels d).length = positiveCount d ∧
  (stableLabels d).length = n ∧
  (stableLabels d).Nodup ∧
  ∀ i : Fin n, i ∈ stableLabels d)

-- This is the intended canonical existence/uniqueness target, not an assumption.
-- It does not require the degree-sum constraint and therefore also covers n=0.
#check (∀ {n : ℕ} (d : Fin n → ℕ),
  ∃! σ : Equiv.Perm (Fin n), IsStableCompression d σ)

-- Both classes occupy their exact ranges, and the original order within each
-- class is retained, including the zero labels that form the leaf suffix.
#check (∀ {n : ℕ} (d : Fin n → ℕ) (σ : Equiv.Perm (Fin n)),
  IsStableCompression d σ →
    (∀ i : Fin n, d i ≠ 0 ↔ (σ i).val < positiveCount d) ∧
    (∀ i : Fin n, d i = 0 ↔ positiveCount d ≤ (σ i).val) ∧
    (∀ i j : Fin n, d i ≠ 0 → d j ≠ 0 → (σ i < σ j ↔ i < j)) ∧
    (∀ i j : Fin n, d i = 0 → d j = 0 → (σ i < σ j ↔ i < j)))

-- The compressed vector is a genuine degree vector with the same total sum.
#check (∀ {n : ℕ} (d : Fin n → ℕ) (σ : Equiv.Perm (Fin n)),
  (∑ j : Fin n, transportedDegrees d σ j) = ∑ i : Fin n, d i)

#check (∀ {n : ℕ} (d : Fin n → ℕ) (σ : Equiv.Perm (Fin n)),
  IsStableCompression d σ →
    (∀ j : Fin n, transportedDegrees d σ j ≠ 0 ↔ j.val < positiveCount d) ∧
    (∀ j : Fin n, transportedDegrees d σ j = 0 ↔ positiveCount d ≤ j.val) ∧
    ((∑ i : Fin n, d i) + 1 = n →
      (∑ j : Fin n, transportedDegrees d σ j) + 1 = n))

-- The source's lower bound m≥1 requires n≥2. The singleton is retained exactly.
#check (∀ {n : ℕ} (d : Fin n → ℕ), (∑ i : Fin n, d i) + 1 = n →
  1 ≤ n ∧ positiveCount d ≤ n - 1 ∧
    (positiveCount d = 0 ↔ n = 1) ∧
    (2 ≤ n → 1 ≤ positiveCount d ∧ positiveCount d ≤ n - 1))

#check (∀ (d : Fin 1 → ℕ), (∑ i : Fin 1, d i) + 1 = 1 →
  positiveCount d = 0 ∧ (∀ i, d i = 0) ∧
    IsStableCompression d (Equiv.refl (Fin 1)))

/-- The same fixed-degree labelled tree space used in the source. -/
abbrev DegreeFiber {n : ℕ} (d : Fin n → ℕ) :=
  {T : LabeledTree n // T.degree = d}

-- Relabelling itself already preserves actual height and actual offspring
-- degree fibres in Labeled.lean. The new work is only restricting that concrete
-- existing equivalence to the specified source and target degree fibres.
#check (∀ {n : ℕ} (d : Fin n → ℕ) (σ : Equiv.Perm (Fin n)),
  ∃ e : DegreeFiber d ≃ DegreeFiber (transportedDegrees d σ),
    (∀ T, (e T).val = T.val.relabel σ) ∧
    (∀ T, (e T).val.height = T.val.height))

end CriticalTrees.CompressionInterface
