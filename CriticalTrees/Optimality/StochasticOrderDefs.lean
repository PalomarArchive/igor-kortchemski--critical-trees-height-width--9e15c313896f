module

public import CriticalTrees.Law.Labeling
public import Mathlib.Logic.Relation

/-! # The skewness order on degree sequences (source 1268–1283)

Source `thm:stochastic_order` (AD22, Theorem 9) orders permutation classes of
degree sequences of length `n` by a covering relation: the class `D` covers
`D'` when representatives satisfy `d₁ ≥ d₂`, `d'₁ = d₁ + 1`, `d'₂ = d₂ - 1` and
`d'ₖ = dₖ` otherwise. We encode classes through representatives: positions
`1, 2` become arbitrary distinct indices `i, j`, and the second representative
is allowed to be any permutation of the skewed sequence. The partial order is
the transitive closure of the covering relation. Degrees count children, as in
`LabeledTree.degree`.
-/

@[expose] public section

namespace CriticalTrees.Optimality

/-- `d'` is obtained from `d` by moving one child from index `j` to index `i`,
where `d j ≤ d i` and `1 ≤ d j`: the printed covering step at positions `i, j`. -/
def SkewStep {n : ℕ} (d d' : Fin n → ℕ) : Prop :=
  ∃ i j : Fin n, i ≠ j ∧ d j ≤ d i ∧ 1 ≤ d j ∧ d' i = d i + 1 ∧ d' j = d j - 1 ∧
    ∀ k : Fin n, k ≠ i → k ≠ j → d' k = d k

/-- Source covering relation on permutation classes, through representatives:
`SkewCover x y` holds when the class of `y` covers the class of `x`, i.e. some
relabelling of `x` is a skew step of `y`. -/
def SkewCover {n : ℕ} (x y : Fin n → ℕ) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), SkewStep y (x ∘ σ)

/-- The source partial order `d ≺ d'`: a finite chain of covering steps from `d`
up to `d'` (so `d` is the more skewed sequence). -/
def SkewPrecedes {n : ℕ} (d d' : Fin n → ℕ) : Prop :=
  Relation.TransGen SkewCover d d'

/-- `P(Height(T_d) ≤ t)` for `T_d` uniform on labelled trees with child-count
vector `d` (zero when there is no such tree). -/
noncomputable def degreeHeightCDF {n : ℕ} (d : Fin n → ℕ) (t : ℝ) : ℝ :=
  (((Law.degreeFinset d).filter (fun T => (T.height : ℝ) ≤ t)).card : ℝ) /
    ((Law.degreeFinset d).card : ℝ)

end CriticalTrees.Optimality
