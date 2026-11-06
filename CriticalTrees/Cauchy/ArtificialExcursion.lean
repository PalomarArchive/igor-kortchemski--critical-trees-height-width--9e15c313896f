module

public import CriticalTrees.Walk.Vervaat
public import CriticalTrees.Walk.Path
public import CriticalTrees.LocallyFinite.WalkLaw
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # The artificial-jump excursion `Z⁽ⁿ⁾` and Skorokhod closeness

Source `eqn:ZnVervaat` (lines 607–612): with `S` the walk of `n - 1` iid steps
`k - 1`, `k ∼ μ`, set `Z⁽ⁿ⁾ = 𝒱(S₀, …, S_{n-1}, -1)` when `S_{n-1} ≤ 0`, and
`Z⁽ⁿ⁾ = (0, …, 0, -1)` otherwise. The appended step is `-1 - S_{n-1}`; the
Vervaat transform is the project's cyclic first-minimum transform on bridge
words (Walk/Vervaat.lean). Paths include both endpoints, as `dfsPath`.

For source `prop:W` (lines 633–640) the limit is deterministic, so convergence
in distribution in `D([-1,1], ℝ)` with the Skorokhod `J₁` topology is the
statement that, for each `ε > 0`, the probability that the path is not
`ε`-close in `J₁` to the limit tends to zero. `J₁`-closeness within `ε` is
encoded by an explicit time change.
-/

@[expose] public section

open MeasureTheory

namespace CriticalTrees.Cauchy

/-- The step word of `Z⁽ⁿ⁾` built from `n - 1` offspring counts. -/
noncomputable def artificialWord (n : ℕ) (ω : Fin (n - 1) → ℕ) : List ℤ := by
  classical
  exact if h : stepWord ω ++ [-1 - (stepWord ω).sum] ∈ bridgeWords n then
    vervaatWord ⟨_, h⟩
  else List.replicate (n - 1) 0 ++ [-1]

/-- `P(Z⁽ⁿ⁾ ∈ A)` for a set `A` of integer paths (both endpoints included). -/
noncomputable def artificialProb (μ : PMF ℕ) (n : ℕ) (A : Set (List ℤ)) : ℝ :=
  ((Measure.pi fun _ : Fin (n - 1) => μ.toMeasure)
    {ω | cumulativePath (artificialWord n ω) ∈ A}).toReal

/-- Increasing homeomorphisms of `[-1, 1]` (Skorokhod time changes). -/
def IsTimeChange (τ : ℝ → ℝ) : Prop :=
  StrictMonoOn τ (Set.Icc (-1) 1) ∧ ContinuousOn τ (Set.Icc (-1) 1) ∧
    τ (-1) = -1 ∧ τ 1 = 1

/-- `x` and `y` are within `ε` in the Skorokhod `J₁` sense on `[-1, 1]`. -/
def SkorokhodClose (ε : ℝ) (x y : ℝ → ℝ) : Prop :=
  ∃ τ : ℝ → ℝ, IsTimeChange τ ∧ ∀ t ∈ Set.Icc (-1 : ℝ) 1,
    |τ t - t| ≤ ε ∧ |x (τ t) - y t| ≤ ε

/-- The source's rescaled exploration on `[-1, 1]`: `t ↦ W_{⌊nt⌋} / b`, with
`W_k = 0` for `k < 0` (and for indices beyond the path). -/
noncomputable def rescaledPath (path : List ℤ) (n : ℕ) (b : ℝ) (t : ℝ) : ℝ :=
  if ⌊(n : ℝ) * t⌋ < 0 then 0
  else ((path.getD (⌊(n : ℝ) * t⌋).toNat 0 : ℤ) : ℝ) / b

/-- The limit path `(1 - t) 1{t ≥ 0}` of source `prop:W`. -/
noncomputable def linearJumpLimit (t : ℝ) : ℝ := if 0 ≤ t then 1 - t else 0

end CriticalTrees.Cauchy
