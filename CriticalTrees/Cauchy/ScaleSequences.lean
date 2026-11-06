module

public import CriticalTrees.Cauchy.TailScaleDefinitions
public import CriticalTrees.Cauchy.ScaleDefinitions

/-! # Source scaling sequences of the Cauchy section

Source lines 312–316 (`eq:hn`) and 590–596 (`eq:defanbn`). The introduction
uses quantiles of the offspring variable `Y`, while Section 3 uses quantiles of
the walk increment `X = Y - 1` (finding R9). Both are kept, as predicates on an
arbitrary real sequence: the source fixes *any* such sequence. Thresholds are
real and tails are non-strict, as printed. No asymptotic property of these
sequences is bundled into the definitions.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Cauchy

/-- Offspring upper tail `P(Y ≥ x)` at a real threshold. -/
noncomputable def offspringTail (μ : PMF ℕ) (x : ℝ) : ℝ :=
  (μ.toMeasure {k : ℕ | x ≤ (k : ℝ)}).toReal

/-- Walk-increment upper tail `P(X ≥ x)`, where `X = Y - 1`, at a real threshold. -/
noncomputable def stepTail (μ : PMF ℕ) (x : ℝ) : ℝ :=
  (μ.toMeasure {k : ℕ | x ≤ (k : ℝ) - 1}).toReal

/-- Introduction quantile condition (source 312): `n P(Y ≥ a n) → 1`. -/
def IsOffspringQuantile (μ : PMF ℕ) (a : ℕ → ℝ) : Prop :=
  Tendsto (fun n : ℕ => (n : ℝ) * offspringTail μ (a n)) atTop (𝓝 1)

/-- Section 3 quantile condition (source `eq:defanbn`): `n P(X ≥ a n) → 1`. -/
def IsStepQuantile (μ : PMF ℕ) (a : ℕ → ℝ) : Prop :=
  Tendsto (fun n : ℕ => (n : ℝ) * stepTail μ (a n)) atTop (𝓝 1)

/-- Source centering `b n = - n E[X 1{|X| ≤ a n}]` with `X = Y - 1`. -/
noncomputable def centering (μ : PMF ℕ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  -((n : ℝ) * ∫ k : ℕ, (if |(k : ℝ) - 1| ≤ a n then (k : ℝ) - 1 else 0) ∂μ.toMeasure)

/-- Source width scale `n E[Y 1{Y ≥ a n}]`. -/
noncomputable def widthScale (μ : PMF ℕ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * tailFirstMoment μ (a n)

/-- Source height scale `h n` of `eq:hn`:
`∫₁^{n E[Y 1{Y ≥ a n}]} dx / (x E[Y 1{Y ≥ x}])`. -/
noncomputable def heightScale (μ : PMF ℕ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  tailScaleIntegral μ (widthScale μ a n)

/-- Source convention "a sequence `(c n)` is slowly varying if `x ↦ c ⌊x⌋` is";
regular variation of index one of `c` means slow variation of `c n / n`. -/
def SeqRegularlyVaryingOne (c : ℕ → ℝ) : Prop :=
  StableTrees.SlowlyVarying (fun x : ℝ => c ⌊x⌋₊ / (⌊x⌋₊ : ℝ))

end CriticalTrees.Cauchy
