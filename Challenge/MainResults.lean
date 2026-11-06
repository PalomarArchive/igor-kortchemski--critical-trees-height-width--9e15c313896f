module

public import Mathlib.Data.W.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Logic.Relation
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.LiminfLimsup

/-!
# Main results for critical Bienaymé trees

The finite plane-tree law is the normalized product of offspring masses, along
admissible sizes. Heights count edges and width counts the largest generation.
The Cauchy scales use the offspring tail and its truncated first moment.
The labelled-tree comparison uses child counts and the height distribution of
the uniform degree fibre. The theorem holes are the Comparator targets.

A few bodies are written with explicit instance arguments (for example `@Finset.sup …` and
`@List.sum …`): they are the ordinary maximum and sum, spelled out so that the elaborated terms
coincide with those of the development, as Comparator requires.
-/

@[expose] public section

noncomputable section

variable {n : ℕ}


open Filter MeasureTheory
open scoped Topology ENNReal BigOperators Classical

namespace CriticalTrees

/-- Finite rooted ordered (plane) trees without labels: the W-type in which a node of shape `n`
has `n` children indexed by `Fin n`, in left-to-right order. -/
def PlaneTree : Type := WType (fun n : ℕ => Fin n)

end CriticalTrees

namespace CriticalTrees.PlaneTree

/-- Bottom-up recursion: `fold g` applies `g` to the values already computed at the
children of the root, in child order. -/
def fold {β : Type*} (g : List β → β) : PlaneTree → β :=
  WType.elim β fun ⟨_, f⟩ => g (List.ofFn f)

end CriticalTrees.PlaneTree

namespace CriticalTrees.PlaneTree

-- Explicit instance arguments below preserve the choices made in the separate source modules.
/-- The number of vertices, including the root. -/
def size : PlaneTree → ℕ := fold fun ns =>
  1 + @List.sum ℕ instAddNat
    (@AddZero.toZero ℕ (@AddZeroClass.toAddZero ℕ
      (@AddMonoid.toAddZeroClass ℕ Nat.instAddMonoid))) ns

end CriticalTrees.PlaneTree

namespace CriticalTrees.PlaneTree

/-- All vertex addresses, listed in root-first depth-first order. -/
def vertices : PlaneTree → List (List ℕ) :=
  fold fun vs => [] :: (vs.mapIdx (fun i v => v.map (fun u => i :: u))).flatten

end CriticalTrees.PlaneTree

namespace CriticalTrees.PlaneTree

/-- The number of vertices at depth `h`, with the root at depth zero. -/
def generationSize (t : PlaneTree) (h : ℕ) : ℕ :=
  t.vertices.countP (fun u => decide (u.length = h))

end CriticalTrees.PlaneTree

namespace CriticalTrees.PlaneTree

/-- Largest graph distance from the root to a vertex. -/
def height (t : PlaneTree) : ℕ :=
  @Finset.sup ℕ (List ℕ)
    (@Lattice.toSemilatticeSup ℕ (@DistribLattice.toLattice ℕ instDistribLatticeNat))
    Nat.instOrderBot t.vertices.toFinset List.length

/-- Largest number of vertices in one generation. -/
def width (t : PlaneTree) : ℕ :=
  @Finset.sup ℕ ℕ
    (@Lattice.toSemilatticeSup ℕ (@DistribLattice.toLattice ℕ instDistribLatticeNat))
    Nat.instOrderBot (Finset.range (t.height + 1)) t.generationSize

end CriticalTrees.PlaneTree

namespace CriticalTrees.PlaneTree

/-- The offspring counts of all vertices in root-first depth-first order. -/
def degrees : PlaneTree → List ℕ := fold fun ds => ds.length :: ds.flatten

end CriticalTrees.PlaneTree

namespace CriticalTrees.PlaneTree

/-- The product of `p` over the outdegrees of all vertices, with multiplicity. -/
noncomputable def weight (p : ℕ → ℝ≥0∞) (t : PlaneTree) : ℝ≥0∞ := (t.degrees.map p).prod

end CriticalTrees.PlaneTree

namespace CriticalTrees

/-- Every set of finite plane trees is measurable. -/
instance instMeasurableSpacePlaneTree : MeasurableSpace PlaneTree := ⊤

end CriticalTrees

namespace CriticalTrees.Law

/-- Product weight restricted to trees with exactly `n` vertices. -/
def treeMass (μ : PMF ℕ) (n : ℕ) (t : PlaneTree) : ℝ≥0∞ :=
  if t.size = n then t.weight μ else 0

/-- The total unconditioned mass of the size class: `P(|T| = n)` for the `μ`-Bienaymé tree `T`. -/
def sizeMass (μ : PMF ℕ) (n : ℕ) : ℝ≥0∞ := ∑' t, treeMass μ n t

/-- Extended nonnegative reals act on themselves as a scalar tower. This is not a mathematical claim
of the paper: the development names this instance so that the scalar multiplications inside
`finiteSizeMeasure` and `sizeLaw` refer to a named declaration, which this target reproduces. -/
theorem ennreal_isScalarTower : IsScalarTower ℝ≥0∞ ℝ≥0∞ ℝ≥0∞ := by
  sorry

attribute [local instance high] ennreal_isScalarTower

/-- The unnormalized finite size law. -/
def finiteSizeMeasure (μ : PMF ℕ) (n : ℕ) : Measure PlaneTree :=
  Measure.sum fun t => treeMass μ n t • Measure.dirac t

/-- The paper's finite size-conditioned tree law; zero at inadmissible sizes. -/
def sizeLaw (μ : PMF ℕ) (n : ℕ) : Measure PlaneTree :=
  (sizeMass μ n)⁻¹ • finiteSizeMeasure μ n

/-- An admissible size has strictly positive mass. -/
def Admissible (μ : PMF ℕ) (n : ℕ) : Prop := 0 < sizeMass μ n

/-- Limits run along the sizes for which the conditioned law exists. -/
def admissibleAtTop (μ : PMF ℕ) : Filter ℕ :=
  Filter.atTop ⊓ Filter.principal {n | Admissible μ n}

end CriticalTrees.Law

namespace CriticalTrees.Law

/-- The offspring distribution has mean one (in the extended nonnegative reals). -/
def IsCritical (μ : PMF ℕ) : Prop := ∑' k : ℕ, (k : ℝ≥0∞) * μ k = 1

end CriticalTrees.Law

namespace CriticalTrees.StableTrees

/-- Ratio slow variation at infinity. Positivity and measurability are not part
of this predicate; applications retain the needed hypotheses explicitly. -/
def SlowlyVarying (ℓ : ℝ → ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → Tendsto (fun x : ℝ => ℓ (a * x) / ℓ x) atTop (𝓝 1)

end CriticalTrees.StableTrees

namespace CriticalTrees.Cauchy

/-- The local Cauchy hypothesis `(H_μ)`: `μ` is critical and `μ_n = L(n)/n²` for all `n ≥ 1`, for
some `L : ℝ → ℝ` that is slowly varying, measurable and eventually positive. Measurability is the
standard convention for slowly varying functions (needed for the uniform convergence theorem);
positivity is only required eventually, which slightly weakens the printed assumption. -/
def IsLocalCauchy (μ : PMF ℕ) : Prop :=
  Law.IsCritical μ ∧ ∃ L : ℝ → ℝ, Measurable L ∧
    (∀ᶠ x : ℝ in atTop, 0 < L x) ∧ StableTrees.SlowlyVarying L ∧
    ∀ n : ℕ, 1 ≤ n → (μ n).toReal = L n / (n : ℝ)^2

end CriticalTrees.Cauchy

namespace CriticalTrees.Cauchy

/-- The truncated first moment `E[Y 1{Y ≥ x}]` of an offspring count `Y ∼ μ`, at a real threshold `x`. -/
noncomputable def tailFirstMoment (μ : PMF ℕ) (x : ℝ) : ℝ :=
  ∫ k : ℕ, (if x ≤ (k : ℝ) then (k : ℝ) else 0) ∂μ.toMeasure

end CriticalTrees.Cauchy

namespace CriticalTrees.Cauchy

/-- `∫₁^y dx / (x E[Y 1{Y ≥ x}])` (an oriented interval integral; only `y → ∞` matters). -/
noncomputable def tailScaleIntegral (μ : PMF ℕ) (y : ℝ) : ℝ :=
  ∫ x in (1 : ℝ)..y, 1 / (x * tailFirstMoment μ x)

end CriticalTrees.Cauchy

namespace CriticalTrees.Cauchy

/-- Offspring upper tail `P(Y ≥ x)` at a real threshold. -/
noncomputable def offspringTail (μ : PMF ℕ) (x : ℝ) : ℝ :=
  (μ.toMeasure {k : ℕ | x ≤ (k : ℝ)}).toReal

end CriticalTrees.Cauchy

namespace CriticalTrees.Cauchy

/-- The quantile condition of the introduction: `n P(Y ≥ a n) → 1`. -/
def IsOffspringQuantile (μ : PMF ℕ) (a : ℕ → ℝ) : Prop :=
  Tendsto (fun n : ℕ => (n : ℝ) * offspringTail μ (a n)) atTop (𝓝 1)

end CriticalTrees.Cauchy

namespace CriticalTrees.Cauchy

/-- Source width scale `n E[Y 1{Y ≥ a n}]`. -/
noncomputable def widthScale (μ : PMF ℕ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * tailFirstMoment μ (a n)

/-- Source height scale `h n` of `eq:hn`:
`∫₁^{n E[Y 1{Y ≥ a n}]} dx / (x E[Y 1{Y ≥ x}])`. -/
noncomputable def heightScale (μ : PMF ℕ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  tailScaleIntegral μ (widthScale μ a n)

end CriticalTrees.Cauchy

namespace CriticalTrees

/-- A rooted nonplane tree on the distinct labels `Fin n`. -/
structure LabeledTree (n : ℕ) where
  root : Fin n
  parent : Fin n → Fin n
  parent_root : parent root = root
  reachesRoot : ∀ v : Fin n, ∃ k : ℕ, parent^[k] v = root

end CriticalTrees

namespace CriticalTrees.LabeledTree

/-- For each fixed number of labels there are finitely many rooted labelled trees. -/
instance instFinite : Finite (LabeledTree n) := by
  sorry

end CriticalTrees.LabeledTree

namespace CriticalTrees.LabeledTree

/-- First parent-iteration index at which the root is reached. -/
noncomputable def depth (t : LabeledTree n) (v : Fin n) : ℕ :=
  Nat.find (t.reachesRoot v)

/-- Number of children; the artificial self-parent edge at the root is omitted. -/
def degree (t : LabeledTree n) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun w => w ≠ t.root ∧ t.parent w = v)).card

/-- Largest number of edges between the root and a vertex. -/
noncomputable def height (t : LabeledTree n) : ℕ :=
  @Finset.sup ℕ (Fin n)
    (@Lattice.toSemilatticeSup ℕ (@DistribLattice.toLattice ℕ instDistribLatticeNat))
    Nat.instOrderBot Finset.univ t.depth

end CriticalTrees.LabeledTree

namespace CriticalTrees.Law

/-- All rooted labelled trees whose child-count vector equals the prescribed vector. -/
def degreeFinset {n : ℕ} (d : Fin n → ℕ) : Finset (LabeledTree n) :=
  @Finset.filter _ (fun T : LabeledTree n => T.degree = d) (Classical.decPred _)
    (@Finset.univ _ (Fintype.ofFinite _))

end CriticalTrees.Law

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

namespace CriticalTrees.Universal

/-- For every critical offspring law, height divided by log size diverges in probability and width divided by size tends to zero, along admissible sizes. -/
theorem critical_height_width (μ : PMF ℕ) (hc : Law.IsCritical μ) :
    (∀ M : ℝ, Tendsto (fun n : ℕ =>
      (Law.sizeLaw μ n {t : PlaneTree | (t.height:ℝ)/Real.log (n:ℝ) ≤ M}).toReal)
      (Law.admissibleAtTop μ) (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ =>
      (Law.sizeLaw μ n {t : PlaneTree | ε ≤ (t.width:ℝ)/(n:ℝ)}).toReal)
      (Law.admissibleAtTop μ) (𝓝 0)) := by
  sorry

end CriticalTrees.Universal

namespace CriticalTrees.Optimality

/-- For every function tending to infinity, one critical offspring law attains limsup probability one for both the stated short-height and large-width events. -/
theorem critical_short_wide (f : ℕ → ℝ) (hf : Tendsto f atTop atTop) :
    ∃ μ : PMF ℕ, Law.IsCritical μ ∧
      Filter.limsup (fun n =>
        (Law.sizeLaw μ n {t : PlaneTree | (t.height : ℝ) < f n * Real.log (n : ℝ)}).toReal)
        (Law.admissibleAtTop μ) = 1 ∧
      Filter.limsup (fun n =>
        (Law.sizeLaw μ n {t : PlaneTree | (n : ℝ) / f n < (t.width : ℝ)}).toReal)
        (Law.admissibleAtTop μ) = 1 := by
  sorry

end CriticalTrees.Optimality

namespace CriticalTrees.Cauchy

/-- Under the local Cauchy assumption and any offspring quantile sequence, height and width divided by their respective scales tend to one in probability. -/
theorem cauchy_height_width (μ : PMF ℕ) (hμ : IsLocalCauchy μ) {a : ℕ → ℝ}
    (ha : IsOffspringQuantile μ a) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (Law.sizeLaw μ n
      {t : PlaneTree | ε ≤ |(t.height : ℝ) / heightScale μ a n - 1|}).toReal)
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (Law.sizeLaw μ n
      {t : PlaneTree | ε ≤ |(t.width : ℝ) / widthScale μ a n - 1|}).toReal)
      atTop (𝓝 0) := by
  sorry

end CriticalTrees.Cauchy

namespace CriticalTrees.Cauchy

/-- Under the local Cauchy assumption, the product of height and width is bounded in probability by size times log size. -/
theorem cauchy_height_mul_width (μ : PMF ℕ) (hμ : IsLocalCauchy μ) :
    ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, ∀ᶠ n : ℕ in atTop,
      (Law.sizeLaw μ n {t : PlaneTree |
        K * ((n : ℝ) * Real.log (n : ℝ)) < (t.height : ℝ) * (t.width : ℝ)}).toReal ≤ δ := by
  sorry

end CriticalTrees.Cauchy

namespace CriticalTrees.Optimality

/-- The height CDF is ordered by the source skewness relation on labelled child-count vectors, with the prescribed positive size and degree sum. -/
theorem stochastic_order_height {n : ℕ} (hn : 0 < n) (d d' : Fin n → ℕ)
    (hd : ∑ i, d i = n - 1) (hdd' : SkewPrecedes d d') (t : ℝ) :
    degreeHeightCDF d' t ≤ degreeHeightCDF d t := by
  sorry

end CriticalTrees.Optimality

namespace CriticalTrees.Law

/-- At every admissible size, the normalized finite-tree law is a probability measure. -/
theorem isProbabilityMeasure_sizeLaw (μ : PMF ℕ) {n : ℕ} (hn : Admissible μ n) :
    IsProbabilityMeasure (sizeLaw μ n) := by
  sorry

end CriticalTrees.Law

namespace CriticalTrees.Cauchy

/-- Under the local Cauchy assumption, all sufficiently large sizes are admissible, so the admissible-size filter equals the full filter at infinity. -/
theorem IsLocalCauchy.admissibleAtTop_eq_atTop {μ : PMF ℕ} (hμ : IsLocalCauchy μ) :
    Law.admissibleAtTop μ = atTop := by
  sorry

end CriticalTrees.Cauchy

