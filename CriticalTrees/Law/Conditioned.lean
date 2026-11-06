module

public import CriticalTrees.Tree.Finite
public import CriticalTrees.LocallyFinite.SizeConditioning
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Public finite size-conditioned law

This is the normalized product-weight law of a finite plane tree. It is a
probability measure exactly at positive size mass. At inadmissible sizes the
canonical result is the zero measure. The constructed Bienaymé law identifies
its normalizer; no extinction or criticality assumption is hidden in this law.
-/

@[expose] public section
open MeasureTheory
open scoped ENNReal
namespace CriticalTrees

instance : MeasurableSpace PlaneTree := ⊤
instance : MeasurableSingletonClass PlaneTree := ⟨fun _ => trivial⟩

namespace Law
noncomputable section

/-- Product weight restricted to trees with exactly `n` vertices. -/
def treeMass (μ : PMF ℕ) (n : ℕ) (t : PlaneTree) : ℝ≥0∞ :=
  if t.size = n then t.weight μ else 0

/-- The total unconditioned mass of the size class. -/
def sizeMass (μ : PMF ℕ) (n : ℕ) : ℝ≥0∞ := ∑' t, treeMass μ n t

/-- Extended nonnegative reals act on themselves as a scalar tower. Named so that the
scalar multiplications in the size-law definitions refer to this declaration rather than to an
anonymous elaborator-generated proof (relevant for the Palomar comparison interface). -/
theorem ennreal_isScalarTower : IsScalarTower ℝ≥0∞ ℝ≥0∞ ℝ≥0∞ := inferInstance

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

theorem finiteSizeMeasure_univ (μ : PMF ℕ) (n : ℕ) :
    finiteSizeMeasure μ n Set.univ = sizeMass μ n := by
  rw [finiteSizeMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp [Measure.smul_apply, sizeMass]

theorem sizeMass_eq_bienayme (μ : PMF ℕ) (n : ℕ) :
    sizeMass μ n = LocallyFinite.bienaymeLaw μ.toMeasure (LocallyFinite.sizeEvent n) := by
  rw [LocallyFinite.bienaymeLaw_sizeEvent]
  simp [sizeMass, treeMass, PMF.toMeasure_apply_singleton]

theorem sizeMass_le_one (μ : PMF ℕ) (n : ℕ) : sizeMass μ n ≤ 1 := by
  rw [sizeMass_eq_bienayme]
  exact prob_le_one

theorem sizeMass_ne_top (μ : PMF ℕ) (n : ℕ) : sizeMass μ n ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (sizeMass_le_one μ n)

theorem sizeMass_zero (μ : PMF ℕ) : sizeMass μ 0 = 0 := by
  rw [sizeMass_eq_bienayme, LocallyFinite.sizeEvent_zero, measure_empty]

theorem admissible_pos {μ : PMF ℕ} {n : ℕ} (hn : Admissible μ n) : 0 < n := by
  by_contra h
  have : n = 0 := by omega
  subst n
  simp [Admissible, sizeMass_zero] at hn

/-- Admissible-size normalization is genuine probability normalization. -/
theorem isProbabilityMeasure_sizeLaw (μ : PMF ℕ) {n : ℕ} (hn : Admissible μ n) :
    IsProbabilityMeasure (sizeLaw μ n) := by
  apply isProbabilityMeasure_iff.mpr
  rw [sizeLaw, Measure.smul_apply, finiteSizeMeasure_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ne_of_gt hn) (sizeMass_ne_top μ n)

/-- No arbitrary tree is chosen at a zero-mass size. -/
theorem sizeLaw_eq_zero {μ : PMF ℕ} {n : ℕ} (hn : sizeMass μ n = 0) :
    sizeLaw μ n = 0 := by
  have hzero : finiteSizeMeasure μ n = 0 :=
    Measure.measure_univ_eq_zero.mp (by rw [finiteSizeMeasure_univ, hn])
  simp [sizeLaw, hzero]

/-- Exact product-weight atom before normalization. -/
theorem finiteSizeMeasure_singleton (μ : PMF ℕ) (n : ℕ) (t : PlaneTree) :
    finiteSizeMeasure μ n {t} = treeMass μ n t := by
  rw [finiteSizeMeasure, Measure.sum_apply _ (measurableSet_singleton t)]
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [tsum_eq_single t]
  · simp
  · intro b hb
    simp [hb]

/-- Exact conditioned atom, including the canonical zero at inadmissible sizes. -/
theorem sizeLaw_singleton (μ : PMF ℕ) (n : ℕ) (t : PlaneTree) :
    sizeLaw μ n {t} = treeMass μ n t / sizeMass μ n := by
  rw [sizeLaw, Measure.smul_apply, finiteSizeMeasure_singleton, smul_eq_mul,
    ENNReal.div_eq_inv_mul]

theorem sizeMass_ne_zero_iff (μ : PMF ℕ) (n : ℕ) :
    sizeMass μ n ≠ 0 ↔ ∃ t : PlaneTree, t.size = n ∧ t.weight μ ≠ 0 := by
  rw [sizeMass_eq_bienayme, LocallyFinite.bienaymeLaw_sizeEvent_ne_zero_iff]
  simp [PMF.toMeasure_apply_singleton]

/-- Explicit positivity in the paper's admissible-size filter is redundant. -/
theorem admissibleAtTop_eq (μ : PMF ℕ) :
    admissibleAtTop μ = Filter.atTop ⊓
      Filter.principal {n | 0 < n ∧ Admissible μ n} := by
  have hs : {n | Admissible μ n} = {n | 0 < n ∧ Admissible μ n} := by
    ext n
    exact ⟨fun h => ⟨admissible_pos h, h⟩, fun h => h.2⟩
  rw [admissibleAtTop, hs]

/-- Before normalization, the finite-tree law maps to the actual size-restricted
Bienaymé law. This identifies every measurable event, not only total mass. -/
theorem map_finiteSizeMeasure (μ : PMF ℕ) (n : ℕ) :
    Measure.map PlaneTree.toLocallyFinite (finiteSizeMeasure μ n) =
      (LocallyFinite.bienaymeLaw μ.toMeasure).restrict (LocallyFinite.sizeEvent n) := by
  ext A hA
  have hI := hA.inter (LocallyFinite.measurableSet_sizeEvent n)
  have hsub : A ∩ LocallyFinite.sizeEvent n ⊆
      {T | LocallyFinite.FiniteVertices T} := fun _ h => h.2.1
  have hrestrict :
      (LocallyFinite.bienaymeLaw μ.toMeasure).restrict
        {T | LocallyFinite.FiniteVertices T} (A ∩ LocallyFinite.sizeEvent n) =
      LocallyFinite.bienaymeLaw μ.toMeasure (A ∩ LocallyFinite.sizeEvent n) := by
    rw [Measure.restrict_apply hI, Set.inter_eq_left.mpr hsub]
  rw [Measure.map_apply measurable_from_top hA, finiteSizeMeasure,
    Measure.sum_apply _ (measurable_from_top hA), Measure.restrict_apply hA,
    ← hrestrict, LocallyFinite.bienaymeLaw_restrict_finiteVertices,
    Measure.sum_apply _ hI]
  refine tsum_congr fun t => ?_
  simp only [Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurable_from_top hA), Measure.dirac_apply' _ hI]
  by_cases ht : t.size = n <;> by_cases ha : t.toLocallyFinite ∈ A <;>
    simp [treeMass, ht, ha, LocallyFinite.toLocallyFinite_mem_sizeEvent_iff,
      PMF.toMeasure_apply_singleton]

/-- The public size-conditioned law is exactly the constructed Bienaymé law
conditioned on size, through the proved finite-tree embedding. -/
theorem map_sizeLaw (μ : PMF ℕ) (n : ℕ) :
    Measure.map PlaneTree.toLocallyFinite (sizeLaw μ n) =
      ProbabilityTheory.cond (LocallyFinite.bienaymeLaw μ.toMeasure)
        (LocallyFinite.sizeEvent n) := by
  rw [sizeLaw, Measure.map_smul _ measurable_from_top.aemeasurable,
    map_finiteSizeMeasure, sizeMass_eq_bienayme]
  rfl

end
end Law
end CriticalTrees
