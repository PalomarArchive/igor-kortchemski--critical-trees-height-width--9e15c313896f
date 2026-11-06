module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Tactic.Linarith

/-!
# Independent finite maxima

The finite product law below constructs independent natural-valued samples.
Its all-below event has mass `(1-q)^m`, where `q` is the single-sample tail.
These are ordinary probability helpers for `cauchy_revision.tex`, lines 745–757.
Identification of the sample law with a Bienaymé tree height and conditioned-tree
transfer are separate obligations.

The scalar proofs and finite-product proof pattern are adapted from the local
Apache-2.0 development `arXiv-2503.07530v2`, files
`SubcriticalCauchy/ForestBounds.lean` and `BienaymeForestHeight.lean`, maintained
by Igor Kortchemski. See `THIRD_PARTY_NOTICES.md` for project provenance.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace CriticalTrees.Probability

/-- The scalar union bound, including zero samples. -/
theorem one_sub_pow_bounds {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) :
    0 ≤ 1 - (1 - p) ^ m ∧ 1 - (1 - p) ^ m ≤ (m : ℝ) * p := by
  constructor
  · exact sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hp1) (sub_le_self 1 hp0))
  · have hbernoulli : 1 - (m : ℝ) * p ≤ (1 - p) ^ m := by
      simpa only [mul_neg, ← sub_eq_add_neg] using
        one_add_mul_le_pow (show (-2 : ℝ) ≤ -p by linarith) m
    linarith

/-- Exponential bound on the probability that no sample exceeds a threshold. -/
theorem one_sub_pow_le_exp {p : ℝ} (hp1 : p ≤ 1) (m : ℕ) :
    (1 - p) ^ m ≤ Real.exp (-((m : ℝ) * p)) := by
  calc
    (1 - p) ^ m ≤ Real.exp (-p) ^ m :=
      pow_le_pow_left₀ (sub_nonneg.mpr hp1) (Real.one_sub_le_exp_neg p) m
    _ = Real.exp (-((m : ℝ) * p)) := by
      rw [← Real.exp_nat_mul, mul_neg]

/-- A vanishing expected number of exceedances gives no exceedance with
probability tending to one. This statement concerns the scalar expression. -/
theorem tendsto_one_sub_pow_of_mul_tendsto_zero {p : ℕ → ℝ} {m : ℕ → ℕ}
    (hp0 : ∀ n, 0 ≤ p n) (hp1 : ∀ n, p n ≤ 1)
    (hprod : Tendsto (fun n => (m n : ℝ) * p n) atTop (𝓝 0)) :
    Tendsto (fun n => (1 - p n) ^ m n) atTop (𝓝 1) := by
  have herror : Tendsto (fun n => 1 - (1 - p n) ^ m n) atTop (𝓝 0) :=
    squeeze_zero
      (fun n => (one_sub_pow_bounds (hp0 n) (hp1 n) (m n)).1)
      (fun n => (one_sub_pow_bounds (hp0 n) (hp1 n) (m n)).2) hprod
  simpa only [sub_sub_cancel, sub_zero] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub herror

/-- A diverging expected number of exceedances gives no exceedance with
probability tending to zero. This statement concerns the scalar expression. -/
theorem tendsto_one_sub_pow_of_mul_tendsto_atTop {p : ℕ → ℝ} {m : ℕ → ℕ}
    (hp1 : ∀ n, p n ≤ 1)
    (hprod : Tendsto (fun n => (m n : ℝ) * p n) atTop atTop) :
    Tendsto (fun n => (1 - p n) ^ m n) atTop (𝓝 0) := by
  have hneg : Tendsto (fun n => -((m n : ℝ) * p n)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hprod
  exact squeeze_zero
    (fun n => pow_nonneg (sub_nonneg.mpr (hp1 n)) (m n))
    (fun n => one_sub_pow_le_exp (hp1 n) (m n))
    (Real.tendsto_exp_atBot.comp hneg)

noncomputable section

/-- The law of `m` independent samples with mass function `q`. -/
def iidLaw (q : PMF ℕ) (m : ℕ) : Measure (Fin m → ℕ) :=
  Measure.pi (fun _ => q.toMeasure)

instance iidLaw_isProbability (q : PMF ℕ) (m : ℕ) :
    IsProbabilityMeasure (iidLaw q m) := inferInstanceAs
      (IsProbabilityMeasure (Measure.pi (fun _ : Fin m => q.toMeasure)))

/-- The upper tail of one sample. -/
def tail (q : PMF ℕ) (h : ℕ) : ℝ≥0∞ := q.toMeasure {k | h ≤ k}

/-- Every sample is strictly below the threshold. At zero samples this is `univ`. -/
def allBelow (m h : ℕ) : Set (Fin m → ℕ) :=
  Set.univ.pi (fun _ => {k | k < h})

theorem mem_allBelow (m h : ℕ) (x : Fin m → ℕ) :
    x ∈ allBelow m h ↔ ∀ i, x i < h := by
  simp [allBelow]

theorem mem_compl_allBelow (m h : ℕ) (x : Fin m → ℕ) :
    x ∈ (allBelow m h)ᶜ ↔ ∃ i, h ≤ x i := by
  simp [mem_allBelow]

theorem measurableSet_allBelow (m h : ℕ) : MeasurableSet (allBelow m h) :=
  MeasurableSet.univ_pi (fun _ => Set.to_countable _ |>.measurableSet)

theorem tail_le_one (q : PMF ℕ) (h : ℕ) : tail q h ≤ 1 := prob_le_one

/-- Exact independent-sample maximum probability, with strict lower event and
non-strict single-sample upper tail. -/
theorem allBelow_mass (q : PMF ℕ) (m h : ℕ) :
    iidLaw q m (allBelow m h) = (1 - tail q h) ^ m := by
  have hcomp : ({k : ℕ | k < h} : Set ℕ) = {k | h ≤ k}ᶜ := by
    ext k
    simp
  have hsingle : q.toMeasure {k | k < h} = 1 - tail q h := by
    rw [hcomp, measure_compl (Set.to_countable _ |>.measurableSet)
      (measure_ne_top _ _), measure_univ]
    rfl
  rw [iidLaw, allBelow, Measure.pi_pi]
  simp only [hsingle, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem allBelow_mass_toReal (q : PMF ℕ) (m h : ℕ) :
    (iidLaw q m (allBelow m h)).toReal = (1 - (tail q h).toReal) ^ m := by
  rw [allBelow_mass, ENNReal.toReal_pow,
    ENNReal.toReal_sub_of_le (tail_le_one q h) ENNReal.one_ne_top, ENNReal.toReal_one]

theorem someAbove_mass_toReal (q : PMF ℕ) (m h : ℕ) :
    (iidLaw q m (allBelow m h)ᶜ).toReal = 1 - (1 - (tail q h).toReal) ^ m := by
  rw [measure_compl (measurableSet_allBelow m h) (measure_ne_top _ _),
    measure_univ, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
    ENNReal.toReal_one, allBelow_mass_toReal]

/-- Union and exponential bounds for the actual finite product law. -/
theorem iid_maximum_bounds (q : PMF ℕ) (m h : ℕ) :
    (iidLaw q m (allBelow m h)ᶜ).toReal ≤ (m : ℝ) * (tail q h).toReal ∧
      (iidLaw q m (allBelow m h)).toReal ≤
        Real.exp (-((m : ℝ) * (tail q h).toReal)) := by
  have hp : (tail q h).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using tail_le_one q h)
  rw [someAbove_mass_toReal, allBelow_mass_toReal]
  exact ⟨(one_sub_pow_bounds ENNReal.toReal_nonneg hp m).2, one_sub_pow_le_exp hp m⟩

/-- The no-exceedance probability tends to one when the mean count vanishes. -/
theorem allBelow_tendsto_one (q : PMF ℕ) (m h : ℕ → ℕ)
    (hprod : Tendsto (fun n => (m n : ℝ) * (tail q (h n)).toReal) atTop (𝓝 0)) :
    Tendsto (fun n => (iidLaw q (m n) (allBelow (m n) (h n))).toReal)
      atTop (𝓝 1) := by
  simp_rw [allBelow_mass_toReal]
  exact tendsto_one_sub_pow_of_mul_tendsto_zero (fun _ => ENNReal.toReal_nonneg)
    (fun n => ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using tail_le_one q (h n))) hprod

/-- The no-exceedance probability tends to zero when the mean count diverges. -/
theorem allBelow_tendsto_zero (q : PMF ℕ) (m h : ℕ → ℕ)
    (hprod : Tendsto (fun n => (m n : ℝ) * (tail q (h n)).toReal) atTop atTop) :
    Tendsto (fun n => (iidLaw q (m n) (allBelow (m n) (h n))).toReal)
      atTop (𝓝 0) := by
  simp_rw [allBelow_mass_toReal]
  exact tendsto_one_sub_pow_of_mul_tendsto_atTop
    (fun n => ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using tail_le_one q (h n))) hprod

end
end CriticalTrees.Probability
