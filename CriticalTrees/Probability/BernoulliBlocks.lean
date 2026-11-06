module

public import CriticalTrees.Probability.ForestMax
public import Mathlib.Data.List.OfFn
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Tactic.Linarith

/-!
# Independent all-head blocks

The sample space is an actual array of independent Bool variables: `m` blocks,
each containing `ℓ` coordinates, with the prescribed PMF at every coordinate.
The probability that every block fails to consist entirely of heads is exactly
`(1-p^ℓ)^m`. The flattened array contains an ordinary consecutive all-head run
whenever one of these disjoint blocks succeeds.

These are independent-block probability helpers. They do not identify the
paper's dependent good-index coins with this product law, or prove its full
almost-sure longest-run statement.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace CriticalTrees.Probability

noncomputable section

/-- The actual law of one block of independent Bool variables. -/
def boolBlockLaw (μ : PMF Bool) (ℓ : ℕ) : Measure (Fin ℓ → Bool) :=
  Measure.pi (fun _ => μ.toMeasure)

instance boolBlockLaw_isProbability (μ : PMF Bool) (ℓ : ℕ) :
    IsProbabilityMeasure (boolBlockLaw μ ℓ) := inferInstanceAs
      (IsProbabilityMeasure (Measure.pi (fun _ : Fin ℓ => μ.toMeasure)))

/-- The actual product law of `m` independent blocks, each of length `ℓ`. -/
def boolBlocksLaw (μ : PMF Bool) (m ℓ : ℕ) : Measure (Fin m → Fin ℓ → Bool) :=
  Measure.pi (fun _ => boolBlockLaw μ ℓ)

instance boolBlocksLaw_isProbability (μ : PMF Bool) (m ℓ : ℕ) :
    IsProbabilityMeasure (boolBlocksLaw μ m ℓ) := inferInstanceAs
      (IsProbabilityMeasure (Measure.pi (fun _ : Fin m => boolBlockLaw μ ℓ)))

/-- Every coordinate in this block is a head. At length zero this is `univ`. -/
def allHeads (ℓ : ℕ) : Set (Fin ℓ → Bool) :=
  Set.univ.pi (fun _ => {true})

theorem mem_allHeads (ℓ : ℕ) (b : Fin ℓ → Bool) :
    b ∈ allHeads ℓ ↔ ∀ j, b j = true := by
  simp [allHeads]

theorem measurableSet_allHeads (ℓ : ℕ) : MeasurableSet (allHeads ℓ) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_singleton true)

/-- Every one of the chosen disjoint blocks has a non-head coordinate. -/
def allBlocksFail (m ℓ : ℕ) : Set (Fin m → Fin ℓ → Bool) :=
  Set.univ.pi (fun _ => (allHeads ℓ)ᶜ)

theorem mem_allBlocksFail (m ℓ : ℕ) (ω : Fin m → Fin ℓ → Bool) :
    ω ∈ allBlocksFail m ℓ ↔ ∀ i, ¬∀ j, ω i j = true := by
  simp [allBlocksFail, mem_allHeads]

theorem mem_compl_allBlocksFail (m ℓ : ℕ) (ω : Fin m → Fin ℓ → Bool) :
    ω ∈ (allBlocksFail m ℓ)ᶜ ↔ ∃ i, ∀ j, ω i j = true := by
  simp [mem_allBlocksFail]

theorem measurableSet_allBlocksFail (m ℓ : ℕ) : MeasurableSet (allBlocksFail m ℓ) :=
  MeasurableSet.univ_pi (fun _ => (measurableSet_allHeads ℓ).compl)

/-- Exact probability of an all-head block under the product of the input PMF. -/
theorem allHeads_mass (μ : PMF Bool) (ℓ : ℕ) :
    boolBlockLaw μ ℓ (allHeads ℓ) = (μ true) ^ ℓ := by
  rw [boolBlockLaw, allHeads, Measure.pi_pi]
  simp only [PMF.toMeasure_apply_singleton μ true (measurableSet_singleton true),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem allHeads_mass_le_one (μ : PMF Bool) (ℓ : ℕ) : (μ true) ^ ℓ ≤ 1 := by
  rw [← allHeads_mass μ ℓ]
  exact prob_le_one

/-- Exact failure probability for all independent blocks, including zero blocks
and blocks of length zero. -/
theorem allBlocksFail_mass (μ : PMF Bool) (m ℓ : ℕ) :
    boolBlocksLaw μ m ℓ (allBlocksFail m ℓ) = (1 - (μ true) ^ ℓ) ^ m := by
  have hsingle : boolBlockLaw μ ℓ (allHeads ℓ)ᶜ = 1 - (μ true) ^ ℓ := by
    rw [measure_compl (measurableSet_allHeads ℓ) (measure_ne_top _ _),
      measure_univ, allHeads_mass]
  rw [boolBlocksLaw, allBlocksFail, Measure.pi_pi]
  simp only [hsingle, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem allBlocksFail_mass_toReal (μ : PMF Bool) (m ℓ : ℕ) :
    (boolBlocksLaw μ m ℓ (allBlocksFail m ℓ)).toReal =
      (1 - (μ true).toReal ^ ℓ) ^ m := by
  rw [allBlocksFail_mass, ENNReal.toReal_pow,
    ENNReal.toReal_sub_of_le (allHeads_mass_le_one μ ℓ) ENNReal.one_ne_top,
    ENNReal.toReal_one, ENNReal.toReal_pow]

theorem someAllHeads_mass_toReal (μ : PMF Bool) (m ℓ : ℕ) :
    (boolBlocksLaw μ m ℓ (allBlocksFail m ℓ)ᶜ).toReal =
      1 - (1 - (μ true).toReal ^ ℓ) ^ m := by
  rw [measure_compl (measurableSet_allBlocksFail m ℓ) (measure_ne_top _ _),
    measure_univ, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
    ENNReal.toReal_one, allBlocksFail_mass_toReal]

theorem head_block_probability_le_one (μ : PMF Bool) (ℓ : ℕ) :
    (μ true).toReal ^ ℓ ≤ 1 := by
  rw [← ENNReal.toReal_pow]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using allHeads_mass_le_one μ ℓ)

/-- The quantitative independent-block bound for the actual product law. -/
theorem allBlocksFail_le_exp (μ : PMF Bool) (m ℓ : ℕ) :
    (boolBlocksLaw μ m ℓ (allBlocksFail m ℓ)).toReal ≤
      Real.exp (-((m : ℝ) * (μ true).toReal ^ ℓ)) := by
  rw [allBlocksFail_mass_toReal]
  exact one_sub_pow_le_exp (head_block_probability_le_one μ ℓ) m

/-- Reading blocks consecutively gives a word of length `m*ℓ`. -/
def flattenBlocks {m ℓ : ℕ} (ω : Fin m → Fin ℓ → Bool) : List Bool :=
  List.ofFn (fun k : Fin (m * ℓ) =>
    let ij := finProdFinEquiv.symm k
    ω ij.1 ij.2)

@[simp]
theorem length_flattenBlocks {m ℓ : ℕ} (ω : Fin m → Fin ℓ → Bool) :
    (flattenBlocks ω).length = m * ℓ := by
  simp [flattenBlocks]

/-- The coordinate in block `i` at offset `j` is exactly the corresponding
coordinate of the flattened word. -/
theorem flattenBlocks_get {m ℓ : ℕ} (ω : Fin m → Fin ℓ → Bool)
    (i : Fin m) (j : Fin ℓ) :
    (flattenBlocks ω)[i.val * ℓ + j.val]? = some (ω i j) := by
  have hindex : ((finProdFinEquiv (i, j) : Fin (m * ℓ)) : ℕ) =
      i.val * ℓ + j.val := by
    change j.val + ℓ * i.val = i.val * ℓ + j.val
    ac_rfl
  have hget : (flattenBlocks ω)[(finProdFinEquiv (i, j)).val]? =
      some (ω i j) := by
    unfold flattenBlocks
    rw [List.getElem?_eq_getElem (by
      simpa only [List.length_ofFn] using (finProdFinEquiv (i, j)).isLt)]
    rw [List.getElem_ofFn]
    change some (ω (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
      (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2) = some (ω i j)
    rw [Equiv.symm_apply_apply]
  simpa only [hindex] using hget

/-- An ordinary consecutive run in a finite word, with an explicit start and
all its coordinates inside the word. -/
def HasHeadRun (ℓ : ℕ) (w : List Bool) : Prop :=
  ∃ start : ℕ, start + ℓ ≤ w.length ∧
    ∀ j : Fin ℓ, w[start + j.val]? = some true

/-- A successful independent block witnesses a consecutive run at `i*ℓ`. -/
theorem hasHeadRun_of_allHeads {m ℓ : ℕ} (ω : Fin m → Fin ℓ → Bool)
    (i : Fin m) (hi : ω i ∈ allHeads ℓ) : HasHeadRun ℓ (flattenBlocks ω) := by
  refine ⟨i.val * ℓ, ?_, ?_⟩
  · rw [length_flattenBlocks, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right ℓ (Nat.succ_le_of_lt i.isLt)
  · intro j
    rw [flattenBlocks_get, (mem_allHeads ℓ (ω i)).mp hi j]

/-- In particular the complement of the all-block-failure event has its literal
finite-word meaning; this is not an unidentified abstract run event. -/
theorem hasHeadRun_of_not_allBlocksFail {m ℓ : ℕ} (ω : Fin m → Fin ℓ → Bool)
    (hω : ω ∈ (allBlocksFail m ℓ)ᶜ) : HasHeadRun ℓ (flattenBlocks ω) := by
  obtain ⟨i, hi⟩ := (mem_compl_allBlocksFail m ℓ ω).mp hω
  exact hasHeadRun_of_allHeads ω i ((mem_allHeads ℓ (ω i)).mpr hi)

/-- Failing to have any run is contained in failing at all the prescribed
disjoint blocks; other runs may cross a block boundary. -/
theorem noHeadRun_subset_allBlocksFail (m ℓ : ℕ) :
    {ω : Fin m → Fin ℓ → Bool | ¬HasHeadRun ℓ (flattenBlocks ω)} ⊆
      allBlocksFail m ℓ := by
  intro ω hω
  by_contra hfail
  exact hω (hasHeadRun_of_not_allBlocksFail ω hfail)

/-- The independent-block estimate bounds failure of any consecutive run in
the actual flattened finite iid sample. -/
theorem noHeadRun_le_exp (μ : PMF Bool) (m ℓ : ℕ) :
    (boolBlocksLaw μ m ℓ
      {ω | ¬HasHeadRun ℓ (flattenBlocks ω)}).toReal ≤
      Real.exp (-((m : ℝ) * (μ true).toReal ^ ℓ)) := by
  exact (ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono (noHeadRun_subset_allBlocksFail m ℓ))).trans
    (allBlocksFail_le_exp μ m ℓ)

/-- Divergence of the expected number of all-head disjoint blocks implies that
the probability all blocks fail tends to zero. Block counts and lengths may vary. -/
theorem allBlocksFail_tendsto_zero (μ : PMF Bool) (m ℓ : ℕ → ℕ)
    (hprod : Tendsto (fun n => (m n : ℝ) * (μ true).toReal ^ ℓ n) atTop atTop) :
    Tendsto (fun n => (boolBlocksLaw μ (m n) (ℓ n)
      (allBlocksFail (m n) (ℓ n))).toReal) atTop (𝓝 0) := by
  simp_rw [allBlocksFail_mass_toReal]
  exact tendsto_one_sub_pow_of_mul_tendsto_atTop
    (fun n => head_block_probability_le_one μ (ℓ n)) hprod

/-- The same assumption produces an ordinary consecutive head run in the
flattened sample with probability tending to one. -/
theorem noHeadRun_tendsto_zero (μ : PMF Bool) (m ℓ : ℕ → ℕ)
    (hprod : Tendsto (fun n => (m n : ℝ) * (μ true).toReal ^ ℓ n) atTop atTop) :
    Tendsto (fun n => (boolBlocksLaw μ (m n) (ℓ n)
      {ω | ¬HasHeadRun (ℓ n) (flattenBlocks ω)}).toReal) atTop (𝓝 0) := by
  exact squeeze_zero (fun _ => ENNReal.toReal_nonneg)
    (fun n => ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (noHeadRun_subset_allBlocksFail (m n) (ℓ n))))
    (allBlocksFail_tendsto_zero μ m ℓ hprod)

end
end CriticalTrees.Probability
