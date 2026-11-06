module

public import CriticalTrees.Law.SubsequenceLimsup
public import CriticalTrees.Tree.Geometry
public import Mathlib.Analysis.SpecificLimits.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Maximal-degree probability limits from actual subsequence lower-tail bounds -/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace CriticalTrees.Law

/-- Strict threshold slack turns a vanishing cutoff lower tail into the exact
strict source event. No global assumptions on the threshold function are needed. -/
theorem tendsto_sizeLaw_maxDegree_strict_of_cutoffs (μ : PMF ℕ)
    (m n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hadm : ∀ i, Admissible μ (m i)) (f : ℕ → ℝ)
    (hthreshold : ∀ i, (m i : ℝ) / f (m i) < (n i : ℝ))
    (hbad : ∀ i, (sizeLaw μ (m i) {t : PlaneTree | t.maxDegree < n i}).toReal ≤
      1 / (n i : ℝ)) :
    Tendsto (fun i => (sizeLaw μ (m i)
      {t : PlaneTree | (m i : ℝ) / f (m i) < (t.maxDegree : ℝ)}).toReal) atTop (𝓝 1) := by
  let G : ℕ → ℝ := fun i => (sizeLaw μ (m i)
    {t : PlaneTree | (m i : ℝ) / f (m i) < (t.maxDegree : ℝ)}).toReal
  have hupper (i : ℕ) : G i ≤ 1 := sizeLaw_real_le_one μ (m i) _
  have hlower (i : ℕ) : 1 - 1 / (n i : ℝ) ≤ G i := by
    let : IsProbabilityMeasure (sizeLaw μ (m i)) := isProbabilityMeasure_sizeLaw μ (hadm i)
    let A : Set PlaneTree := {t | t.maxDegree < n i}
    let E : Set PlaneTree := {t | (m i : ℝ) / f (m i) < (t.maxDegree : ℝ)}
    have hsub : Aᶜ ⊆ E := by
      intro t ht
      change ¬t.maxDegree < n i at ht
      have hnat : n i ≤ t.maxDegree := Nat.le_of_not_gt ht
      change (m i : ℝ) / f (m i) < (t.maxDegree : ℝ)
      exact (hthreshold i).trans_le (by exact_mod_cast hnat)
    have hcompl := probReal_compl_eq_one_sub (μ := sizeLaw μ (m i)) A.to_countable.measurableSet
    change (sizeLaw μ (m i) Aᶜ).toReal = 1 - (sizeLaw μ (m i) A).toReal at hcompl
    have hmono : (sizeLaw μ (m i) Aᶜ).toReal ≤ G i :=
      ENNReal.toReal_mono (sizeLaw_apply_ne_top μ (m i) E) (measure_mono hsub)
    have hbad_i : (sizeLaw μ (m i) A).toReal ≤ 1 / (n i : ℝ) := hbad i
    linarith
  have hinv : Tendsto (fun i => 1 / (n i : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hn
  have hgap : Tendsto (fun i => (1 : ℝ) - G i) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun i => sub_nonneg.mpr (hupper i))
      (Eventually.of_forall fun i => ?_) hinv
    linarith [hlower i]
  have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hgood := hconst.sub hgap
  change Tendsto (fun i => 1 - (1 - G i)) atTop (𝓝 ((1 : ℝ) - 0)) at hgood
  have hfun : (fun i => 1 - (1 - G i)) = G := by funext i; ring
  have hval : (1 : ℝ) - 0 = 1 := by ring
  rw [hfun, hval] at hgood
  exact hgood

theorem sizeLaw_maxDegree_limsup_eq_one_of_cutoffs (μ : PMF ℕ)
    (m n : ℕ → ℕ) (hm : StrictMono m) (hn : Tendsto n atTop atTop)
    (hadm : ∀ i, Admissible μ (m i)) (f : ℕ → ℝ)
    (hthreshold : ∀ i, (m i : ℝ) / f (m i) < (n i : ℝ))
    (hbad : ∀ i, (sizeLaw μ (m i) {t : PlaneTree | t.maxDegree < n i}).toReal ≤
      1 / (n i : ℝ)) :
    Filter.limsup (fun k => (sizeLaw μ k
      {t : PlaneTree | (k : ℝ) / f k < (t.maxDegree : ℝ)}).toReal) (admissibleAtTop μ) = 1 := by
  apply sizeLaw_limsup_eq_one_of_subsequence μ
    (fun k => {t : PlaneTree | (k : ℝ) / f k < (t.maxDegree : ℝ)}) m hm hadm
  exact tendsto_sizeLaw_maxDegree_strict_of_cutoffs μ m n hn hadm f hthreshold hbad

end CriticalTrees.Law
