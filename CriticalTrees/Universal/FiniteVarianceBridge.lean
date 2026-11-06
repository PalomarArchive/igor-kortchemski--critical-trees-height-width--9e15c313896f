module

public import CriticalTrees.Law.CriticalSupport
public import CriticalTrees.StableTrees.Scalar.FiniteVariance
public import CriticalTrees.StableTrees.Scalar.LocalLimit
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Lattice bridge lower bounds from finite variance

The first lemma extracts a positive local lower bound at all sufficiently large
lattice-compatible times, without assuming positivity of the point probability.
The finite-variance specialization constructs stable attraction from the actual
second moment before applying the local limit theorem. These are ingredients
for `lem:probtree`, not that lemma for arbitrary critical offspring laws.

The local-limit/density argument adapts the large-time part of
`BGW/StableTrees/Scalar/ForestBounds.lean`, `exists_lower_bound_neg_one`, in the
local Apache-2.0 BGW development maintained by Igor Kortchemski. The finite-time
minimum argument is not needed here. See THIRD_PARTY_NOTICES.md.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology
open CriticalTrees.StableTrees CriticalTrees.StableTrees.Scalar

namespace CriticalTrees.Universal

/-- Stable attraction gives a lower bound at the endpoint `-1` at every large
lattice-compatible time. No positivity of the endpoint mass is assumed. -/
theorem exists_lattice_bridge_lower (μ : PMF ℕ) {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (latticeSpan μ : ℤ) ∣ (-1 : ℤ) + n → c / a n ≤ walkProb μ n (-1) := by
  let L : ℝ := (latticeSpan μ : ℝ) * stableDensity α 0
  have hd : (0 : ℝ) < latticeSpan μ := by
    exact_mod_cast latticeSpan_pos h.critical h.nondegenerate
  have hL : 0 < L := mul_pos hd (stableDensity_zero_pos h.alpha_mem)
  have harg : Tendsto (fun n => (-1 : ℝ) / a n) atTop (𝓝 0) :=
    (CriticalTrees.StableTrees.Scalar.tendsto_atTop h).const_div_atTop (-1)
  have hden : Tendsto
      (fun n => (latticeSpan μ : ℝ) * stableDensity α ((-1 : ℝ) / a n))
      atTop (𝓝 L) :=
    ((continuous_stableDensity h.alpha_mem).continuousAt.tendsto.comp harg).const_mul _
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hden (L / 4) (by positivity)
  obtain ⟨N₁, hN₁⟩ := localLimit h (show 0 < L / 4 by positivity)
  refine ⟨L / 2, half_pos hL, max (max N₀ N₁) 1, ?_⟩
  intro n hn hcompat
  have hn₀ : N₀ ≤ n := (le_max_left N₀ N₁).trans
    ((le_max_left (max N₀ N₁) 1).trans hn)
  have hn₁ : N₁ ≤ n := (le_max_right N₀ N₁).trans
    ((le_max_left (max N₀ N₁) 1).trans hn)
  have hnpos : 1 ≤ n := (le_max_right (max N₀ N₁) 1).trans hn
  have hll := hN₁ n hn₁ (-1) hcompat
  have hclose := hN₀ n hn₀
  rw [Real.dist_eq] at hclose
  have hlo := (abs_le.1 hll).1
  have hdenlo := (abs_lt.1 hclose).1
  norm_num only [Int.cast_neg, Int.cast_one] at hlo
  rw [div_le_iff₀ (h.pos n hnpos)]
  nlinarith

/-- For an actual critical finite-variance law the lattice bridge mass is
bounded below by a positive constant times `1 / sqrt n`. The attraction
hypothesis is proved by the imported Gaussian construction. -/
theorem exists_sqrt_bridge_lower_of_finiteVariance (μ : PMF ℕ)
    (hc : Law.IsCritical μ) (hne : μ 1 ≠ 1)
    (hfinite : MemLp (fun k : ℕ => (k : ℝ)) 2 μ.toMeasure) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (latticeSpan μ : ℤ) ∣ (-1 : ℤ) + n →
        c / Real.sqrt n ≤ walkProb μ n (-1) := by
  let C : ℝ := Real.sqrt (∫ z : ℤ, (z : ℝ) ^ 2 ∂stepLaw μ) / Real.sqrt 2
  have hC : 0 < C := div_pos
    (Real.sqrt_pos.2 (step_secondMoment_pos hc hne hfinite))
    (Real.sqrt_pos.2 (by norm_num))
  have hdomain : StableDomain μ 2 (fun n : ℕ => C * Real.sqrt n) :=
    stableDomain_of_finiteVariance hc hne hfinite
  obtain ⟨c, hcpos, N, hN⟩ := exists_lattice_bridge_lower μ hdomain
  refine ⟨c / C, div_pos hcpos hC, N, ?_⟩
  intro n hn hcompat
  simpa only [div_div] using hN n hn hcompat

/-- Every positive inverse-square-root lower bound eventually dominates an
exponentially decaying function. -/
theorem eventually_exp_le_div_sqrt {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ (n : ℕ) in atTop, Real.exp (-ε * (n : ℝ)) ≤ c / Real.sqrt n := by
  have hlim : Tendsto (fun n : ℕ => Real.sqrt n * Real.exp (-ε * (n : ℝ)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_eq_rpow] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) ε hε).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hlim.eventually (gt_mem_nhds hc), eventually_ge_atTop 1] with n hn hn1
  have hsqrt : 0 < Real.sqrt n :=
    Real.sqrt_pos.2 (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn1))
  apply (le_div_iff₀ hsqrt).2
  simpa only [mul_comm] using hn.le

/-- The finite-variance case of the desired exponential lower estimate, valid
at every sufficiently large lattice-compatible time. Periodicity is retained. -/
theorem exists_exp_bridge_lower_of_finiteVariance (μ : PMF ℕ)
    (hc : Law.IsCritical μ) (hne : μ 1 ≠ 1)
    (hfinite : MemLp (fun k : ℕ => (k : ℝ)) 2 μ.toMeasure)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (latticeSpan μ : ℤ) ∣ (-1 : ℤ) + n →
        Real.exp (-ε * (n : ℝ)) ≤ walkProb μ n (-1) := by
  obtain ⟨c, hcpos, N₀, hN₀⟩ := exists_sqrt_bridge_lower_of_finiteVariance μ hc hne hfinite
  obtain ⟨N₁, hN₁⟩ := (eventually_exp_le_div_sqrt hcpos hε).exists_forall_of_atTop
  refine ⟨max N₀ N₁, ?_⟩
  intro n hn hcompat
  exact (hN₁ n ((le_max_right N₀ N₁).trans hn)).trans
    (hN₀ n ((le_max_left N₀ N₁).trans hn) hcompat)

end CriticalTrees.Universal
