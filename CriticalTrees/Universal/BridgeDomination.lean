module

public import CriticalTrees.LocallyFinite.ForestWalkLaw
public import CriticalTrees.StableTrees.Scalar.WalkVector

/-!
# Domination of finite iid bridge probabilities

Pointwise domination of scaled offspring masses gives domination of every
finite iid event. The convolution walk law is explicitly identified with its
finite iid offspring-count bridge event. No asymptotic or local-limit estimate
is assumed here.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators
open CriticalTrees.StableTrees CriticalTrees.StableTrees.Scalar

namespace CriticalTrees.Universal

/-- A scaled pointwise comparison of offspring masses survives every finite
product event, not only the endpoint bridge event. -/
theorem iid_event_mass_domination (μ q : PMF ℕ) (s : ℝ≥0∞)
    (hs : ∀ k : ℕ, s * q k ≤ μ k) (n : ℕ) (A : Set (Fin n → ℕ)) :
    s ^ n * Measure.pi (fun _ : Fin n => q.toMeasure) A ≤
      Measure.pi (fun _ : Fin n => μ.toMeasure) A := by
  classical
  have hμ (k : ℕ) : μ.toMeasure {k} = μ k :=
    μ.toMeasure_apply_singleton k (measurableSet_singleton k)
  have hq (k : ℕ) : q.toMeasure {k} = q k :=
    q.toMeasure_apply_singleton k (measurableSet_singleton k)
  rw [pi_eq_tsum_indicator q.toMeasure A, pi_eq_tsum_indicator μ.toMeasure A]
  simp only [hμ, hq]
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro ω
  by_cases hA : ω ∈ A
  · rw [Set.indicator_of_mem hA, Set.indicator_of_mem hA]
    have hprod : (∏ i : Fin n, s * q (ω i)) ≤ ∏ i : Fin n, μ (ω i) :=
      Finset.prod_le_prod fun i _ => hs (ω i)
    simpa only [Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin] using hprod
  · simp [Set.indicator, hA]

/-- Pointwise dominated offspring masses give the same scaled comparison for
actual finite iid bridges, with no positive-mass or aperiodicity assumption. -/
theorem bridge_mass_domination (μ q : PMF ℕ) (s : ℝ≥0∞)
    (hs : ∀ k : ℕ, s * q k ≤ μ k) (n : ℕ) :
    s ^ n * Measure.pi (fun _ : Fin n => q.toMeasure) (countBridges n) ≤
      Measure.pi (fun _ : Fin n => μ.toMeasure) (countBridges n) :=
  iid_event_mass_domination μ q s hs n (countBridges n)

/-- The scalar convolution endpoint is the genuine finite iid count bridge. -/
theorem walkLaw_neg_one_eq_pi_countBridges (μ : PMF ℕ) (n : ℕ) :
    walkLaw μ n {(-1 : ℤ)} =
      Measure.pi (fun _ : Fin n => μ.toMeasure) (countBridges n) := by
  rw [walkLaw_eq_map_offspring_sum,
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  congr 1
  ext ω
  change (∑ i : Fin n, ((ω i : ℤ) - 1)) = (-1 : ℤ) ↔ ∑ i, ω i + 1 = n
  have hsum : (∑ i : Fin n, ((ω i : ℤ) - 1)) = ((∑ i, ω i : ℕ) : ℤ) - n := by
    simp [Finset.sum_sub_distrib]
  rw [hsum]
  omega

/-- `walkProb` agrees with the real probability of the original count-bridge event. -/
theorem walkProb_neg_one_eq_bridge_toReal (μ : PMF ℕ) (n : ℕ) :
    walkProb μ n (-1) =
      (Measure.pi (fun _ : Fin n => μ.toMeasure) (countBridges n)).toReal := by
  rw [walkProb, ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast,
    Measure.real_def, walkLaw_neg_one_eq_pi_countBridges]

/-- Real-valued bridge domination, with the exact same two offspring laws.
No local-limit conclusion or positivity assumption is hidden in this inequality. -/
theorem walkProb_bridge_domination (μ q : PMF ℕ) (s : ℝ≥0∞)
    (hs : ∀ k : ℕ, s * q k ≤ μ k) (n : ℕ) :
    s.toReal ^ n * walkProb q n (-1) ≤ walkProb μ n (-1) := by
  rw [walkProb_neg_one_eq_bridge_toReal, walkProb_neg_one_eq_bridge_toReal]
  have h := ENNReal.toReal_mono
    (measure_ne_top (Measure.pi (fun _ : Fin n => μ.toMeasure)) (countBridges n))
    (bridge_mass_domination μ q s hs n)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow] using h

end CriticalTrees.Universal
