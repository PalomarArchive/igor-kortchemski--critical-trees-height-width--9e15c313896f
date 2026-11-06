module

public import CriticalTrees.Law.CriticalTruncation
public import CriticalTrees.Law.FiniteSpan
public import CriticalTrees.Universal.FiniteVarianceBridge
public import CriticalTrees.Universal.BridgeDomination
public import CriticalTrees.Probability.Subexponential

/-!
# Subexponential critical bridge probabilities

Source `lem:probtree`, without a variance assumption on the original offspring
law. Finite critical truncations retain asymptotically all mass and eventually
preserve the full lattice. Their proved finite-variance local limit lower bound
is then transferred by pointwise product domination.

This uses a different proof from the source's binomial-mixture argument; that
argument's intermediate claims are retained separately in the coverage report.
-/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology
open CriticalTrees.StableTrees CriticalTrees.StableTrees.Scalar

namespace CriticalTrees.Universal

/-- The finite iid endpoint bridge and the genuine tree-size law obey Dwass's
identity, including the zero-size case. -/
theorem bridge_mass_eq_nat_mul_sizeMass (μ : PMF ℕ) (n : ℕ) :
    Measure.pi (fun _ : Fin n => μ.toMeasure) (countBridges n) =
      (n : ℝ≥0∞) * Law.sizeMass μ n := by
  rw [Law.sizeMass_eq_bienayme]
  exact (LocallyFinite.natCast_mul_bienaymeLaw_sizeEvent_eq_pi μ.toMeasure n).symm

/-- Admissibility is exactly positive bridge probability. A size-zero tree
cannot occur, and both sides are false at zero. -/
theorem admissible_iff_bridge_ne_zero (μ : PMF ℕ) (n : ℕ) :
    Law.Admissible μ n ↔
      Measure.pi (fun _ : Fin n => μ.toMeasure) (countBridges n) ≠ 0 := by
  rw [bridge_mass_eq_nat_mul_sizeMass]
  constructor
  · intro h
    exact mul_ne_zero (by exact_mod_cast Nat.ne_of_gt (Law.admissible_pos h))
      (ne_of_gt h)
  · intro h
    exact pos_iff_ne_zero.mpr (mul_ne_zero_iff.mp h).2

/-- No endpoint bridge has positive mass for deterministic unary offspring. -/
theorem bridge_mass_eq_zero_of_unary {μ : PMF ℕ} (hμ : μ 1 = 1) (n : ℕ) :
    Measure.pi (fun _ : Fin n => μ.toMeasure) (countBridges n) = 0 := by
  rw [bridge_mass_eq_nat_mul_sizeMass, Law.sizeMass_eq_zero_of_unary hμ, mul_zero]

/-- Positive bridge mass forces compatibility with the original integer
lattice, without a stable-attraction assumption. -/
theorem lattice_compatible_of_bridge_ne_zero (μ : PMF ℕ)
    (hc : Law.IsCritical μ) (hne : μ 1 ≠ 1) {n : ℕ}
    (hp : Measure.pi (fun _ : Fin n => μ.toMeasure) (countBridges n) ≠ 0) :
    (latticeSpan μ : ℤ) ∣ (-1 : ℤ) + n := by
  by_contra h
  have hzero : walkProb μ n (-1) = 0 := by
    simpa only [walkProb, ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast] using
      walkLaw_real_singleton_eq_zero hc hne h
  rw [walkProb_neg_one_eq_bridge_toReal] at hzero
  exact (ne_of_gt (ENNReal.toReal_pos hp (measure_ne_top _ _))) hzero

/-- Every critical offspring law has a subexponential bridge lower bound along
all times at which the bridge event has positive mass. Periodicity and infinite
variance are both allowed. -/
theorem exists_exp_bridge_lower (μ : PMF ℕ) (hc : Law.IsCritical μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Measure.pi (fun _ : Fin n => μ.toMeasure) (countBridges n) ≠ 0 →
        Real.exp (-ε * (n : ℝ)) ≤ walkProb μ n (-1) := by
  by_cases hμ : μ 1 = 1
  · exact ⟨0, fun n _ hn => False.elim (hn (bridge_mass_eq_zero_of_unary hμ n))⟩
  obtain ⟨k, hk, hμk⟩ := Law.exists_higher_atom_of_critical hc hμ
  obtain ⟨K₀, hK₀⟩ := Law.exists_cutoff_latticeSpan μ
  have hscale : Tendsto (fun K => (Law.criticalTruncationScale μ K).toReal)
      atTop (𝓝 1) := by
    simpa only [ENNReal.toReal_one, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp
        (Law.tendsto_criticalTruncationScale hc)
  have hexp : Real.exp (-ε / 2) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  obtain ⟨K₁, hK₁⟩ := (hscale.eventually (lt_mem_nhds hexp)).exists_forall_of_atTop
  let K := max (max K₀ k) K₁
  have hkK : k ≤ K := (le_max_right K₀ k).trans (le_max_left _ _)
  have hK : Law.criticalTruncationScale μ K ≠ 0 :=
    Law.criticalTruncationScale_ne_zero_of_atom μ (by omega) hkK hμk
  let q := Law.criticalTruncationPMF μ hc K hK
  have hqcritical : Law.IsCritical q := Law.criticalTruncationPMF_isCritical μ hc K hK
  have hqnonunary : q 1 ≠ 1 := Law.criticalTruncationPMF_nonunary μ hc hK hk hkK hμk
  have hqfinite : MemLp (fun j : ℕ => (j : ℝ)) 2 q.toMeasure :=
    Law.criticalTruncationPMF_memLp_two μ hc K hK
  have hqsupport : ∀ j, q j ≠ 0 ↔ j ≤ K ∧ μ j ≠ 0 := by
    intro j
    change j ∈ q.support ↔ _
    rw [Law.support_criticalTruncationPMF_eq μ hc hK hk hkK hμk]
    rfl
  have hqspan : latticeSpan q = latticeSpan μ :=
    hK₀ K ((le_max_left K₀ k).trans (le_max_left _ _)) q hqsupport
  have hs : Real.exp (-ε / 2) ≤ (Law.criticalTruncationScale μ K).toReal :=
    (hK₁ K (le_max_right _ _)).le
  obtain ⟨N, hN⟩ := exists_exp_bridge_lower_of_finiteVariance q hqcritical
    hqnonunary hqfinite (show 0 < ε / 2 by linarith)
  refine ⟨N, fun n hn hp => ?_⟩
  have hcompat : (latticeSpan q : ℤ) ∣ (-1 : ℤ) + n := by
    rw [hqspan]
    exact lattice_compatible_of_bridge_ne_zero μ hc hμ hp
  have hlow := hN n hn hcompat
  have hpow := pow_le_pow_left₀ (Real.exp_nonneg (-ε / 2)) hs n
  calc
    Real.exp (-ε * (n : ℝ)) =
        Real.exp (-ε / 2) ^ n * Real.exp (-(ε / 2) * (n : ℝ)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    _ ≤ (Law.criticalTruncationScale μ K).toReal ^ n * walkProb q n (-1) :=
      mul_le_mul hpow hlow (Real.exp_nonneg _)
        (pow_nonneg ENNReal.toReal_nonneg _)
    _ ≤ walkProb μ n (-1) := walkProb_bridge_domination μ q
      (Law.criticalTruncationScale μ K)
      (fun j => Law.scale_mul_criticalTruncationPMF_le μ hc K j hK) n

/-- The same source estimate stated directly on the actual finite iid sample
space, rather than the recursively defined convolution walk. -/
theorem exists_exp_iid_bridge_lower (μ : PMF ℕ) (hc : Law.IsCritical μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Measure.pi (fun _ : Fin n => μ.toMeasure) (countBridges n) ≠ 0 →
        Real.exp (-ε * (n : ℝ)) ≤
          (Measure.pi (fun _ : Fin n => μ.toMeasure) (countBridges n)).toReal := by
  simpa only [walkProb_neg_one_eq_bridge_toReal] using exists_exp_bridge_lower μ hc hε

/-- The exponential lower bound holds eventually on the exact admissible-size
filter used for conditioned trees. -/
theorem eventually_exp_bridge_lower (μ : PMF ℕ) (hc : Law.IsCritical μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ (n : ℕ) in Law.admissibleAtTop μ,
      Real.exp (-ε * (n : ℝ)) ≤ walkProb μ n (-1) := by
  obtain ⟨N, hN⟩ := exists_exp_bridge_lower μ hc hε
  have hadm : ∀ᶠ n in Law.admissibleAtTop μ, Law.Admissible μ n :=
    (Filter.eventually_principal.mpr (fun n hn => hn)).filter_mono inf_le_right
  filter_upwards [(eventually_ge_atTop N).filter_mono
    (show Law.admissibleAtTop μ ≤ atTop from inf_le_left), hadm] with n hn ha
  exact hN n hn ((admissible_iff_bridge_ne_zero μ n).mp ha)

/-- Source `lem:probtree` in its logarithmic formulation: no finite-variance or
nonperiodicity assumption is imposed on the original law. -/
theorem tendsto_log_bridge_div (μ : PMF ℕ) (hc : Law.IsCritical μ) :
    Tendsto (fun n : ℕ => Real.log (walkProb μ n (-1)) / (n : ℝ))
      (Law.admissibleAtTop μ) (𝓝 0) := by
  have hp : ∀ᶠ (n : ℕ) in Law.admissibleAtTop μ,
      0 < walkProb μ n (-1) ∧ walkProb μ n (-1) ≤ 1 := by
    have hadm : ∀ᶠ n in Law.admissibleAtTop μ, Law.Admissible μ n :=
      (Filter.eventually_principal.mpr (fun n hn => hn)).filter_mono inf_le_right
    filter_upwards [hadm] with n hn
    rw [walkProb_neg_one_eq_bridge_toReal]
    exact ⟨ENNReal.toReal_pos ((admissible_iff_bridge_ne_zero μ n).mp hn)
      (measure_ne_top _ _), by
        exact le_trans (ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one))
          (by simp)⟩
  exact Probability.tendsto_log_div_zero_of_exp_lower inf_le_left hp
    (fun ε hε => eventually_exp_bridge_lower μ hc hε)

end CriticalTrees.Universal
