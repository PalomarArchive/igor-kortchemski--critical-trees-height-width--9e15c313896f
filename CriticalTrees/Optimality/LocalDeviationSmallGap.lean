module

public import CriticalTrees.Optimality.UnaryTiltRatios
public import CriticalTrees.Optimality.UnaryTiltUniform
public import CriticalTrees.Optimality.UnaryTiltRateEstimates
public import CriticalTrees.Optimality.UniformNearMeanRatio
public import CriticalTrees.Probability.ExponentialGapAbsorption

/-! # The bounded lattice-gap case of the local-deviation ratio estimate -/

@[expose] public section

open MeasureTheory Filter CriticalTrees.Probability
open scoped BigOperators NNReal Topology

namespace CriticalTrees.Optimality

theorem localDeviation_integer_gap_ge_one {m : ℕ} (hm : 1 ≤ m)
    {δ s r : ℝ} (hsr : s < r) {k l : ℤ}
    (hk : (k : ℝ) = -(δ - r) * (m : ℝ))
    (hl : (l : ℝ) = -(δ - s) * (m : ℝ)) :
    1 ≤ (r - s) * (m : ℝ) := by
  have hgap : ((k - l : ℤ) : ℝ) = (r - s) * (m : ℝ) := by
    push_cast
    nlinarith [hk, hl]
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hgapR : (0 : ℝ) < ((k - l : ℤ) : ℝ) := by
    rw [hgap]
    exact mul_pos (sub_pos.mpr hsr) hmR
  have hgapZ : (0 : ℤ) < k - l := by exact_mod_cast hgapR
  have honeZ : (1 : ℤ) ≤ k - l := by omega
  have honeR : (1 : ℝ) ≤ ((k - l : ℤ) : ℝ) := by exact_mod_cast honeZ
  rwa [hgap] at honeR

theorem localDeviation_midpoint_residuals {m : ℕ} (hm : 1 ≤ m)
    {δ s r D : ℝ} (hδ : 0 ≤ δ) (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ δ)
    (hD : 0 ≤ D) (hd : (r - s) * (m : ℝ) ≤ D) {k l : ℤ}
    (hk : (k : ℝ) = -(δ - r) * (m : ℝ))
    (hl : (l : ℝ) = -(δ - s) * (m : ℝ)) :
    |(k : ℝ) - (m : ℝ) * (-δ + (r + s) / 2)| ≤ D + δ ∧
      |(l : ℝ) - ((m - 1 : ℕ) : ℝ) * (-δ + (r + s) / 2)| ≤ D + δ := by
  let u : ℝ := (r + s) / 2
  let d : ℝ := (r - s) * (m : ℝ)
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have huδ : u ≤ δ := by dsimp [u]; linarith
  have hd0 : 0 ≤ d := mul_nonneg (sub_nonneg.mpr hsr) (Nat.cast_nonneg m)
  have hdD : d ≤ D := hd
  have hmR : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hm
  have hkres : (k : ℝ) - (m : ℝ) * (-δ + u) = d / 2 := by
    dsimp [u, d]
    nlinarith [hk]
  have hlres : (l : ℝ) - ((m - 1 : ℕ) : ℝ) * (-δ + u) = -d / 2 - δ + u := by
    have hmcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by linarith
    rw [hmcast]
    dsimp [u, d]
    nlinarith [hl]
  constructor
  · rw [hkres, abs_of_nonneg (by linarith : 0 ≤ d / 2)]
    linarith
  · rw [hlres, abs_le]
    constructor <;> linarith

/-- The bounded positive integer-gap case, with the same midpoint tilt in both
sum probabilities. Constants and the eventual threshold precede all parameters. -/
theorem eventually_local_deviation_small_gap {K : ℕ}
    (ν : Fin (K + 1) → ℝ≥0) (h0 : 0 < ν 0)
    (h1 : ∃ j, j.val = 1 ∧ 0 < ν j)
    (hhigher : ∃ j, 2 ≤ j.val ∧ 0 < ν j)
    (ε δ : ℝ) (_hε : 0 < ε) (hδ : 0 < δ)
    (hmass : ∑ i, (ν i : ℝ) = 1 - ε)
    (hmean : (∑ i, (i.val : ℝ) * (ν i : ℝ)) + ε = 1 - δ)
    (D : ℝ) (hD : 1 ≤ D) :
    ∀ᶠ m : ℕ in atTop, ∀ c : ℝ≥0, (c : ℝ) ≤ ε →
      ∀ s r : ℝ, 0 ≤ s → s < δ → max s (δ / 2) < r → r ≤ δ →
      ∀ k l : ℤ,
        (k : ℝ) = -(δ - r) * (m : ℝ) →
        (l : ℝ) = -(δ - s) * (m : ℝ) →
        (r - s) * (m : ℝ) ≤ D →
        0 < integerSumMass (unaryPerturbationLaw ν h0 c) (m - 1) l ∧
        integerSumMass (unaryPerturbationLaw ν h0 c) m k /
            integerSumMass (unaryPerturbationLaw ν h0 c) (m - 1) l ≤
          (Real.exp (-(δ / (4 * ((K : ℝ) + 1) ^ 2)) / 4)) ^ ((r - s) * (m : ℝ)) := by
  have hK : 1 ≤ K := by
    obtain ⟨j, hj, _⟩ := hhigher
    have := j.isLt
    omega
  let a : ℝ := δ / (4 * ((K : ℝ) + 1) ^ 2)
  let η : ℝ := Real.exp (a / 2) - 1
  let R : ℝ := D + δ
  have ha : 0 < a := by dsimp [a]; positivity
  have hη : 0 < η := sub_pos.mpr (Real.one_lt_exp_iff.mpr (half_pos ha))
  have hηexp : 1 + η ≤ Real.exp (a / 2) := by dsimp [η]; linarith
  have hR : 0 ≤ R := by dsimp [R]; linarith
  obtain ⟨L, hL, htilt⟩ := exists_unaryTilt_prescribed_mean ν h0 hhigher ε δ hδ.le hmass hmean
  obtain ⟨γ, hγ, hγhalf, hatoms⟩ := exists_unaryTilt_uniform_adjacent_atoms ν h0 h1 ε L hmass
  have hnear := eventually_uniform_near_mean_mass_ratio
    (((K : ℝ) + 1) ^ 2 + 1) (((K : ℝ) + 1) ^ 3 + 1) γ
    (by positivity) (by positivity) hγ hγhalf R η hR hη
  filter_upwards [hnear, eventually_ge_atTop 1] with m hnear hm
  intro c hc s r hs hsδ hrmax hrδ k l hk hl hdD
  let u : ℝ := (r + s) / 2
  let d : ℝ := (r - s) * (m : ℝ)
  have hsr : s < r := lt_of_le_of_lt (le_max_left _ _) hrmax
  have hrhalf : δ / 2 < r := lt_of_le_of_lt (le_max_right _ _) hrmax
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have huδ : u ≤ δ := by dsimp [u]; linarith
  have huquarter : δ / 4 ≤ u := by dsimp [u]; linarith
  have hd1 : 1 ≤ d := localDeviation_integer_gap_ge_one hm hsr hk hl
  have hd0 : 0 ≤ d := by linarith
  have hgap : (k : ℝ) - (l : ℝ) = d := by dsimp [d]; nlinarith [hk, hl]
  obtain ⟨θ, hθ, htarget⟩ := htilt c hc u hu huδ
  have hθa : a ≤ θ := by
    have hgapθ := unaryTilt_ge_target_gap hK ν h0 c ε δ u θ hδ.le hc hθ.1 hmass hmean htarget
    calc
      a = (δ / 4) / ((K : ℝ) + 1) ^ 2 := by dsimp [a]; rw [div_div]
      _ ≤ u / ((K : ℝ) + 1) ^ 2 :=
        div_le_div_of_nonneg_right huquarter (sq_nonneg _)
      _ ≤ θ := hgapθ
  obtain ⟨hkres, hlres⟩ := localDeviation_midpoint_residuals hm hδ.le hs hsr.le hrδ
    (by linarith) hdD hk hl
  have hμ : integerMean (unaryTiltLaw ν h0 c θ) = -δ + u := htarget
  have hknear : |(k : ℝ) - (m : ℝ) * integerMean (unaryTiltLaw ν h0 c θ)| ≤ R := by
    rw [hμ]
    exact hkres
  have hlnear : |(l : ℝ) - ((m - 1 : ℕ) : ℝ) * integerMean (unaryTiltLaw ν h0 c θ)| ≤ R := by
    rw [hμ]
    exact hlres
  obtain ⟨hminus, hzero⟩ := hatoms c hc θ hθ.1 hθ.2
  have hratio := hnear (unaryTiltLaw ν h0 c θ)
    (integrable_unaryTiltLaw ν h0 c θ _) hminus hzero
    (unaryTiltLaw_second_moment_lt ν h0 c θ) (unaryTiltLaw_third_moment_lt ν h0 c θ)
    k l hknear hlnear
  change 0 < integerSumMass (unaryTiltLaw ν h0 c θ) (m - 1) l ∧
    integerSumMass (unaryTiltLaw ν h0 c θ) m k /
      integerSumMass (unaryTiltLaw ν h0 c θ) (m - 1) l ≤ 1 + η at hratio
  obtain ⟨hden, heq⟩ := unaryTiltLaw_change_ratio ν h0 c θ m hm k l hratio.1
  let M : ℝ := finiteExpPartition (unaryWeights ν c)
    (fun i => (((i.val : ℤ) - 1 : ℤ) : ℝ)) θ / ∑ j, (unaryWeights ν c j : ℝ)
  let T : ℝ := integerSumMass (unaryTiltLaw ν h0 c θ) m k /
    integerSumMass (unaryTiltLaw ν h0 c θ) (m - 1) l
  have hM : M ≤ 1 := unaryTilt_normalizer_le_one ν h0 c θ hθ.1 (by rw [htarget]; linarith)
  have hT : 0 ≤ T := div_nonneg (integerSumMass_nonneg _ _ _) (integerSumMass_nonneg _ _ _)
  have hTle : T ≤ 1 + η := hratio.2
  have heq' : integerSumMass (unaryPerturbationLaw ν h0 c) m k /
      integerSumMass (unaryPerturbationLaw ν h0 c) (m - 1) l = M * Real.exp (-θ * d) * T := by
    simpa only [hgap] using heq
  have hexp : Real.exp (-θ * d) ≤ Real.exp (-a * d) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hθa hd0]
  refine ⟨hden, ?_⟩
  calc
    _ = M * Real.exp (-θ * d) * T := heq'
    _ ≤ 1 * Real.exp (-θ * d) * (1 + η) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hM (Real.exp_pos _).le) hTle hT (by positivity)
    _ ≤ (1 + η) * Real.exp (-a * d) := by
      rw [one_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left hexp (by linarith)
    _ ≤ (Real.exp (-a / 4)) ^ d := small_gap_exponential_absorption ha hd1 hηexp

end CriticalTrees.Optimality
