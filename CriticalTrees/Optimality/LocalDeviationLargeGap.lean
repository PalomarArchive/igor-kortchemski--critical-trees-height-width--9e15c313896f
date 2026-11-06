module

public import CriticalTrees.Optimality.UnaryTiltUniform
public import CriticalTrees.Optimality.UnaryTiltTwoRatios
public import CriticalTrees.Optimality.UnaryTiltRateEstimates
public import CriticalTrees.Optimality.UniformNearMeanTwoLaws
public import CriticalTrees.Probability.ExponentialGapAbsorption

/-! # The large-gap regime of the local-deviation estimate -/

@[expose] public section

open MeasureTheory Filter CriticalTrees.Probability
open scoped BigOperators NNReal Topology

namespace CriticalTrees.Optimality

theorem eventually_local_deviation_large_gap {K : ℕ}
    (ν : Fin (K + 1) → ℝ≥0) (h0 : 0 < ν 0)
    (h1 : ∃ j, j.val = 1 ∧ 0 < ν j) (hhigher : ∃ j, 2 ≤ j.val ∧ 0 < ν j)
    (ε δ : ℝ) (_hε : 0 < ε) (hδ : 0 < δ)
    (hmass : ∑ i, (ν i : ℝ) = 1 - ε)
    (hmean : (∑ i, (i.val : ℝ) * (ν i : ℝ)) + ε = 1 - δ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ m : ℕ in atTop,
      ∀ c : ℝ≥0, (c : ℝ) ≤ ε → ∀ s r : ℝ, 0 ≤ s → s < δ →
      max s (δ / 2) < r → r ≤ δ → ∀ k l : ℤ,
      (k : ℝ) = -(δ - r) * m → (l : ℝ) = -(δ - s) * m →
      D ≤ (r - s) * m →
      0 < integerSumMass (unaryPerturbationLaw ν h0 c) (m - 1) l ∧
      integerSumMass (unaryPerturbationLaw ν h0 c) m k /
        integerSumMass (unaryPerturbationLaw ν h0 c) (m - 1) l ≤
          (Real.exp (-(δ / (4 * ((K : ℝ) + 1) ^ 2)) / 4)) ^ ((r - s) * m) := by
  let H : ℝ := (K : ℝ) + 1
  let a : ℝ := δ / (4 * H ^ 2)
  have hH : 0 < H := by dsimp [H]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hK : 1 ≤ K := by obtain ⟨j, hj, _⟩ := h1; have := j.isLt; omega
  obtain ⟨L, hL, htilt⟩ := exists_unaryTilt_prescribed_mean ν h0 hhigher ε δ hδ.le hmass hmean
  obtain ⟨γ, hγ, hγhalf, hatoms⟩ := exists_unaryTilt_uniform_adjacent_atoms ν h0 h1 ε L hmass
  obtain ⟨C, hC, hcoarse⟩ := exists_eventually_uniform_two_law_near_mean_mass_ratio
    (H ^ 2 + 1) (H ^ 3 + 1) γ (by positivity) (by positivity) hγ hγhalf δ hδ.le
  obtain ⟨D, hD, habsorb⟩ := exists_large_gap_exponential_absorption ha C hC.le
  refine ⟨D, hD, ?_⟩
  filter_upwards [hcoarse, eventually_ge_atTop 2] with m hmcoarse hm
  intro c hc s r hs hsδ hr hrδ k l hk hl hd
  have hsr : s < r := lt_of_le_of_lt (le_max_left _ _) hr
  have hδr : δ / 2 < r := lt_of_le_of_lt (le_max_right _ _) hr
  let u : ℝ := (r + s) / 2
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have huδ : u ≤ δ := by dsimp [u]; linarith
  obtain ⟨θs, hθs, hμs⟩ := htilt c hc s hs hsδ.le
  obtain ⟨θr, hθr, hμr⟩ := htilt c hc r (by linarith) hrδ
  obtain ⟨θu, hθu, hμu⟩ := htilt c hc u hu0 huδ
  have hamin : a ≤ θu := by
    have hgap := unaryTilt_ge_target_gap hK ν h0 c ε δ u θu hδ.le hc hθu.1 hmass hmean hμu
    change u / H ^ 2 ≤ θu at hgap
    apply le_trans ?_ hgap
    calc
      a = (δ / 4) / H ^ 2 := by dsimp [a]; rw [div_div]
      _ ≤ u / H ^ 2 := div_le_div_of_nonneg_right (by dsimp [u]; linarith) (sq_nonneg H)
  have hpr : integerMean (unaryTiltLaw ν h0 c θr) = -δ + r := hμr
  have hqs : integerMean (unaryTiltLaw ν h0 c θs) = -δ + s := hμs
  have hkr : |(k : ℝ) - (m : ℝ) * integerMean (unaryTiltLaw ν h0 c θr)| ≤ δ := by
    rw [hpr, hk]
    have hz : -(δ - r) * (m : ℝ) - (m : ℝ) * (-δ + r) = 0 := by ring
    rw [hz, abs_zero]
    exact hδ.le
  have hls : |(l : ℝ) - ((m - 1 : ℕ) : ℝ) * integerMean (unaryTiltLaw ν h0 c θs)| ≤ δ := by
    rw [hqs, hl, Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
    have he : -(δ - s) * (m : ℝ) - ((m : ℝ) - 1) * (-δ + s) = -δ + s := by ring
    rw [he, abs_le]
    constructor <;> linarith
  have har := hatoms c hc θr hθr.1 hθr.2
  have has_ := hatoms c hc θs hθs.1 hθs.2
  have hratio := hmcoarse (unaryTiltLaw ν h0 c θr) (unaryTiltLaw ν h0 c θs)
    (integrable_unaryTiltLaw ν h0 c θr _) har.1 har.2
    (unaryTiltLaw_second_moment_lt ν h0 c θr) (unaryTiltLaw_third_moment_lt ν h0 c θr)
    (integrable_unaryTiltLaw ν h0 c θs _) has_.1 has_.2
    (unaryTiltLaw_second_moment_lt ν h0 c θs) (unaryTiltLaw_third_moment_lt ν h0 c θs)
    k l hkr hls
  change 0 < integerSumMass (unaryTiltLaw ν h0 c θs) (m - 1) l ∧
    integerSumMass (unaryTiltLaw ν h0 c θr) m k /
      integerSumMass (unaryTiltLaw ν h0 c θs) (m - 1) l ≤ C at hratio
  obtain ⟨hden, heq⟩ := unaryTiltLaw_change_two_ratio ν h0 c θr θs (-δ + r) (-δ + s)
    m (by omega) k l (by rw [hk]; ring) (by rw [hl]; ring) hratio.1
  refine ⟨hden, ?_⟩
  rw [heq]
  have hM := unaryTilt_normalizer_le_one ν h0 c θs hθs.1 (by rw [hμs]; linarith)
  let Rr := finiteExpRate (unaryWeights ν c) (fun i => (((i.val : ℤ) - 1 : ℤ) : ℝ)) θr (-δ + r)
  let Rs := finiteExpRate (unaryWeights ν c) (fun i => (((i.val : ℤ) - 1 : ℤ) : ℝ)) θs (-δ + s)
  have hRnonneg : 0 ≤ Rr / Rs := by
    have hZr := finiteExpPartition_pos (unaryWeights ν c) (unaryWeights_sum_ne_zero ν h0 c)
      (fun i => (((i.val : ℤ) - 1 : ℤ) : ℝ)) θr
    have hZs := finiteExpPartition_pos (unaryWeights ν c) (unaryWeights_sum_ne_zero ν h0 c)
      (fun i => (((i.val : ℤ) - 1 : ℤ) : ℝ)) θs
    dsimp [Rr, Rs, finiteExpRate]
    positivity
  have hR := unaryTilt_midpoint_rate_ratio_le ν h0 c θs θu θr δ s r a hθs.1 hamin hsr.le hμu hμr
  have hpow : (Rr / Rs) ^ m ≤ Real.exp (-a * ((r - s) * m) / 2) := by
    calc
      _ ≤ (Real.exp (-a * (r - s) / 2)) ^ m := pow_le_pow_left₀ hRnonneg hR m
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hQnonneg : 0 ≤ integerSumMass (unaryTiltLaw ν h0 c θr) m k /
      integerSumMass (unaryTiltLaw ν h0 c θs) (m - 1) l :=
    div_nonneg (integerSumMass_nonneg _ _ _) (integerSumMass_nonneg _ _ _)
  calc
    _ ≤ 1 * (Rr / Rs) ^ m *
        (integerSumMass (unaryTiltLaw ν h0 c θr) m k /
          integerSumMass (unaryTiltLaw ν h0 c θs) (m - 1) l) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM (pow_nonneg hRnonneg _)) hQnonneg
    _ ≤ Real.exp (-a * ((r - s) * m) / 2) * C := by
      rw [one_mul]
      exact mul_le_mul hpow hratio.2 hQnonneg (Real.exp_pos _).le
    _ = C * Real.exp (-a * ((r - s) * m) / 2) := mul_comm _ _
    _ ≤ _ := habsorb _ hd

end CriticalTrees.Optimality
