module

public import CriticalTrees.Cauchy.Quantile
public import CriticalTrees.Probability.CharacteristicSmall
public import CriticalTrees.StableTrees.Scalar.Lattice
public import Mathlib.Analysis.Real.Pi.Bounds
public import CriticalTrees.Probability.SlowVariationPotter
public import CriticalTrees.Probability.IntegerFourier
public import CriticalTrees.StableTrees.Scalar.CFBounds
public import CriticalTrees.Cauchy.Centering
import Mathlib.Tactic

/-! # Lattice concentration for Cauchy walks

Blueprint Lemma 3, with the one-ordering symmetrization constant
`c = μ(0) * (1 - cos 1) / 8`. Half-open windows make subtraction of non-strict
tails exact even at integer thresholds. Potter gives an integrable square-root
exponential envelope after rescaling. The proof retains the Potter constant
instead of fixing it to two, and uses the sufficient coarse bound `a m ≤ 2*m`
to absorb the geometric Fourier tail. No stable-domain assumption is used.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace CriticalTrees.Cauchy

/-- The mass between `x` and `2*x`, with the upper endpoint excluded, has
asymptotic `L x / (2*x)`. -/
theorem offspringTail_window_tendsto (μ : PMF ℕ) (L : ℝ → ℝ)
    (hmeas : Measurable L) (hpos : ∀ᶠ x : ℝ in atTop, 0 < L x)
    (hL : StableTrees.SlowlyVarying L)
    (hmass : ∀ k : ℕ, 1 ≤ k → (μ k).toReal = L k / (k : ℝ) ^ 2) :
    Tendsto (fun x : ℝ => x * (offspringTail μ x - offspringTail μ (2 * x)) / L x)
      atTop (𝓝 (1 / 2)) := by
  have hb := offspringTail_mul_div_tendsto_one μ L hmeas hpos hL hmass
  have hr := offspringTail_ratio_tendsto μ L hmeas hpos hL hmass (by norm_num : (0:ℝ) < 2)
  have h := hb.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hr)
  norm_num only [invOf_eq_inv, one_div, inv_one, inv_inv] at h
  have hnz := hb.eventually_ne (by norm_num : (1 : ℝ) ≠ 0)
  apply (show Tendsto _ atTop (𝓝 (1 / 2 : ℝ)) from by convert h using 1).congr'
  filter_upwards [hnz] with x hx
  have ht : offspringTail μ x ≠ 0 := by
    intro ht
    simp [ht] at hx
  field_simp [ht]

/-- An eventual quantitative window estimate, with every real threshold
allowed (including thresholds on the lattice). -/
theorem offspringTail_window_lower (μ : PMF ℕ) (L : ℝ → ℝ)
    (hmeas : Measurable L) (hpos : ∀ᶠ x : ℝ in atTop, 0 < L x)
    (hL : StableTrees.SlowlyVarying L)
    (hmass : ∀ k : ℕ, 1 ≤ k → (μ k).toReal = L k / (k : ℝ) ^ 2) :
    ∀ᶠ x : ℝ in atTop,
      L x / (4 * x) ≤ offspringTail μ x - offspringTail μ (2 * x) := by
  have he := (offspringTail_window_tendsto μ L hmeas hpos hL hmass).eventually
    (lt_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2))
  filter_upwards [he, hpos, eventually_gt_atTop (0 : ℝ)] with x hx hLx hxx
  have hh := (lt_div_iff₀ hLx).mp hx
  apply (div_le_iff₀ (by positivity : 0 < 4 * x)).mpr
  nlinarith

/-- Exact subtraction of the two non-strict tails. -/
theorem offspring_window_mass (μ : PMF ℕ) {x : ℝ} (_hx : 0 ≤ x) :
    (μ.toMeasure {k : ℕ | x ≤ (k : ℝ) ∧ (k : ℝ) < 2 * x}).toReal =
      offspringTail μ x - offspringTail μ (2 * x) := by
  have hsub : {k : ℕ | 2 * x ≤ (k : ℝ)} ⊆ {k : ℕ | x ≤ (k : ℝ)} := by
    intro k hk
    dsimp at hk ⊢
    linarith
  have heq : {k : ℕ | x ≤ (k : ℝ) ∧ (k : ℝ) < 2 * x} =
      {k : ℕ | x ≤ (k : ℝ)} \ {k : ℕ | 2 * x ≤ (k : ℝ)} := by
    ext k
    simp
  rw [heq, measure_sdiff hsub (Set.to_countable _).measurableSet.nullMeasurableSet
    (measure_ne_top _ _), ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top _ _)]
  rfl

/-- One ordering of the independent pair suffices for the Fourier gap. -/
theorem norm_stepCF_sq_gap_ge_window (μ : PMF ℕ) {t : ℝ} (ht : 0 < |t|) :
    (μ 0).toReal * (1 - Real.cos 1) *
        (μ.toMeasure {k : ℕ | 1 / |t| ≤ (k : ℝ) ∧ (k : ℝ) < 2 * (1 / |t|)}).toReal ≤
      1 - ‖StableTrees.Scalar.stepCF μ t‖ ^ 2 := by
  let f : ℕ → ℂ := fun k => Complex.exp (((t * ((k : ℝ) - 1) : ℝ) : ℂ) * Complex.I)
  have hf : ∀ k, ‖f k‖ = 1 := by intro k; simp [f, Complex.norm_exp]
  have hcf : StableTrees.Scalar.stepCF μ t = ∫ k, f k ∂μ.toMeasure := by
    rw [StableTrees.Scalar.stepCF_eq_integral]
    congr 1
    funext k
    dsimp [f]
    congr 1
    push_cast
    ring
  rw [hcf]
  apply Probability.norm_integral_sq_gap_ge_atom μ f hf 0 _ (Set.to_countable _).measurableSet
  intro k hk
  have hprod : f k * (starRingEnd ℂ) (f 0) =
      Complex.exp (((t * (k : ℝ) : ℝ) : ℂ) * Complex.I) := by
    dsimp [f]
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  rw [hprod]
  have hkre : (Complex.exp (((t * (k : ℝ) : ℝ) : ℂ) * Complex.I)).re =
      Real.cos (|t| * (k : ℝ)) := by
    simp only [Complex.exp_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    simp only [mul_zero, sub_self, Real.exp_zero, mul_one, add_zero, one_mul]
    simpa only [abs_mul, abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))]
      using (Real.cos_abs (t * (k : ℝ))).symm
  rw [hkre]
  have hlo : 1 ≤ |t| * (k : ℝ) := by
    have := (div_le_iff₀ ht).mp hk.1
    linarith
  have hhi : |t| * (k : ℝ) ≤ Real.pi := by
    have := (lt_div_iff₀ ht).mp (show (k : ℝ) < 2 / |t| by
      simpa [div_eq_mul_inv, mul_assoc] using hk.2)
    nlinarith [Real.pi_gt_three]
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num : (0 : ℝ) ≤ 1) hhi hlo
  linarith

/-- Small-frequency decay for the characteristic function of the actual
increment law. The constant uses only one ordering in symmetrization. -/
theorem norm_stepCF_le_exp_small (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    (L : ℝ → ℝ) (hmeas : Measurable L)
    (hpos : ∀ᶠ x : ℝ in atTop, 0 < L x) (hL : StableTrees.SlowlyVarying L)
    (hmass : ∀ k : ℕ, 1 ≤ k → (μ k).toReal = L k / (k : ℝ) ^ 2) :
    ∃ c t₀ : ℝ, 0 < c ∧ 0 < t₀ ∧ ∀ t : ℝ, 0 < |t| → |t| ≤ t₀ →
      ‖StableTrees.Scalar.stepCF μ t‖ ≤ Real.exp (-(c * |t| * L (1 / |t|))) := by
  have hp : 0 < (μ 0).toReal := ENNReal.toReal_pos
    (Law.zero_atom_ne_zero_of_critical hμ.1 hμ.nonunary) (μ.apply_ne_top 0)
  have hc0 : 0 < 1 - Real.cos 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num : (0 : ℝ) ≤ 0)
      (by linarith [Real.pi_gt_three] : (1 : ℝ) ≤ Real.pi) (by norm_num : (0 : ℝ) < 1)
    simpa using sub_pos.mpr this
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((offspringTail_window_lower μ L hmeas hpos hL hmass).and hpos)
  let B : ℝ := max 1 N
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let c : ℝ := (μ 0).toReal * (1 - Real.cos 1) / 8
  refine ⟨c, 1 / B, by dsimp [c]; positivity, by positivity, ?_⟩
  intro t ht htB
  have hBx : B ≤ 1 / |t| := by
    have hmul : |t| * B ≤ 1 := (le_div_iff₀ hB).mp htB
    exact (le_div_iff₀ ht).mpr (by nlinarith)
  have hxN : N ≤ 1 / |t| := (le_max_right 1 N).trans hBx
  obtain ⟨hwindow, hLx⟩ := hN _ hxN
  have hgap := norm_stepCF_sq_gap_ge_window μ ht
  rw [offspring_window_mass μ (by positivity)] at hgap
  have hmul := mul_le_mul_of_nonneg_left hwindow (mul_nonneg hp.le hc0.le)
  have hgap' : 2 * (c * |t| * L (1 / |t|)) ≤
      1 - ‖StableTrees.Scalar.stepCF μ t‖ ^ 2 := by
    have heq : (μ 0).toReal * (1 - Real.cos 1) * (L (1 / |t|) / (4 * (1 / |t|))) =
        2 * (c * |t| * L (1 / |t|)) := by
      dsimp [c]
      field_simp
      ring
    rw [heq] at hmul
    exact hmul.trans hgap
  have he := Real.one_sub_le_exp_neg (2 * (c * |t| * L (1 / |t|)))
  have heq : Real.exp (-(2 * (c * |t| * L (1 / |t|)))) =
      Real.exp (-(c * |t| * L (1 / |t|))) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [heq] at he
  nlinarith [Real.exp_pos (-(c * |t| * L (1 / |t|))),
    norm_nonneg (StableTrees.Scalar.stepCF μ t)]

/-- Eventual full support makes the maximal lattice span one. -/
theorem IsLocalCauchy.latticeSpan_eq_one {μ : PMF ℕ} (hμ : IsLocalCauchy μ) :
    StableTrees.Scalar.latticeSpan μ = 1 := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hμ.eventually_support
  have hd := StableTrees.Scalar.latticeSpan_dvd μ (hN (N + 1) (by omega)) (hN N le_rfl)
  have hd1 : (StableTrees.Scalar.latticeSpan μ : ℤ) ∣ 1 := by simpa using hd
  exact Nat.dvd_one.mp (by exact_mod_cast hd1)

/-- Uniform contraction on the part of the Fourier interval separated from zero. -/
theorem norm_stepCF_le_away (μ : PMF ℕ) (hμ : IsLocalCauchy μ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ t : ℝ, δ ≤ |t| → |t| ≤ Real.pi →
      ‖StableTrees.Scalar.stepCF μ t‖ ≤ ρ := by
  simpa [hμ.latticeSpan_eq_one] using
    (StableTrees.Scalar.exists_norm_stepCF_le_of_le_abs hμ.1 hμ.nonunary hδ)

/-- The elementary inequality used to combine Potter and the quantile relation. -/
theorem frequency_lower_of_potter {M A s La Lx C : ℝ}
    (hM : 0 ≤ M) (hA : 0 < A) (hs : 0 < s) (_hLa : 0 < La) (hLx : 0 < Lx)
    (hC : 0 < C) (hq : 1 / 2 ≤ M * La / A)
    (hp : La / Lx ≤ C * Real.sqrt (A * s)) :
    Real.sqrt (A * s) / (2 * C) ≤ M * s * Lx := by
  have hquant : A / 2 ≤ M * La := by
    have := (le_div_iff₀ hA).mp hq
    linarith
  have hpot : La ≤ C * Real.sqrt (A * s) * Lx := (div_le_iff₀ hLx).mp hp
  have hsq : Real.sqrt (A * s) ^ 2 = A * s := Real.sq_sqrt (by positivity)
  have hsqrt : 0 < Real.sqrt (A * s) := Real.sqrt_pos.2 (by positivity)
  have hm := mul_le_mul_of_nonneg_left hpot (mul_nonneg hM hs.le)
  have hq' := mul_le_mul_of_nonneg_left hquant hs.le
  apply (div_le_iff₀ (by positivity : 0 < 2 * C)).mpr
  nlinarith

/-- A powered small-frequency envelope on the annulus starting at `1 / a m`.
The cutoff is explicitly reduced to the reciprocal Potter threshold. -/
theorem norm_stepCF_pow_le_exp_sqrt (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) :
    ∃ β δ : ℝ, 0 < β ∧ 0 < δ ∧ ∀ᶠ m : ℕ in atTop, ∀ t : ℝ,
      1 / a m ≤ |t| → |t| ≤ δ →
        ‖StableTrees.Scalar.stepCF μ t‖ ^ m ≤ Real.exp (-β * Real.sqrt (a m * |t|)) := by
  obtain ⟨L, hmeas, hpos, hL, hmass⟩ := hμ.2
  obtain ⟨c, δ₀, hc, hδ₀, hsmall⟩ := norm_stepCF_le_exp_small μ hμ L hmeas hpos hL hmass
  obtain ⟨C, B, hC, hB, hpotter⟩ := Probability.exists_slowlyVarying_potter_upper
    hmeas hpos hL (ε := (1 / 2 : ℝ)) (by norm_num)
  obtain ⟨D, hD⟩ := eventually_atTop.mp hpos
  let E : ℝ := max B (max 1 D)
  have hE : 0 < E := hB.trans_le (le_max_left _ _)
  let δ : ℝ := min δ₀ (1 / E)
  have hδ : 0 < δ := lt_min hδ₀ (by positivity)
  refine ⟨c / (2 * C), δ, by positivity, hδ, ?_⟩
  have hquant := (ha.mul_witness_div_tendsto_one hμ L hmeas hpos hL hmass).eventually
    (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  filter_upwards [hquant, (ha.tendsto_atTop hμ).eventually_gt_atTop 0,
    (ha.tendsto_atTop hμ).eventually hpos] with m hm ham hLam
  intro t hlo hhi
  have ht : 0 < |t| := (one_div_pos.mpr ham).trans_le hlo
  have hxA : 1 / |t| ≤ a m := (div_le_iff₀ ht).mpr (by
    have := (div_le_iff₀ ham).mp hlo
    nlinarith)
  have hEx : E ≤ 1 / |t| := (le_div_iff₀ ht).mpr (by
    have := (le_div_iff₀ hE).mp (hhi.trans (min_le_right _ _))
    nlinarith)
  have hLx : 0 < L (1 / |t|) := hD _ ((le_max_right 1 D).trans
    ((le_max_right B (max 1 D)).trans hEx))
  have hp := hpotter (1 / |t|) (a m) ((le_max_left _ _).trans hEx) hxA
  rw [show a m / (1 / |t|) = a m * |t| by field_simp, ← Real.sqrt_eq_rpow] at hp
  have hfreq := frequency_lower_of_potter (Nat.cast_nonneg m) ham ht hLam hLx hC hm.le hp
  have hb := pow_le_pow_left₀ (norm_nonneg _) (hsmall t ht (hhi.trans (min_le_left _ _))) m
  rw [← Real.exp_nat_mul] at hb
  apply hb.trans
  apply Real.exp_le_exp.mpr
  have hmul := mul_le_mul_of_nonneg_left hfreq hc.le
  convert neg_le_neg hmul using 1 <;> ring

/-- Fourier upper bound for the exact finite-product event in lattice concentration. -/
theorem walk_mass_le_integral (μ : PMF ℕ) (m : ℕ) (k : ℤ) :
    ((Measure.pi fun _ : Fin m => μ.toMeasure)
      {ω | (∑ i, ((ω i : ℤ) - 1)) = k}).toReal ≤
        (1 / (2 * Real.pi)) * ∫ t in (-Real.pi)..Real.pi,
          ‖StableTrees.Scalar.stepCF μ t‖ ^ m := by
  let ν : Measure ℤ := (Measure.pi fun _ : Fin m => μ.toMeasure).map
    (fun ω => ∑ i, ((ω i : ℤ) - 1))
  have hsingle : ν {k} = ((Measure.pi fun _ : Fin m => μ.toMeasure)
      {ω | (∑ i, ((ω i : ℤ) - 1)) = k}) := by
    dsimp only [ν]
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    rfl
  have hcf : ∀ t : ℝ, (∫ z : ℤ, Complex.exp ((t : ℂ) * z * Complex.I) ∂ν) =
      StableTrees.Scalar.stepCF μ t ^ m := by
    intro t
    dsimp only [ν]
    rw [integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
    have heq : (fun ω : Fin m → ℕ => Complex.exp
        ((t : ℂ) * (∑ i, ((ω i : ℤ) - 1)) * Complex.I)) =
        fun ω => ∏ i, Complex.exp ((t : ℂ) * (((ω i : ℤ) - 1) : ℂ) * Complex.I) := by
      funext ω
      rw [← Complex.exp_sum]
      congr 1
      push_cast
      simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      ring
    rw [heq]
    simpa [StableTrees.Scalar.stepCF_eq_integral] using
      (integral_fintype_prod_eq_pow (ι := Fin m) (μ := μ.toMeasure)
        (fun j : ℕ => Complex.exp ((t : ℂ) * (((j : ℤ) - 1) : ℂ) * Complex.I)))
  have hfourier := Probability.integer_measure_fourier ν k
  simp_rw [hcf] at hfourier
  rw [← hsingle]
  have hnorm := congrArg norm hfourier
  have hcoef : ‖(1 / (2 * (Real.pi : ℂ)))‖ = 1 / (2 * Real.pi) := by
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
    norm_mul, hcoef] at hnorm
  rw [hnorm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (intervalIntegral.norm_integral_le_integral_norm (by linarith [Real.pi_pos])).trans_eq ?_
  congr 1
  funext t
  simp [norm_pow, Complex.norm_exp]

/-- A coarse linear bound suffices to absorb geometric Fourier tails. -/
theorem IsStepQuantile.eventually_le_two_mul (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) :
    ∀ᶠ m : ℕ in atTop, a m ≤ 2 * (m : ℝ) := by
  have hquant := ha.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  filter_upwards [hquant, (ha.tendsto_atTop hμ).eventually_gt_atTop 0] with m hm ham
  have htail : tailFirstMoment μ (a m) ≤ 1 := by
    rw [← Law.integral_natCast_eq_one_of_critical μ hμ.1, tailFirstMoment]
    apply integral_mono (Law.integrable_threshold_natCast_of_critical μ hμ.1 _)
      (Law.integrable_natCast_of_critical μ hμ.1)
    intro k
    dsimp only
    split_ifs <;> simp [Nat.cast_nonneg]
  have hstep : stepTail μ (a m) ≤ offspringTail μ (a m) := by
    rw [stepTail_eq_offspringTail]
    exact antitone_offspringTail μ (by linarith)
  have hmarkov : a m * stepTail μ (a m) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hstep ham.le).trans
      ((tailFirstMoment_ge_mul_offspringTail μ hμ.1 _).trans htail)
  have hh := mul_le_mul_of_nonneg_left hmarkov (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  have hq := mul_le_mul_of_nonneg_left hm.le ham.le
  nlinarith

/-- A single integrable envelope handles both the central interval and the
small-frequency annulus. Its integral is independent of the walk time. -/
theorem exists_fourier_envelope (β : ℝ) (hβ : 0 < β) :
    ∃ H : ℝ → ℝ, Integrable H ∧ (∀ u, 0 ≤ H u) ∧
      (∀ u, |u| ≤ 1 → 1 ≤ H u) ∧
      (∀ u, Real.exp (-β * Real.sqrt |u|) ≤ H u) := by
  let H : ℝ → ℝ := fun u => (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) u +
    Real.exp (-β * Real.sqrt |u|)
  have hexp : Integrable (fun u : ℝ => Real.exp (-β * Real.sqrt |u|)) := by
    simpa only [Real.rpow_zero, one_mul, Real.sqrt_eq_rpow] using
      (StableTrees.Scalar.integrable_rpow_abs_mul_exp_neg (s := 0) (p := 1 / 2)
        (c := β) (by norm_num) (by norm_num) hβ)
  have hind : Integrable ((Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ))) := by
    apply (integrable_indicator_iff measurableSet_Icc).mpr
    exact integrableOn_const (by simp) (by simp)
  refine ⟨H, hind.add hexp, ?_, ?_, ?_⟩
  · intro u
    exact add_nonneg (indicator_nonneg (fun _ _ => zero_le_one) u) (Real.exp_pos _).le
  · intro u hu
    dsimp [H]
    rw [indicator_of_mem (show u ∈ Icc (-1 : ℝ) 1 from abs_le.mp hu)]
    linarith [Real.exp_pos (-β * Real.sqrt |u|)]
  · intro u
    exact le_add_of_nonneg_left (indicator_nonneg (fun _ _ => zero_le_one) u)

/-- Integration of the rescaled envelope; no limit theorem is used. -/
theorem integral_stepCF_pow_le_envelope (μ : PMF ℕ) (m : ℕ)
    {A β δ ρ : ℝ} (hA : 0 < A) (hρ : 0 ≤ ρ)
    (H : ℝ → ℝ) (hH : Integrable H) (hH0 : ∀ u, 0 ≤ H u)
    (hH1 : ∀ u, |u| ≤ 1 → 1 ≤ H u)
    (hHexp : ∀ u, Real.exp (-β * Real.sqrt |u|) ≤ H u)
    (hsmall : ∀ t : ℝ, 1 / A ≤ |t| → |t| ≤ δ →
      ‖StableTrees.Scalar.stepCF μ t‖ ^ m ≤ Real.exp (-β * Real.sqrt (A * |t|)))
    (haway : ∀ t : ℝ, δ ≤ |t| → |t| ≤ Real.pi → ‖StableTrees.Scalar.stepCF μ t‖ ≤ ρ) :
    (∫ t in (-Real.pi)..Real.pi, ‖StableTrees.Scalar.stepCF μ t‖ ^ m) ≤
      (∫ u, H u) / A + 2 * Real.pi * ρ ^ m := by
  have hπ : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hcomp : Integrable (fun t : ℝ => H (A * t)) := hH.comp_mul_left' hA.ne'
  have hfint : IntervalIntegrable (fun t : ℝ => ‖StableTrees.Scalar.stepCF μ t‖ ^ m)
      volume (-Real.pi) Real.pi :=
    ((StableTrees.Scalar.continuous_stepCF μ).norm.pow m).intervalIntegrable _ _
  have hb : ∀ t ∈ Icc (-Real.pi) Real.pi,
      ‖StableTrees.Scalar.stepCF μ t‖ ^ m ≤ H (A * t) + ρ ^ m := by
    intro t ht
    have habs : |A * t| = A * |t| := by rw [abs_mul, abs_of_pos hA]
    by_cases hu : |A * t| ≤ 1
    · exact (pow_le_one₀ (norm_nonneg _) (StableTrees.Scalar.norm_stepCF_le μ t)).trans
        ((hH1 _ hu).trans (le_add_of_nonneg_right (pow_nonneg hρ _)))
    · have hlo : 1 / A ≤ |t| := (div_le_iff₀ hA).mpr (by
        rw [habs] at hu
        linarith)
      by_cases hδ : |t| ≤ δ
      · have hh := hsmall t hlo hδ
        rw [← habs] at hh
        exact (hh.trans (hHexp _)).trans (le_add_of_nonneg_right (pow_nonneg hρ _))
      · have hh := pow_le_pow_left₀ (norm_nonneg _)
          (haway t (le_of_lt (lt_of_not_ge hδ)) (abs_le.mpr ht)) m
        exact hh.trans (le_add_of_nonneg_left (hH0 _))
  have hi := intervalIntegral.integral_mono_on hπ hfint
    (hcomp.intervalIntegrable.add intervalIntegrable_const) hb
  rw [intervalIntegral.integral_add hcomp.intervalIntegrable intervalIntegrable_const,
    intervalIntegral.integral_const] at hi
  have hsub : (∫ t in (-Real.pi)..Real.pi, H (A * t)) ≤ (∫ u, H u) / A := by
    rw [intervalIntegral.integral_of_le hπ]
    calc
      _ ≤ ∫ t : ℝ, H (A * t) := setIntegral_le_integral hcomp
        (Eventually.of_forall (fun t => hH0 (A * t)))
      _ = _ := by
        rw [Measure.integral_comp_mul_left]
        simp [abs_of_pos (inv_pos.mpr hA), div_eq_mul_inv, mul_comm]
  have hh := add_le_add hsub (le_refl (2 * Real.pi * ρ ^ m))
  have hi' : (∫ t in (-Real.pi)..Real.pi, ‖StableTrees.Scalar.stepCF μ t‖ ^ m) ≤
      (∫ t in (-Real.pi)..Real.pi, H (A * t)) + 2 * Real.pi * ρ ^ m := by
    simpa only [sub_neg_eq_add, smul_eq_mul, ← two_mul] using hi
  exact hi'.trans hh

/-- The lower edge of the frequency annulus eventually lies below every
fixed positive cutoff. -/
theorem IsStepQuantile.eventually_reciprocal_le {μ : PMF ℕ} (hμ : IsLocalCauchy μ)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, 0 < a m ∧ 1 / a m ≤ δ := by
  filter_upwards [(ha.tendsto_atTop hμ).eventually_ge_atTop (1 / δ)] with m hm
  have ham : 0 < a m := (one_div_pos.mpr hδ).trans_le hm
  refine ⟨ham, (div_le_iff₀ ham).mpr ?_⟩
  have := (div_le_iff₀ hδ).mp hm
  nlinarith

/-- Uniform lattice concentration for any increment quantile of a local
Cauchy offspring law, on the actual finite product probability space. -/
theorem walk_concentration (μ : PMF ℕ) (hμ : IsLocalCauchy μ) {a : ℕ → ℝ}
    (ha : IsStepQuantile μ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ k : ℤ,
      ((Measure.pi fun _ : Fin m => μ.toMeasure)
        {ω | (∑ i, ((ω i : ℤ) - 1)) = k}).toReal ≤ C / a m := by
  obtain ⟨β, δ, hβ, hδ, hsmall⟩ := norm_stepCF_pow_le_exp_sqrt μ hμ ha
  obtain ⟨ρ, hρ, hρ1, haway⟩ := norm_stepCF_le_away μ hμ hδ
  obtain ⟨H, hH, hH0, hH1, hHexp⟩ := exists_fourier_envelope β hβ
  let D : ℝ := ∫ u, H u
  have hD : 0 ≤ D := integral_nonneg hH0
  let C : ℝ := D / (2 * Real.pi) + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  have hgeom := (tendsto_self_mul_const_pow_of_lt_one hρ hρ1).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hsmall, ha.eventually_le_two_mul μ hμ,
    (IsStepQuantile.eventually_reciprocal_le hμ ha hδ), hgeom] with m hm ham hcutoff hgm
  obtain ⟨ham0, _hcutoff⟩ := hcutoff
  intro k
  have htail : ρ ^ m ≤ 1 / a m := by
    apply (le_div_iff₀ ham0).mpr
    have hmul := mul_le_mul_of_nonneg_right ham (pow_nonneg hρ m)
    nlinarith
  have hint := integral_stepCF_pow_le_envelope μ m ham0 hρ H hH hH0 hH1 hHexp hm haway
  calc
    _ ≤ (1 / (2 * Real.pi)) * ∫ t in (-Real.pi)..Real.pi,
        ‖StableTrees.Scalar.stepCF μ t‖ ^ m := walk_mass_le_integral μ m k
    _ ≤ (1 / (2 * Real.pi)) * (D / a m + 2 * Real.pi * ρ ^ m) :=
      mul_le_mul_of_nonneg_left hint (by positivity)
    _ = D / (2 * Real.pi) / a m + ρ ^ m := by
      field_simp
    _ ≤ D / (2 * Real.pi) / a m + 1 / a m := add_le_add le_rfl htail
    _ = C / a m := by dsimp [C]; ring

end CriticalTrees.Cauchy
