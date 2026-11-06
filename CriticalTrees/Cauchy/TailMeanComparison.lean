module

public import CriticalTrees.Cauchy.ScaleComparison
public import CriticalTrees.Cauchy.TailMeanRatio
public import CriticalTrees.Probability.SlowVariationMovingRatio
public import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Tactic

/-! # Tail-mean comparison and logarithmic scale bounds -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology BigOperators

namespace CriticalTrees.Cauchy

theorem tailFirstMoment_nat_ceil (μ : PMF ℕ) (hm : Law.IsCritical μ) (x : ℝ) :
    tailFirstMoment μ (Nat.ceil x : ℝ) = tailFirstMoment μ x := by
  rw [tailFirstMoment_eq_tsum μ hm, tailFirstMoment_eq_tsum μ hm]
  apply tsum_congr
  intro k
  have h : ((Nat.ceil x : ℝ) ≤ (k : ℝ)) ↔ x ≤ (k : ℝ) := by
    constructor
    · intro hk
      exact Nat.ceil_le.mp (by exact_mod_cast hk)
    · intro hk
      exact_mod_cast Nat.ceil_le.mpr hk
  simp only [h]

/-- The integer coefficient-to-tail-mean limit also holds at real cutoffs. -/
theorem witness_div_tailFirstMoment_tendsto_zero (μ : PMF ℕ) (hm : Law.IsCritical μ)
    (L : ℝ → ℝ) (hmeas : Measurable L) (hpos : ∀ᶠ x : ℝ in atTop, 0 < L x)
    (hL : StableTrees.SlowlyVarying L)
    (hmass : ∀ k : ℕ, 1 ≤ k → (μ k).toReal = L k / (k : ℝ) ^ 2) :
    Tendsto (fun x : ℝ => L x / tailFirstMoment μ x) atTop (𝓝 0) := by
  let hμ : IsLocalCauchy μ := ⟨hm, L, hmeas, hpos, hL, hmass⟩
  let N : ℝ → ℝ := fun x => (Nat.ceil x : ℝ)
  have hN : Tendsto N atTop atTop := by
    exact tendsto_natCast_atTop_atTop.comp tendsto_nat_ceil_atTop
  have hint : Tendsto (fun x : ℝ => L (N x) / tailFirstMoment μ (N x)) atTop (𝓝 0) := by
    exact (coefficient_div_tailFirstMoment_tendsto_zero μ hm L hmeas hpos hL hmass).comp
      tendsto_nat_ceil_atTop
  have hratio0 : Tendsto (fun x : ℝ => L ((N x / x) * x) / L x) atTop (𝓝 1) :=
    Probability.slowlyVarying_ratio_of_tendsto_factor hmeas hpos hL tendsto_id
      (by simpa only [N] using (tendsto_nat_ceil_div_atTop (R := ℝ))) zero_lt_one
  have hratio : Tendsto (fun x : ℝ => L (N x) / L x) atTop (𝓝 1) := by
    apply hratio0.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [div_mul_cancel₀ _ hx.ne']
  have hprod : Tendsto (fun x : ℝ =>
      (L (N x) / L x)⁻¹ * (L (N x) / tailFirstMoment μ (N x))) atTop (𝓝 0) := by
    simpa only [inv_one, one_mul] using (hratio.inv₀ one_ne_zero).mul hint
  have hupper : Tendsto (fun x : ℝ => L x / tailFirstMoment μ (N x)) atTop (𝓝 0) := by
    apply hprod.congr'
    filter_upwards [hN.eventually hpos] with x hx
    field_simp [hx.ne']
  apply squeeze_zero' _ _ hupper
  · filter_upwards [hpos] with x hx
    exact div_nonneg hx.le (tailFirstMoment_nonneg μ x)
  · filter_upwards [hpos] with x hx
    apply div_le_div_of_nonneg_left hx.le (hμ.tailFirstMoment_pos (N x))
    exact antitone_tailFirstMoment μ hm (Nat.le_ceil x)


theorem tailFirstMoment_nat_sub_eq_sum (μ : PMF ℕ) (hm : Law.IsCritical μ)
    {m n : ℕ} (hmn : m ≤ n) :
    tailFirstMoment μ m - tailFirstMoment μ n =
      ∑ k ∈ Finset.Ico m n, (k : ℝ) * (μ k).toReal := by
  classical
  rw [tailFirstMoment_eq_tsum μ hm, tailFirstMoment_eq_tsum μ hm,
    ← (summable_tailFirstMoment_series μ hm (m : ℝ)).tsum_sub
      (summable_tailFirstMoment_series μ hm (n : ℝ))]
  rw [tsum_eq_sum (s := Finset.Ico m n)]
  · apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_Ico] at hk
    have hmk : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    have hnk : ¬ (n : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (show ¬ n ≤ k by omega)
    simp [hmk, hnk]
  · intro k hk
    simp only [Finset.mem_Ico] at hk
    by_cases hmk : m ≤ k
    · have hnk : n ≤ k := by omega
      simp [show (m : ℝ) ≤ (k : ℝ) by exact_mod_cast hmk,
        show (n : ℝ) ≤ (k : ℝ) by exact_mod_cast hnk]
    · have hnk : ¬ (n : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (show ¬ n ≤ k by omega)
      simp [show ¬ (m : ℝ) ≤ (k : ℝ) by exact_mod_cast hmk, hnk]

/-- A finite sum/integral comparison for the Potter exponent one half. -/
theorem sum_Ico_neg_half_le (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    (∑ k ∈ Finset.Ico m n, (k : ℝ) ^ (-1 / 2 : ℝ)) ≤ 4 * (n : ℝ) ^ (1 / 2 : ℝ) := by
  classical
  by_cases hEq : m = n
  · subst n
    simp
    positivity
  have hlt : m < n := lt_of_le_of_ne hmn hEq
  obtain ⟨q, hq⟩ : ∃ q : ℕ, n - m = q + 1 := ⟨n - m - 1, by omega⟩
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hfirst : (m : ℝ) ^ (-1 / 2 : ℝ) ≤ 1 := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg hmpos.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by exact_mod_cast hm) (by norm_num))
  let f : ℝ → ℝ := fun x => x ^ (-1 / 2 : ℝ)
  have hanti : AntitoneOn f (Set.Icc (m : ℝ) ((m : ℝ) + (q : ℝ))) := by
    apply (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by norm_num : (-1 / 2 : ℝ) ≤ 0)).mono
    intro x hx
    exact hmpos.trans_le hx.1
  have htail := hanti.sum_le_integral
  have hmain : (m : ℝ) + (q : ℝ) ≤ (n : ℝ) := by
    have : m + q ≤ n := by omega
    exact_mod_cast this
  have hpow : 0 ≤ (m : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hmpos.le _
  have htail' : (∑ i ∈ Finset.range q, f ((m : ℝ) + (i + 1 : ℕ))) ≤
      2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
    calc
      _ ≤ ∫ x in (m : ℝ)..(m : ℝ) + (q : ℝ), x ^ (-1 / 2 : ℝ) := htail
      _ = (((m : ℝ) + (q : ℝ)) ^ (1 / 2 : ℝ) - (m : ℝ) ^ (1 / 2 : ℝ)) /
          (1 / 2 : ℝ) := by
            rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2))]
            norm_num
      _ ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
            have hsqrt := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (m : ℝ) + q)
              hmain (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ))
            norm_num [div_eq_mul_inv]
            linarith
  rw [Finset.sum_Ico_eq_sum_range]
  rw [hq, Finset.sum_range_succ']
  simp only [Nat.cast_add, Nat.cast_one, add_zero]
  have htail'' : (∑ i ∈ Finset.range q,
      ((m : ℝ) + ((i : ℝ) + 1)) ^ (-1 / 2 : ℝ)) ≤
      2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
    simpa only [f, Nat.cast_add, Nat.cast_one] using htail'
  calc
    _ ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) + 1 := add_le_add htail'' hfirst
    _ ≤ 4 * (n : ℝ) ^ (1 / 2 : ℝ) := by
      have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      have hnp : 0 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
      have hnroot : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
        nth_rw 1 [← Real.rpow_zero (n : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
      linarith


theorem tailFirstMoment_nat_sub_le_potter (μ : PMF ℕ) (hm : Law.IsCritical μ)
    (L : ℝ → ℝ) (hmass : ∀ k : ℕ, 1 ≤ k → (μ k).toReal = L k / (k : ℝ) ^ 2)
    {C B : ℝ} (hC : 0 < C)
    (hpotter : ∀ x y : ℝ, B ≤ x → x ≤ y →
      L y / L x ≤ C * (y / x) ^ (1 / 2 : ℝ))
    {m n : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) (hmB : B ≤ (m : ℝ))
    (hmL : 0 < L m) :
    tailFirstMoment μ m - tailFirstMoment μ n ≤
      4 * C * L m * ((n : ℝ) / (m : ℝ)) ^ (1 / 2 : ℝ) := by
  classical
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  rw [tailFirstMoment_nat_sub_eq_sum μ hm hmn]
  calc
    _ = ∑ k ∈ Finset.Ico m n, L k / (k : ℝ) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk1 : 1 ≤ k := hm1.trans (Finset.mem_Ico.mp hk).1
      have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      rw [hmass k hk1]
      field_simp
    _ ≤ ∑ k ∈ Finset.Ico m n,
        (C * L m * (m : ℝ) ^ (-1 / 2 : ℝ)) * (k : ℝ) ^ (-1 / 2 : ℝ) := by
      apply Finset.sum_le_sum
      intro k hk
      have hmk : m ≤ k := (Finset.mem_Ico.mp hk).1
      have hk1 : 1 ≤ k := hm1.trans hmk
      have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have hmkR : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmk
      have hp' := hpotter m k hmB hmkR
      have hLk : L k ≤ (C * (k / (m : ℝ)) ^ (1 / 2 : ℝ)) * L m :=
        (div_le_iff₀ hmL).mp hp'
      have hterm : L k / (k : ℝ) ≤
          ((C * (k / (m : ℝ)) ^ (1 / 2 : ℝ)) * L m) / (k : ℝ) :=
        div_le_div_of_nonneg_right hLk hkpos.le
      apply hterm.trans_eq
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
        Real.rpow_neg hmpos.le, Real.rpow_neg hkpos.le,
        Real.div_rpow hkpos.le hmpos.le]
      field_simp [Real.rpow_pos_of_pos hmpos (1 / 2 : ℝ),
        Real.rpow_pos_of_pos hkpos (1 / 2 : ℝ), hkpos.ne']
      rw [pow_two, ← Real.rpow_add hkpos]
      norm_num
    _ = (C * L m * (m : ℝ) ^ (-1 / 2 : ℝ)) *
        ∑ k ∈ Finset.Ico m n, (k : ℝ) ^ (-1 / 2 : ℝ) := by
      rw [Finset.mul_sum]
    _ ≤ (C * L m * (m : ℝ) ^ (-1 / 2 : ℝ)) * (4 * (n : ℝ) ^ (1 / 2 : ℝ)) := by
      apply mul_le_mul_of_nonneg_left (sum_Ico_neg_half_le m n hm1 hmn)
      exact mul_nonneg (mul_nonneg hC.le hmL.le) (Real.rpow_nonneg hmpos.le _)
    _ = 4 * C * L m * ((n : ℝ) / (m : ℝ)) ^ (1 / 2 : ℝ) := by
      rw [Real.div_rpow (Nat.cast_nonneg n) hmpos.le,
        show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hmpos.le]
      ring


theorem witness_nat_ceil_div_self_tendsto_one (L : ℝ → ℝ) (hmeas : Measurable L)
    (hpos : ∀ᶠ x : ℝ in atTop, 0 < L x) (hL : StableTrees.SlowlyVarying L)
    {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) :
    Tendsto (fun n : ℕ => L (Nat.ceil (a n) : ℝ) / L (a n)) atTop (𝓝 1) := by
  have hratio0 : Tendsto (fun n : ℕ =>
      L (((Nat.ceil (a n) : ℝ) / a n) * a n) / L (a n)) atTop (𝓝 1) :=
    Probability.slowlyVarying_ratio_of_tendsto_factor hmeas hpos hL ha
      (tendsto_nat_ceil_div_atTop.comp ha) zero_lt_one
  apply hratio0.congr'
  filter_upwards [ha.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
  rw [div_mul_cancel₀ _ hn.ne']

/-- The tail mean is unchanged far beyond the lower cutoff when the upper
cutoff is at most a fixed multiple of the tail-mean-to-coefficient ratio. -/
theorem tailFirstMoment_ratio_far (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    (L : ℝ → ℝ) (hmeas : Measurable L) (hpos : ∀ᶠ x : ℝ in atTop, 0 < L x)
    (hL : StableTrees.SlowlyVarying L)
    (hmass : ∀ k : ℕ, 1 ≤ k → (μ k).toReal = L k / (k : ℝ) ^ 2)
    {a c : ℕ → ℝ} {K : ℝ} (hat : Tendsto a atTop atTop) (hac : ∀ᶠ n in atTop, a n ≤ c n)
    (hcK : ∀ᶠ n in atTop, c n ≤ K * (a n * tailFirstMoment μ (a n) / L (a n))) :
    Tendsto (fun n : ℕ => tailFirstMoment μ (c n) / tailFirstMoment μ (a n)) atTop (𝓝 1) := by
  obtain ⟨C, B, hC, hB, hpotter⟩ :=
    Probability.exists_slowlyVarying_potter_upper hmeas hpos hL
      (ε := (1 / 2 : ℝ)) (by norm_num)
  let M : ℕ → ℕ := fun n => Nat.ceil (a n)
  let N : ℕ → ℕ := fun n => Nat.ceil (c n)
  let r : ℕ → ℝ := fun n => L (a n) / tailFirstMoment μ (a n)
  let s : ℕ → ℝ := fun n => L (M n : ℝ) / L (a n)
  let q : ℕ → ℝ := fun n => ((N n : ℝ) / (M n : ℝ)) / (c n / a n)
  let U : ℕ → ℝ := fun n => 4 * C * s n * Real.sqrt (q n * K * r n)
  have hct : Tendsto c atTop atTop := tendsto_atTop_mono' atTop hac hat
  have hMt : Tendsto M atTop atTop := tendsto_nat_ceil_atTop.comp hat
  have hNt : Tendsto N atTop atTop := tendsto_nat_ceil_atTop.comp hct
  have hr : Tendsto r atTop (𝓝 0) :=
    witness_div_tailFirstMoment_tendsto_zero μ hμ.1 L hmeas hpos hL hmass |>.comp hat
  have hs : Tendsto s atTop (𝓝 1) := by
    exact witness_nat_ceil_div_self_tendsto_one L hmeas hpos hL hat
  have hNc : Tendsto (fun n : ℕ => (N n : ℝ) / c n) atTop (𝓝 1) :=
    tendsto_nat_ceil_div_atTop.comp hct
  have hMa : Tendsto (fun n : ℕ => (M n : ℝ) / a n) atTop (𝓝 1) :=
    tendsto_nat_ceil_div_atTop.comp hat
  have hq : Tendsto q atTop (𝓝 1) := by
    have hprod := hNc.mul (hMa.inv₀ one_ne_zero)
    have hprod' : Tendsto (fun n : ℕ => ((N n : ℝ) / c n) * (a n / (M n : ℝ)))
        atTop (𝓝 1) := by
      simpa only [one_mul, inv_div, inv_one] using hprod
    apply hprod'.congr'
    filter_upwards [hat.eventually (eventually_gt_atTop (0 : ℝ)),
      hct.eventually (eventually_gt_atTop (0 : ℝ)),
      hMt.eventually (eventually_ge_atTop 1)] with n ha hc hM
    have hMpos : (0 : ℝ) < M n := by exact_mod_cast (show 0 < M n by omega)
    dsimp only [q]
    field_simp [ha.ne', hc.ne', hMpos.ne']
  have hqr : Tendsto (fun n : ℕ => q n * K * r n) atTop (𝓝 0) := by
    simpa only [one_mul, mul_zero] using (hq.mul_const K).mul hr
  have hU : Tendsto U atTop (𝓝 0) := by
    have hlim := ((tendsto_const_nhds (x := (4 * C : ℝ))).mul hs).mul hqr.sqrt
    simpa only [U, Real.sqrt_zero, mul_zero, mul_one] using hlim
  have hMN : ∀ᶠ n in atTop, M n ≤ N n := by
    filter_upwards [hac] with n hn
    exact Nat.ceil_mono hn
  have hM1 : ∀ᶠ n in atTop, 1 ≤ M n := hMt.eventually (eventually_ge_atTop 1)
  have hMB : ∀ᶠ n in atTop, B ≤ (M n : ℝ) := by
    exact (tendsto_natCast_atTop_atTop.comp hMt).eventually (eventually_ge_atTop B)
  have hML : ∀ᶠ n in atTop, 0 < L (M n : ℝ) := by
    exact (tendsto_natCast_atTop_atTop.comp hMt).eventually hpos
  have hbase : ∀ᶠ n in atTop,
      (tailFirstMoment μ (a n) - tailFirstMoment μ (c n)) /
        tailFirstMoment μ (a n) ≤ U n := by
    filter_upwards [hac, hcK, hMN, hM1, hMB, hML, hat.eventually hpos,
      hat.eventually (eventually_ge_atTop (1 : ℝ))] with n hnac hncK hmn hm1 hmB hmL hLa ha1
    have ha : (0 : ℝ) < a n := zero_lt_one.trans_le ha1
    have hc : (0 : ℝ) < c n := ha.trans_le hnac
    have hMpos : (0 : ℝ) < M n := by exact_mod_cast (show 0 < M n by omega)
    have hNpos : (0 : ℝ) < N n := by
      have hN1 : 1 ≤ N n := hm1.trans hmn
      exact_mod_cast (show 0 < N n by omega)
    have hTa := hμ.tailFirstMoment_pos (a n)
    have hqnn : 0 ≤ q n := by
      exact div_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (div_nonneg hc.le ha.le)
    have hrpos : 0 < r n := div_pos hLa hTa
    have hbuild := tailFirstMoment_nat_sub_le_potter μ hμ.1 L hmass hC hpotter
      hm1 hmn hmB hmL
    rw [tailFirstMoment_nat_ceil μ hμ.1, tailFirstMoment_nat_ceil μ hμ.1] at hbuild
    have hca : c n / a n ≤ K * (tailFirstMoment μ (a n) / L (a n)) := by
      rw [div_le_iff₀ ha]
      convert hncK using 1; ring
    have hqbound : (N n : ℝ) / (M n : ℝ) ≤
        q n * (K * (tailFirstMoment μ (a n) / L (a n))) := by
      have heq : (N n : ℝ) / (M n : ℝ) = q n * (c n / a n) := by
        dsimp only [q]
        field_simp [ha.ne', hc.ne', hMpos.ne']
      rw [heq]
      exact mul_le_mul_of_nonneg_left hca hqnn
    have hsqrt := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (N n : ℝ) / M n)
      hqbound (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ))
    have hnormalized : (tailFirstMoment μ (a n) - tailFirstMoment μ (c n)) /
        tailFirstMoment μ (a n) ≤
        4 * C * s n * r n * ((q n * (K * (tailFirstMoment μ (a n) / L (a n)))) ^
          (1 / 2 : ℝ)) := by
      calc
        _ ≤ (4 * C * L (M n : ℝ) * ((N n : ℝ) / (M n : ℝ)) ^ (1 / 2 : ℝ)) /
            tailFirstMoment μ (a n) := div_le_div_of_nonneg_right hbuild hTa.le
        _ ≤ (4 * C * L (M n : ℝ) *
            (q n * (K * (tailFirstMoment μ (a n) / L (a n)))) ^ (1 / 2 : ℝ)) /
            tailFirstMoment μ (a n) := by
              apply div_le_div_of_nonneg_right _ hTa.le
              apply mul_le_mul_of_nonneg_left hsqrt
              exact mul_nonneg (mul_nonneg (by norm_num) hC.le) hmL.le
        _ = _ := by
          dsimp only [s, r]
          field_simp [hTa.ne', hLa.ne']
    apply hnormalized.trans_eq
    dsimp only [U]
    rw [← Real.sqrt_eq_rpow]
    have hrid : r n * Real.sqrt (q n * K * (tailFirstMoment μ (a n) / L (a n))) =
        Real.sqrt (q n * K * r n) := by
      calc
        _ = Real.sqrt ((r n) ^ 2) *
            Real.sqrt (q n * K * (tailFirstMoment μ (a n) / L (a n))) := by
              rw [Real.sqrt_sq hrpos.le]
        _ = Real.sqrt ((r n) ^ 2 *
            (q n * K * (tailFirstMoment μ (a n) / L (a n)))) := by
              rw [Real.sqrt_mul (sq_nonneg _)]
        _ = _ := by
          congr 1
          dsimp only [r]
          field_simp [hTa.ne', hLa.ne']
    calc
      _ = (r n * Real.sqrt (q n * K * (tailFirstMoment μ (a n) / L (a n)))) *
          (4 * C * s n) := by ring_nf
      _ = Real.sqrt (q n * K * r n) * (4 * C * s n) := by rw [hrid]
      _ = _ := by ring
  have hZ : Tendsto (fun n : ℕ =>
      (tailFirstMoment μ (a n) - tailFirstMoment μ (c n)) /
        tailFirstMoment μ (a n)) atTop (𝓝 0) := by
    apply squeeze_zero' _ hbase hU
    filter_upwards [hac] with n hn
    exact div_nonneg (sub_nonneg.mpr (antitone_tailFirstMoment μ hμ.1 hn))
      (hμ.tailFirstMoment_pos (a n)).le
  have hone := (tendsto_const_nhds (x := (1 : ℝ))).sub hZ
  have hone' : Tendsto (fun n : ℕ => 1 -
      (tailFirstMoment μ (a n) - tailFirstMoment μ (c n)) /
        tailFirstMoment μ (a n)) atTop (𝓝 1) := by
    simpa only [sub_zero] using hone
  apply hone'.congr'
  filter_upwards [] with n
  field_simp [(hμ.tailFirstMoment_pos (a n)).ne']
  ring


/-- The residual scale has at most logarithmic growth relative to the
reciprocal actual tail mean. -/
theorem scaleIntegral_le_log_div (μ : PMF ℕ) (hμ : IsLocalCauchy μ) :
    ∃ C B : ℝ, 0 < C ∧ 1 < B ∧ ∀ y : ℝ, B ≤ y →
      scaleIntegral μ y ≤ C * Real.log y / tailFirstMoment μ y := by
  have hratio := (scaleIntegral_div_tailScaleIntegral_tendsto_one μ hμ).eventually
    (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2))
  have hWpos := (tailScaleIntegral_slowlyVarying_and_tendsto μ hμ).2.eventually
    (eventually_gt_atTop (0 : ℝ))
  obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp (hratio.and hWpos)
  refine ⟨2, max 2 B₀, by norm_num, lt_of_lt_of_le one_lt_two (le_max_left _ _), ?_⟩
  intro y hy
  have hyB : B₀ ≤ y := (le_max_right _ _).trans hy
  have hy2 : (2 : ℝ) ≤ y := (le_max_left _ _).trans hy
  have hy1 : (1 : ℝ) ≤ y := le_trans (by norm_num) hy2
  have hVy := (hB₀ y hyB).1
  have hWy := (hB₀ y hyB).2
  have hVW : scaleIntegral μ y ≤ 2 * tailScaleIntegral μ y :=
    ((div_le_iff₀ hWy).mp hVy.le)
  have hW := (Probability.monotone_log_integral_bounds
    (monotone_inv_tailFirstMoment μ hμ) zero_lt_one hy1).2
  rw [← tailScaleIntegral_eq_log_integral] at hW
  calc
    scaleIntegral μ y ≤ 2 * tailScaleIntegral μ y := hVW
    _ ≤ 2 * ((tailFirstMoment μ y)⁻¹ * Real.log (y / 1)) :=
      mul_le_mul_of_nonneg_left hW (by norm_num)
    _ = 2 * Real.log y / tailFirstMoment μ y := by
      rw [div_one]
      ring

/-- The scale product bound used in the source proof of `cor:hw`. -/
theorem scale_product_le (μ : PMF ℕ) (hμ : IsLocalCauchy μ) {a b : ℕ → ℝ}
    (hb : Tendsto b atTop atTop)
    (hba : Tendsto (fun n : ℕ => b n / ((n : ℝ) * tailFirstMoment μ (a n))) atTop (𝓝 1))
    (hT : Tendsto (fun n : ℕ => tailFirstMoment μ (b n) / tailFirstMoment μ (a n)) atTop (𝓝 1))
    (hbn : ∀ᶠ n in atTop, b n ≤ n) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, b n * scaleIntegral μ (b n) ≤ C * ((n : ℝ) * Real.log n) := by
  obtain ⟨C, B, hC, hB, hbound⟩ := scaleIntegral_le_log_div μ hμ
  have hq0 := hba.div hT one_ne_zero
  have hq : Tendsto (fun n : ℕ => b n / ((n : ℝ) * tailFirstMoment μ (b n)))
      atTop (𝓝 1) := by
    have hq0' : Tendsto (fun n : ℕ =>
        (b n / ((n : ℝ) * tailFirstMoment μ (a n))) /
          (tailFirstMoment μ (b n) / tailFirstMoment μ (a n))) atTop (𝓝 1) := by
      change Tendsto (fun n : ℕ =>
        (b n / ((n : ℝ) * tailFirstMoment μ (a n))) /
          (tailFirstMoment μ (b n) / tailFirstMoment μ (a n))) atTop (𝓝 (1 / 1)) at hq0
      simpa only [div_one] using hq0
    apply hq0'.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    field_simp [hnR.ne', (hμ.tailFirstMoment_pos (a n)).ne',
      (hμ.tailFirstMoment_pos (b n)).ne']
  refine ⟨2 * C, ?_⟩
  filter_upwards [hb.eventually (eventually_ge_atTop B), hbn,
    hq.eventually (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2)),
    eventually_ge_atTop (1 : ℕ)] with n hbB hbn' hq2 hn
  have hbpos : 0 < b n := zero_lt_one.trans_le (hB.le.trans hbB)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hqpos : 0 ≤ b n / ((n : ℝ) * tailFirstMoment μ (b n)) :=
    div_nonneg hbpos.le (mul_nonneg hnpos.le (hμ.tailFirstMoment_pos (b n)).le)
  calc
    b n * scaleIntegral μ (b n) ≤
        b n * (C * Real.log (b n) / tailFirstMoment μ (b n)) :=
      mul_le_mul_of_nonneg_left (hbound (b n) hbB) hbpos.le
    _ = C * (b n / ((n : ℝ) * tailFirstMoment μ (b n))) *
        ((n : ℝ) * Real.log (b n)) := by
      field_simp [hnpos.ne', (hμ.tailFirstMoment_pos (b n)).ne']
    _ ≤ C * (b n / ((n : ℝ) * tailFirstMoment μ (b n))) *
        ((n : ℝ) * Real.log n) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC.le hqpos)
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hbpos hbn') (Nat.cast_nonneg n)
    _ ≤ C * 2 * ((n : ℝ) * Real.log n) := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (Nat.cast_nonneg n) hlog)
      exact mul_le_mul_of_nonneg_left hq2.le hC.le
    _ = 2 * C * ((n : ℝ) * Real.log n) := by ring

end CriticalTrees.Cauchy
