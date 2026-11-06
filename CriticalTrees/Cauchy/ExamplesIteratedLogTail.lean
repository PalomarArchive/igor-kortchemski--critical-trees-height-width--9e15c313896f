module

public import CriticalTrees.Cauchy.ExamplesIteratedLogProfile
public import CriticalTrees.Cauchy.ExamplesLawLogPower

/-! # Tail sums and the actual residual scale in Example 2 -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Cauchy

theorem iteratedLog_tail_sum_tendsto (k : ℕ) :
    Tendsto (fun N : ℕ => (∑' j : ℕ, iteratedLogDensity k (j + N : ℕ)) /
      (iteratedLog k N)⁻¹) atTop (𝓝 1) := by
  have hs := summable_iteratedLogDensity k
  have herr := (iteratedLogDensity_div_tail_tendsto k).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hu : Tendsto (fun N : ℕ => 1 + iteratedLogDensity k N / (iteratedLog k N)⁻¹)
      atTop (𝓝 1) := by simpa only [add_zero, Function.comp_def] using herr.const_add 1
  obtain ⟨A, hA⟩ := eventually_atTop.mp (iteratedLog_eventually_all_pos k)
  obtain ⟨B, hB⟩ := eventually_atTop.mp (eventually_integral_Ioi_iteratedLog_tail k)
  let C : ℕ := Nat.ceil (max A B)
  have hC : ∀ N : ℕ, C ≤ N → A ≤ (N : ℝ) ∧ B ≤ (N : ℝ) := by
    intro N hN
    have hcN : (C : ℝ) ≤ N := by exact_mod_cast hN
    exact ⟨((le_max_left A B).trans (Nat.le_ceil _)).trans hcN,
      ((le_max_right A B).trans (Nat.le_ceil _)).trans hcN⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [eventually_ge_atTop C] with N hN
    have ha := (hC N hN).1
    have hb := (hC N hN).2
    have hp : 0 < (iteratedLog k N)⁻¹ := inv_pos.mpr (hA N ha k le_rfl)
    apply (le_div_iff₀ hp).mpr
    rw [one_mul, ← (hB N hb).2]
    apply AntitoneOn.integral_le_tsum_comp_add N
      (iteratedLogDensity_antitoneOn k (fun x hx => hA x (ha.trans hx))) hs
    intro x hx
    exact mul_nonneg (sq_nonneg _) (Finset.prod_nonneg (fun j hj =>
      (inv_pos.mpr (hA x (ha.trans hx.le) j (Finset.mem_range.mp hj).le)).le))
  · filter_upwards [eventually_ge_atTop C] with N hN
    have ha := (hC N hN).1
    have hb := (hC N hN).2
    have hp : 0 < (iteratedLog k N)⁻¹ := inv_pos.mpr (hA N ha k le_rfl)
    have hbound := AntitoneOn.tsum_comp_add_le_integral N
      (iteratedLogDensity_antitoneOn k (fun x hx => hA x (ha.trans hx))) (hB N hb).1
      (fun x hx => mul_nonneg (sq_nonneg _) (Finset.prod_nonneg (fun j hj =>
        (inv_pos.mpr (hA x (ha.trans hx.le) j (Finset.mem_range.mp hj).le)).le)))
    have hbInt : (∫ t in Set.Ioi (N : ℝ), iteratedLogDensity k t) =
        (iteratedLog k N)⁻¹ := (hB N hb).2
    rw [hbInt] at hbound
    have hsN : Summable (fun j : ℕ => iteratedLogDensity k (j + N : ℕ)) :=
      (summable_nat_add_iff N).2 hs
    have hsum : (∑' j : ℕ, iteratedLogDensity k (j + N : ℕ)) ≤
        iteratedLogDensity k N + (iteratedLog k N)⁻¹ := by
      rw [hsN.tsum_eq_zero_add]
      simp only [zero_add]
      apply add_le_add_right
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hbound
    calc
      _ ≤ (iteratedLogDensity k N + (iteratedLog k N)⁻¹) / (iteratedLog k N)⁻¹ :=
        div_le_div_of_nonneg_right hsum hp.le
      _ = _ := by rw [add_div, div_self hp.ne', add_comm]

theorem iteratedLog_tail_sum_of_ratio (k : ℕ) {u : ℕ → ℝ} (hu : Summable u)
    (hr : Tendsto (fun n : ℕ => u n / iteratedLogDensity k n) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ => (∑' j : ℕ, u (j + N)) / (iteratedLog k N)⁻¹)
      atTop (𝓝 1) := by
  have hv := summable_iteratedLogDensity k
  have hvpos : ∀ᶠ n : ℕ in atTop, 0 < iteratedLogDensity k n := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (iteratedLog_eventually_all_pos k)] with n hn
    exact mul_pos (pow_pos (inv_pos.mpr (hn k le_rfl)) 2)
      (Finset.prod_pos (fun j hj => inv_pos.mpr (hn j (Finset.mem_range.mp hj).le)))
  have hmain := (summable_tail_ratio_tendsto_one hu hv hvpos hr).mul
    (iteratedLog_tail_sum_tendsto k)
  simp only [one_mul] at hmain
  apply hmain.congr'
  obtain ⟨M, hM⟩ := eventually_atTop.mp hvpos
  filter_upwards [eventually_ge_atTop M] with N hN
  have hsN : Summable (fun j : ℕ => iteratedLogDensity k (j + N : ℕ)) :=
    (summable_nat_add_iff N).2 hv
  have hp : 0 < ∑' j : ℕ, iteratedLogDensity k (j + N : ℕ) :=
    hsN.tsum_pos (fun j => (hM (j + N) (by omega)).le) 0 (hM (0 + N) (by omega))
  exact div_mul_div_cancel₀ hp.ne'

theorem iteratedLog_tailFirstMoment (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {k : ℕ} (hk : 1 ≤ k)
    (hcoeff : Tendsto (fun n : ℕ => localMassCoefficient μ n /
      iteratedLogCoefficient k n) atTop (𝓝 1)) :
    Tendsto (fun x : ℝ => tailFirstMoment μ x / (iteratedLog k x)⁻¹) atTop (𝓝 1) := by
  have hs : Summable (fun n : ℕ => (n : ℝ) * (μ n).toReal) := by
    simpa only [show ∀ n : ℕ, (0 : ℝ) ≤ n from Nat.cast_nonneg, ite_true] using
      summable_tailFirstMoment_series μ hμ.1 0
  have hr : Tendsto (fun n : ℕ => ((n : ℝ) * (μ n).toReal) / iteratedLogDensity k n)
      atTop (𝓝 1) := by
    apply hcoeff.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [iteratedLogDensity_eq_div hk]
    unfold localMassCoefficient
    field_simp
  have hn := iteratedLog_tail_sum_of_ratio k hs hr
  have hn' : Tendsto (fun N : ℕ => tailFirstMoment μ N / (iteratedLog k N)⁻¹)
      atTop (𝓝 1) := by
    simpa only [tailFirstMoment_nat_eq_shifted_tsum μ hμ.1] using hn
  have hcTop : Tendsto (fun x : ℝ => (Nat.ceil x : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_nat_ceil_atTop
  have hlog := log_ratio_tendsto_one hcTop tendsto_id tendsto_nat_ceil_div_atTop
  have hiter := iteratedLog_ratio_tendsto_one hcTop tendsto_id hlog hk
  have hinv := hiter.inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)
  simp only [inv_div, inv_one] at hinv
  have hmain := (hn'.comp tendsto_nat_ceil_atTop).mul hinv
  simp only [one_mul] at hmain
  apply hmain.congr'
  filter_upwards [hcTop.eventually (iteratedLog_eventually_pos k)] with x hx
  simp only [Function.comp_def, id_eq] at hx ⊢
  rw [tailFirstMoment_nat_ceil μ hμ.1]
  field_simp [hx.ne']

/-- Example 2, residual scale. -/
theorem example2_ellStar (μ : PMF ℕ) (hμ : IsLocalCauchy μ) {k : ℕ} (hk : 2 ≤ k)
    (hcoeff : Tendsto (fun n : ℕ => localMassCoefficient μ n /
      iteratedLogCoefficient k n) atTop (𝓝 1)) :
    Tendsto (fun x : ℝ => ellStar μ x / (iteratedLog k x)⁻¹) atTop (𝓝 1) := by
  have h := (ellStar_div_tailFirstMoment_tendsto_one μ hμ).mul
    (iteratedLog_tailFirstMoment μ hμ (by omega : 1 ≤ k) hcoeff)
  simp only [one_mul] at h
  exact h.congr' (Eventually.of_forall fun x => div_mul_div_cancel₀ (hμ.tailFirstMoment_pos x).ne')

/-- Example 2 has a critical local-Cauchy law with the prescribed coefficient. -/
theorem example2_exists {k : ℕ} (hk : 2 ≤ k) :
    ∃ μ : PMF ℕ, IsLocalCauchy μ ∧
      Tendsto (fun n : ℕ => localMassCoefficient μ n /
        iteratedLogCoefficient k n) atTop (𝓝 1) := by
  have hs : Summable (fun n : ℕ => iteratedLogCoefficient k n / (n : ℝ)) := by
    apply (summable_iteratedLogDensity k).congr
    intro n
    exact iteratedLogDensity_eq_div (by omega : 1 ≤ k) n
  obtain ⟨μ, hμ, heq⟩ := exists_isLocalCauchy_of_summable_profile (iteratedLogCoefficient k)
    (measurable_iteratedLogCoefficient k) (iteratedLogCoefficient_eventually_pos k)
    (iteratedLogCoefficient_slowlyVarying (by omega : 1 ≤ k)) hs
  refine ⟨μ, hμ, ?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [heq, tendsto_natCast_atTop_atTop.eventually
    (iteratedLogCoefficient_eventually_pos k)] with n hn hLn
  rw [hn, div_self hLn.ne']

end CriticalTrees.Cauchy
