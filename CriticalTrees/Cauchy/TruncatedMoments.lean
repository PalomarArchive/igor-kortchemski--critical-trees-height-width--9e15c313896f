module

public import CriticalTrees.Cauchy.Quantile
public import CriticalTrees.Cauchy.TailMeanComparison
public import CriticalTrees.Probability.SlowVariationReciprocal
import Mathlib.Tactic

/-! # Truncated moment estimates for local Cauchy laws -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Cauchy

/-- The real upper tail of the walk increment is eventually at most twice its
Karamata equivalent. -/
theorem stepTail_le_two_witness (μ : PMF ℕ) (L : ℝ → ℝ) (hmeas : Measurable L)
    (hpos : ∀ᶠ x : ℝ in atTop, 0 < L x) (hL : StableTrees.SlowlyVarying L)
    (hmass : ∀ k : ℕ, 1 ≤ k → (μ k).toReal = L k / (k : ℝ) ^ 2) :
    ∀ᶠ x : ℝ in atTop, stepTail μ x ≤ 2 * L x / x := by
  have hlim := (stepTail_mul_div_tendsto_one μ L hmeas hpos hL hmass).eventually
    (Iio_mem_nhds (show (1 : ℝ) < 2 by norm_num))
  filter_upwards [hlim, hpos, eventually_gt_atTop (0 : ℝ)] with x hx hLx hxpos
  rw [div_lt_iff₀ hLx] at hx
  apply (le_div_iff₀ hxpos).2
  nlinarith

private theorem tendsto_self_mul_witness_atTop (L : ℝ → ℝ) (hmeas : Measurable L)
    (hpos : ∀ᶠ x : ℝ in atTop, 0 < L x) (hL : StableTrees.SlowlyVarying L) :
    Tendsto (fun x : ℝ => x * L x) atTop atTop := by
  obtain ⟨C, B₀, hC, hB₀, hp⟩ := Probability.exists_slowlyVarying_potter_reverse
    hmeas hpos hL (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hpos
  let B := max B₀ (max 1 N)
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _ |>.trans (le_max_right _ _))
  have hB₀B : B₀ ≤ B := le_max_left _ _
  have hNB : N ≤ B := le_max_right _ _ |>.trans (le_max_right _ _)
  have hLB : 0 < L B := hN B hNB
  let D := Real.sqrt B * L B / C
  have hD : 0 < D := div_pos (mul_pos (Real.sqrt_pos.2 hB) hLB) hC
  have hlim : Tendsto (fun x : ℝ => D * Real.sqrt x) atTop atTop := by
    exact Real.tendsto_sqrt_atTop.const_mul_atTop hD
  apply tendsto_atTop_mono' atTop _ hlim
  filter_upwards [hpos, eventually_ge_atTop B] with x hLx hxB
  have hx : 0 < x := hB.trans_le hxB
  have hsqrt : 0 < Real.sqrt (x / B) := Real.sqrt_pos.2 (div_pos hx hB)
  have hp' := hp B x hB₀B hxB
  rw [← Real.sqrt_eq_rpow] at hp'
  have hp_le : L B ≤ (C * Real.sqrt (x / B)) * L x := (div_le_iff₀ hLx).mp hp'
  have hlower : L B / (C * Real.sqrt (x / B)) ≤ L x := by
    apply (div_le_iff₀ (mul_pos hC hsqrt)).2
    nlinarith
  calc
    D * Real.sqrt x = x * (L B / (C * Real.sqrt (x / B))) := by
      dsimp only [D]
      rw [Real.sqrt_div hx.le]
      have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
      have hsB : 0 < Real.sqrt B := Real.sqrt_pos.2 hB
      field_simp [hC.ne', hsx.ne', hsB.ne']
      nlinarith [Real.sq_sqrt hx.le, Real.sq_sqrt hB.le]
    _ ≤ x * L x := mul_le_mul_of_nonneg_left hlower hx.le

private theorem eventually_high_witness_sum_le (L : ℝ → ℝ) (hmeas : Measurable L)
    (hpos : ∀ᶠ x : ℝ in atTop, 0 < L x) (hL : StableTrees.SlowlyVarying L)
    {η : ℝ} (hη : 0 < η) (hη1 : η < 1) :
    ∀ᶠ N : ℕ in atTop, ∑ k ∈ Finset.Ico (Nat.ceil (η * N)) (N + 1), L k ≤
      (5 / 4 : ℝ) * (N : ℝ) * L N := by
  have hu := Probability.eventually_uniform_log_exp_ratio hmeas hL
    (K := Set.Icc (Real.log η) 0) isCompact_Icc (Real.log_pos (by norm_num : (1 : ℝ) < 5 / 4))
  obtain ⟨T, hT⟩ := eventually_atTop.mp hu
  have hNt : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hηtop : Tendsto (fun N : ℕ => η * (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hη
  obtain ⟨A, hA⟩ := eventually_atTop.mp hpos
  filter_upwards [hNt.eventually (eventually_ge_atTop T), hηtop.eventually_ge_atTop A,
    eventually_gt_atTop (0 : ℕ)] with N hN hηA hNnat
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hNnat
  have hLN : 0 < L N := hA N (hηA.trans (by
    exact_mod_cast (show η * (N : ℝ) ≤ N by nlinarith)))
  have hterm (k : ℕ) (hk : k ∈ Finset.Ico (Nat.ceil (η * N)) (N + 1)) :
      L k ≤ (5 / 4 : ℝ) * L N := by
    have hkMN := Finset.mem_Ico.mp hk
    have hkN : k ≤ N := by omega
    have hkη : η * (N : ℝ) ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hkMN.1)
    have hkpos : (0 : ℝ) < k := by
      exact (mul_pos hη hNpos).trans_le hkη
    have hdivlo : η ≤ (k : ℝ) / N := (le_div_iff₀ hNpos).2 (by simpa only [mul_comm] using hkη)
    have hdivhi : (k : ℝ) / N ≤ 1 := (div_le_one hNpos).2 (by exact_mod_cast hkN)
    have hvlo : Real.log η ≤ Real.log ((k : ℝ) / N) := Real.log_le_log hη hdivlo
    have hvhi : Real.log ((k : ℝ) / N) ≤ 0 := by
      simpa only [Real.log_one] using Real.log_le_log (div_pos hkpos hNpos) hdivhi
    have hraw := hT (Real.log (N : ℝ)) hN (Real.log ((k : ℝ) / N)) ⟨hvlo, hvhi⟩
    have hexp : Real.exp (Real.log (N : ℝ) + Real.log ((k : ℝ) / N)) = (k : ℝ) := by
      rw [Real.exp_add, Real.exp_log hNpos, Real.exp_log (div_pos hkpos hNpos),
        mul_div_cancel₀ _ hNpos.ne']
    have hLNk : 0 < L k := hA k (hηA.trans hkη)
    have hlog : Real.log (L k) - Real.log (L N) < Real.log (5 / 4 : ℝ) := by
      have hright := (abs_lt.mp hraw).2
      simpa only [hexp, Real.exp_log hNpos] using hright
    have hratio : L k / L N < (5 / 4 : ℝ) := by
      apply (Real.log_lt_log_iff (div_pos hLNk hLN) (by norm_num)).mp
      rwa [Real.log_div hLNk.ne' hLN.ne']
    exact ((div_lt_iff₀ hLN).mp hratio).le
  have hMN : Nat.ceil (η * N) ≤ N := by
    apply Nat.ceil_le.mpr
    exact_mod_cast (show η * (N : ℝ) ≤ N by nlinarith)
  have hMpos : 0 < Nat.ceil (η * N) := Nat.ceil_pos.mpr (mul_pos hη hNpos)
  calc
    (∑ k ∈ Finset.Ico (Nat.ceil (η * N)) (N + 1), L k) ≤
        ∑ _k ∈ Finset.Ico (Nat.ceil (η * N)) (N + 1), (5 / 4 : ℝ) * L N :=
      Finset.sum_le_sum fun k hk => hterm k hk
    _ = ((N + 1 - Nat.ceil (η * N) : ℕ) : ℝ) * ((5 / 4 : ℝ) * L N) := by
      simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ (5 / 4 : ℝ) * (N : ℝ) * L N := by
      have hcard : ((N + 1 - Nat.ceil (η * N) : ℕ) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (show N + 1 - Nat.ceil (η * N) ≤ N by
          omega)
      nlinarith [mul_nonneg (Nat.cast_nonneg N) hLN.le]

private theorem eventually_low_witness_sum_le (L : ℝ → ℝ)
    (hpos : ∀ᶠ x : ℝ in atTop, 0 < L x) {C B η : ℝ} (hC : 0 < C) (hB : 0 < B)
    (hp : ∀ x y : ℝ, B ≤ x → x ≤ y → L x / L y ≤ C * (y / x) ^ (1 / 2 : ℝ))
    (hη : 0 < η) (hη1 : η < 1) (hcoef : 4 * C * Real.sqrt (2 * η) ≤ 1) :
    ∀ᶠ N : ℕ in atTop, ∑ k ∈ Finset.Ico (Nat.ceil B) (Nat.ceil (η * N)), L k ≤
      (N : ℝ) * L N := by
  have hηtop : Tendsto (fun N : ℕ => η * (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hη
  have hMtop : Tendsto (fun N : ℕ => (Nat.ceil (η * N) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp tendsto_nat_ceil_atTop).comp hηtop
  filter_upwards [hηtop.eventually_ge_atTop 1, hMtop.eventually_ge_atTop (Nat.ceil B : ℝ),
    tendsto_natCast_atTop_atTop.eventually hpos,
    eventually_gt_atTop (0 : ℕ)] with N hηN hBM hLN hNnat
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hNnat
  have hBN1 : 1 ≤ Nat.ceil B := Nat.ceil_pos.mpr hB
  have hBMnat : Nat.ceil B ≤ Nat.ceil (η * N) := by exact_mod_cast hBM
  have hMle : (Nat.ceil (η * N) : ℝ) ≤ 2 * η * N := by
    have hlt := Nat.ceil_lt_add_one (mul_nonneg hη.le (Nat.cast_nonneg N))
    linarith
  have hMN : Nat.ceil (η * N) ≤ N := by
    apply Nat.ceil_le.mpr
    exact_mod_cast (show η * (N : ℝ) ≤ N by
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNnat
      nlinarith)
  have hterm (k : ℕ) (hk : k ∈ Finset.Ico (Nat.ceil B) (Nat.ceil (η * N))) :
      L k ≤ C * L N * Real.sqrt N / Real.sqrt k := by
    have hk' := Finset.mem_Ico.mp hk
    have hBk : B ≤ (k : ℝ) := (Nat.le_ceil B).trans (by exact_mod_cast hk'.1)
    have hkpos : (0 : ℝ) < k := hB.trans_le hBk
    have hkN : (k : ℝ) ≤ N := by
      have : k ≤ N := le_trans (Nat.le_of_lt_succ (by omega)) hMN
      exact_mod_cast this
    have hraw := hp k N hBk hkN
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div (Nat.cast_nonneg N)] at hraw
    calc
      L k ≤ (C * (Real.sqrt N / Real.sqrt k)) * L N := (div_le_iff₀ hLN).mp hraw
      _ = C * L N * Real.sqrt N / Real.sqrt k := by ring
  calc
    (∑ k ∈ Finset.Ico (Nat.ceil B) (Nat.ceil (η * N)), L k) ≤
        ∑ k ∈ Finset.Ico (Nat.ceil B) (Nat.ceil (η * N)),
          C * L N * Real.sqrt N / Real.sqrt k :=
      Finset.sum_le_sum fun k hk => hterm k hk
    _ = (C * L N * Real.sqrt N) *
        ∑ k ∈ Finset.Ico (Nat.ceil B) (Nat.ceil (η * N)), (k : ℝ) ^ (-1 / 2 : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hBk : B ≤ (k : ℝ) := (Nat.le_ceil B).trans (by exact_mod_cast (Finset.mem_Ico.mp hk).1)
      have hkpos : (0 : ℝ) < k := hB.trans_le hBk
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hkpos.le,
        ← Real.sqrt_eq_rpow]
      ring
    _ ≤ (C * L N * Real.sqrt N) * (4 * (Nat.ceil (η * N) : ℝ) ^ (1 / 2 : ℝ)) := by
      apply mul_le_mul_of_nonneg_left (sum_Ico_neg_half_le _ _ hBN1 hBMnat)
      exact mul_nonneg (mul_nonneg hC.le hLN.le) (Real.sqrt_nonneg _)
    _ = 4 * C * L N * Real.sqrt N * Real.sqrt (Nat.ceil (η * N) : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      ring
    _ ≤ 4 * C * L N * Real.sqrt N * Real.sqrt (2 * η * N) := by
      apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hMle)
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC.le) hLN.le) (Real.sqrt_nonneg _)
    _ = (4 * C * Real.sqrt (2 * η)) * ((N : ℝ) * L N) := by
      rw [Real.sqrt_mul (show 0 ≤ 2 * η by positivity)]
      have hsN : Real.sqrt (N : ℝ) * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt hNpos.le
      calc
        4 * C * L N * Real.sqrt N * (Real.sqrt (2 * η) * Real.sqrt N) =
            (4 * C * Real.sqrt (2 * η)) * ((Real.sqrt N * Real.sqrt N) * L N) := by ring
        _ = _ := by rw [hsN]
    _ ≤ (N : ℝ) * L N := by
      have hs : 0 ≤ (N : ℝ) * L N := mul_nonneg hNpos.le hLN.le
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hcoef hs

private theorem eventually_nat_sum_witness_le_three (L : ℝ → ℝ) (hmeas : Measurable L)
    (hpos : ∀ᶠ x : ℝ in atTop, 0 < L x) (hL : StableTrees.SlowlyVarying L) :
    ∀ᶠ N : ℕ in atTop, ∑ k ∈ Finset.Ico 1 (N + 1), L k ≤ 3 * (N : ℝ) * L N := by
  obtain ⟨C, B, hC, hB, hp⟩ := Probability.exists_slowlyVarying_potter_reverse
    hmeas hpos hL (show (0 : ℝ) < 1 / 2 by norm_num)
  let η : ℝ := 1 / (256 * (C + 1) ^ 2)
  have hη : 0 < η := by dsimp [η]; positivity
  have hCp : (1 : ℝ) ≤ C + 1 := by linarith
  have hden : (1 : ℝ) ≤ 256 * (C + 1) ^ 2 := by nlinarith [sq_nonneg C, sq_nonneg (C + 1)]
  have hη1 : η < 1 := by
    dsimp [η]
    exact (div_lt_one (by positivity)).2 (by nlinarith)
  have hsqrt : Real.sqrt (2 * η) ≤ 1 / (8 * (C + 1)) := by
    apply (Real.sqrt_le_iff).2 ⟨by positivity, ?_⟩
    dsimp [η]
    have hd : 0 < (C + 1) ^ 2 := by positivity
    field_simp
    nlinarith [sq_nonneg C]
  have hcoef : 4 * C * Real.sqrt (2 * η) ≤ 1 := by
    calc
      4 * C * Real.sqrt (2 * η) ≤ 4 * C * (1 / (8 * (C + 1))) := by
        apply mul_le_mul_of_nonneg_left hsqrt
        positivity
      _ = C / (2 * (C + 1)) := by field_simp; ring
      _ ≤ 1 := by
        apply (div_le_one (by positivity)).2
        linarith
  have hhigh := eventually_high_witness_sum_le L hmeas hpos hL hη hη1
  have hlow := eventually_low_witness_sum_le L hpos hC hB hp hη hη1 hcoef
  have hηtop : Tendsto (fun N : ℕ => η * (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hη
  have hMtop : Tendsto (fun N : ℕ => (Nat.ceil (η * N) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp tendsto_nat_ceil_atTop).comp hηtop
  have hprod : Tendsto (fun N : ℕ => (N : ℝ) * L N) atTop atTop :=
    (tendsto_self_mul_witness_atTop L hmeas hpos hL).comp tendsto_natCast_atTop_atTop
  let I : ℝ := ∑ k ∈ Finset.Ico 1 (Nat.ceil B), L k
  filter_upwards [hhigh, hlow, hMtop.eventually_ge_atTop (Nat.ceil B : ℝ),
    hprod.eventually_ge_atTop (2 * I), tendsto_natCast_atTop_atTop.eventually hpos,
    eventually_gt_atTop (0 : ℕ)] with N hH hLo hBM hI hLN hNnat
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hNnat
  have hBMnat : Nat.ceil B ≤ Nat.ceil (η * N) := by exact_mod_cast hBM
  have hMN : Nat.ceil (η * N) ≤ N + 1 := by
    apply Nat.ceil_le.mpr
    exact_mod_cast (show η * (N : ℝ) ≤ N + 1 by
      have hNpos' : (0 : ℝ) ≤ N := hNpos.le
      have hN1 : (1 : ℝ) ≤ N + 1 := by linarith
      nlinarith)
  have hIhalf : I ≤ (1 / 2 : ℝ) * (N : ℝ) * L N := by
    dsimp only [I] at hI ⊢
    linarith
  have hM1 : 1 ≤ Nat.ceil (η * N) := Nat.ceil_pos.mpr (mul_pos hη hNpos)
  have hsplit : (∑ k ∈ Finset.Ico 1 (N + 1), L k) =
      (∑ k ∈ Finset.Ico 1 (Nat.ceil B), L k) +
        (∑ k ∈ Finset.Ico (Nat.ceil B) (Nat.ceil (η * N)), L k) +
          ∑ k ∈ Finset.Ico (Nat.ceil (η * N)) (N + 1), L k := by
    symm
    rw [Finset.sum_Ico_consecutive _ (Nat.one_le_iff_ne_zero.mpr (by
      exact Nat.ne_of_gt (Nat.ceil_pos.mpr hB))) hBMnat,
      Finset.sum_Ico_consecutive _ hM1 hMN]
  rw [hsplit]
  change I + _ + _ ≤ _
  calc
    _ ≤ (1 / 2 : ℝ) * (N : ℝ) * L N + (N : ℝ) * L N + (5 / 4 : ℝ) * (N : ℝ) * L N :=
      add_le_add (add_le_add hIhalf hLo) hH
    _ ≤ 3 * (N : ℝ) * L N := by
      nlinarith [mul_nonneg hNpos.le hLN.le]

private theorem eventually_realFloorAddOne_sum_witness_le (L : ℝ → ℝ) (hmeas : Measurable L)
    (hpos : ∀ᶠ x : ℝ in atTop, 0 < L x) (hL : StableTrees.SlowlyVarying L) :
    ∀ᶠ x : ℝ in atTop, (∑ k ∈ Finset.Ico 1 (⌊x⌋₊ + 2), L k) ≤
      (7 / 2 : ℝ) * x * L x := by
  let N : ℝ → ℕ := fun x => ⌊x⌋₊ + 1
  have hNt : Tendsto N atTop atTop := by
    apply tendsto_atTop_mono' atTop _ tendsto_nat_floor_atTop
    exact Eventually.of_forall fun x => by simp only [N, Nat.le_add_right]
  have hNReal : Tendsto (fun x : ℝ => (N x : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hNt
  have hNratio : Tendsto (fun x : ℝ => (N x : ℝ) / x) atTop (𝓝 1) := by
    have hi : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero 
    have hadd := tendsto_nat_floor_div_atTop.add hi
    simpa only [N, Nat.cast_add, Nat.cast_one, add_div, div_eq_mul_inv, add_mul, one_mul, add_zero] using hadd
  have hLratio0 := Probability.slowlyVarying_ratio_of_tendsto_factor hmeas hpos hL tendsto_id
    hNratio zero_lt_one
  have hLratio : Tendsto (fun x : ℝ => L (N x : ℝ) / L x) atTop (𝓝 1) := by
    apply hLratio0.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    change L ((N x : ℝ) / x * x) / L x = _
    rw [div_mul_cancel₀ _ hx.ne']
  have hprod : Tendsto (fun x : ℝ => (N x : ℝ) / x * (L (N x : ℝ) / L x)) atTop (𝓝 1) := by
    simpa only [one_mul] using hNratio.mul hLratio
  have hprod7 := hprod.eventually (Iio_mem_nhds (show (1 : ℝ) < 7 / 6 by norm_num))
  have hsum := hNt.eventually (eventually_nat_sum_witness_le_three L hmeas hpos hL)
  filter_upwards [hsum, hprod7, hpos, eventually_gt_atTop (0 : ℝ)] with x hs hp hLx hx
  have hcancel : (N x : ℝ) * L (N x : ℝ) ≤ (7 / 6 : ℝ) * (x * L x) := by
    rw [div_mul_div_comm] at hp
    exact (div_le_iff₀ (mul_pos hx hLx)).mp hp.le
  change (∑ k ∈ Finset.Ico 1 (N x + 1), L k) ≤ _
  calc
    _ ≤ 3 * (N x : ℝ) * L (N x : ℝ) := hs
    _ = 3 * ((N x : ℝ) * L (N x : ℝ)) := by ring
    _ ≤ 3 * ((7 / 6 : ℝ) * (x * L x)) := mul_le_mul_of_nonneg_left hcancel (by norm_num)
    _ = (7 / 2 : ℝ) * x * L x := by ring

private theorem truncatedSecondMoment_le_zeroAtom_add_sum (μ : PMF ℕ) (L : ℝ → ℝ)
    (hmass : ∀ k : ℕ, 1 ≤ k → (μ k).toReal = L k / (k : ℝ) ^ 2)
    {x : ℝ} (hx : 0 ≤ x) :
    (∫ k : ℕ, (if (k : ℝ) - 1 ≤ x then ((k : ℝ) - 1) ^ 2 else 0) ∂μ.toMeasure) ≤
      (μ 0).toReal + ∑ k ∈ Finset.Ico 1 (⌊x⌋₊ + 2), L k := by
  classical
  let N : ℕ := ⌊x⌋₊ + 1
  let f : ℕ → ℝ := fun k => if (k : ℝ) - 1 ≤ x then ((k : ℝ) - 1) ^ 2 else 0
  have hf : Integrable f μ.toMeasure := by
    apply Integrable.of_mem_Icc 0 (1 + x ^ 2) (measurable_of_countable f).aemeasurable
    apply Eventually.of_forall
    intro k
    constructor
    · dsimp only [f]
      split_ifs <;> positivity
    · dsimp only [f]
      split_ifs with hk
      · by_cases hk0 : k = 0
        · subst k
          norm_num
          positivity
        · have hk1 : 1 ≤ k := by omega
          have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
          have hstep : 0 ≤ (k : ℝ) - 1 := by linarith
          have hsquare : ((k : ℝ) - 1) ^ 2 ≤ x ^ 2 := by nlinarith
          linarith
      · positivity
  have hout (k : ℕ) (hk : k ∉ Finset.range (N + 1)) : f k = 0 := by
    dsimp only [f]
    rw [ite_eq_right]
    have hk' : N + 1 ≤ k := by simpa only [Finset.mem_range, not_lt] using hk
    have hk1 : 1 ≤ k := by dsimp only [N] at hk'; omega
    have hkreal : x + 1 < (k : ℝ) := by
      calc
        x + 1 < (⌊x⌋₊ : ℝ) + 2 := by linarith [Nat.lt_floor_add_one x]
        _ = ((N+1 : ℕ) : ℝ) := by dsimp only [N]; push_cast; ring
        _ ≤ (k : ℝ) := by exact_mod_cast hk'
    linarith
  rw [μ.integral_eq_tsum f hf, tsum_eq_sum (s := Finset.range (N + 1)) (fun k hk => by
    rw [hout k hk, smul_zero])]
  have hactive (k : ℕ) (hk : k ∈ Finset.range (N + 1)) : (k : ℝ) - 1 ≤ x := by
    have hkN : k ≤ N := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk
    have hkR : (k : ℝ) ≤ N := by exact_mod_cast hkN
    dsimp only [N] at hkR
    have hfloor : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
    by_cases hk0 : k = 0
    · subst k
      norm_num
      linarith
    · have hk1 : 1 ≤ k := by omega
      have hks : k - 1 ≤ ⌊x⌋₊ := by dsimp only [N] at hkN; omega
      have hkR2 : ((k - 1 : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hks
      rw [Nat.cast_sub hk1, Nat.cast_one] at hkR2
      linarith
  simp only [smul_eq_mul]
  have heq : (∑ k ∈ Finset.range (N + 1), (μ k).toReal * f k) =
      ∑ k ∈ Finset.range (N + 1), ((k : ℝ) - 1) ^ 2 * (μ k).toReal := by
    apply Finset.sum_congr rfl
    intro k hk
    dsimp only [f]
    rw [ite_eq_left (hactive k hk)]
    ring
  rw [heq, Finset.sum_range_succ', add_comm]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_sub, neg_sq,
    add_sub_cancel_right, one_pow, one_mul]
  apply add_le_add_right
  calc
    (∑ i ∈ Finset.range N, (i : ℝ) ^ 2 * (μ (i + 1)).toReal) ≤
        ∑ i ∈ Finset.range N, L (i + 1) := by
      apply Finset.sum_le_sum
      intro i hi
      let k := i + 1
      have hk1 : 1 ≤ k := by omega
      have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have hμ0 : 0 ≤ (μ k).toReal := ENNReal.toReal_nonneg
      rw [hmass k hk1, le_div_iff₀ (sq_pos_of_pos hkpos)] at hμ0
      have hL0 : 0 ≤ L k := by simpa only [zero_mul] using hμ0
      rw [hmass k hk1]
      have hik : (i : ℝ) ≤ (k : ℝ) := by
        dsimp only [k]
        push_cast
        norm_num
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have hsq : (i : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by nlinarith
      calc
        (i : ℝ) ^ 2 * (L k / (k : ℝ) ^ 2) = ((i : ℝ) ^ 2 / (k : ℝ) ^ 2) * L k := by ring
        _ ≤ 1 * L k := by
          apply mul_le_mul_of_nonneg_right _ hL0
          exact (div_le_one (sq_pos_of_pos hkpos)).2 hsq
        _ = L k := one_mul _
        _ = L ((i : ℝ) + 1) := by
          congr 1
          dsimp only [k]
          push_cast
          ring
    _ = ∑ k ∈ Finset.Ico 1 (N + 1), L k := by
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      apply Finset.sum_congr rfl
      intro i hi
      congr 1
      push_cast
      ring

/-- The truncated second moment is eventually bounded by `4xL(x)`. -/
theorem truncatedSecondMoment_le (μ : PMF ℕ) (L : ℝ → ℝ) (hmeas : Measurable L)
    (hpos : ∀ᶠ x : ℝ in atTop, 0 < L x) (hL : StableTrees.SlowlyVarying L)
    (hmass : ∀ k : ℕ, 1 ≤ k → (μ k).toReal = L k / (k : ℝ) ^ 2) :
    ∀ᶠ x : ℝ in atTop,
      (∫ k : ℕ, (if (k : ℝ) - 1 ≤ x then ((k : ℝ) - 1) ^ 2 else 0) ∂μ.toMeasure) ≤
        4 * x * L x := by
  have hsum := eventually_realFloorAddOne_sum_witness_le L hmeas hpos hL
  have hprod : Tendsto (fun x : ℝ => x * L x) atTop atTop :=
    tendsto_self_mul_witness_atTop L hmeas hpos hL
  filter_upwards [hsum, hprod.eventually_ge_atTop (2 * (μ 0).toReal),
    eventually_ge_atTop (0 : ℝ)] with x hs hp hx
  calc
    (∫ k : ℕ, (if (k : ℝ) - 1 ≤ x then ((k : ℝ) - 1) ^ 2 else 0) ∂μ.toMeasure) ≤
        (μ 0).toReal + ∑ k ∈ Finset.Ico 1 (⌊x⌋₊ + 2), L k :=
      truncatedSecondMoment_le_zeroAtom_add_sum μ L hmass hx
    _ ≤ (μ 0).toReal + (7 / 2 : ℝ) * x * L x := add_le_add_right hs _
    _ ≤ (1 / 2 : ℝ) * x * L x + (7 / 2 : ℝ) * x * L x := by linarith
    _ = 4 * x * L x := by ring

end CriticalTrees.Cauchy
