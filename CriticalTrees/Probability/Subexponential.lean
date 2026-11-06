module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Tactic.Linarith

/-!
# Logarithmic meaning of subexponential probabilities

All hypotheses and conclusions use one filter refining `atTop`. In particular,
probabilities may vanish outside an admissible-size set. No nontrivial-filter
assumption is needed; the empty admissible-size filter is included.
-/

@[expose] public section

open Filter
open scoped Topology

namespace CriticalTrees.Probability

/-- An eventual positive probability bounded below by every exponential has
logarithm negligible compared with the size parameter. -/
theorem tendsto_log_div_zero_of_exp_lower {l : Filter ℕ} (hl : l ≤ atTop)
    {p : ℕ → ℝ} (hp : ∀ᶠ n in l, 0 < p n ∧ p n ≤ 1)
    (hlower : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ (n : ℕ) in l, Real.exp (-ε * (n : ℝ)) ≤ p n) :
    Tendsto (fun n => Real.log (p n) / (n : ℝ)) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hnlarge : ∀ᶠ (n : ℕ) in l, 1 ≤ n :=
    (eventually_ge_atTop 1).filter_mono hl
  filter_upwards [hp, hlower (ε / 2) (half_pos hε), hnlarge] with n hpn hlow hn
  have hnreal : 0 < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hloglower : -(ε / 2) * (n : ℝ) ≤ Real.log (p n) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlow
  have hratio_lower : -(ε / 2) ≤ Real.log (p n) / (n : ℝ) :=
    (le_div_iff₀ hnreal).mpr hloglower
  have hratio_upper : Real.log (p n) / (n : ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hpn.1.le hpn.2) (Nat.cast_nonneg n)
  rw [Real.dist_eq, sub_zero]
  apply abs_lt.mpr
  constructor <;> linarith

/-- Conversely a positive probability whose logarithm is sublinear is eventually
larger than each fixed exponentially decaying function along the same filter. -/
theorem eventually_exp_lower_of_log_div_zero {l : Filter ℕ} (hl : l ≤ atTop)
    {p : ℕ → ℝ} (hp : ∀ᶠ n in l, 0 < p n)
    (hlog : Tendsto (fun n => Real.log (p n) / (n : ℝ)) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ (n : ℕ) in l, Real.exp (-ε * (n : ℝ)) ≤ p n := by
  have hnlarge : ∀ᶠ (n : ℕ) in l, 1 ≤ n :=
    (eventually_ge_atTop 1).filter_mono hl
  have hratio : ∀ᶠ (n : ℕ) in l, -ε < Real.log (p n) / (n : ℝ) :=
    hlog.eventually (lt_mem_nhds (by linarith : -ε < (0 : ℝ)))
  filter_upwards [hp, hnlarge, hratio] with n hpn hn hr
  have hnreal : 0 < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hloglower : -ε * (n : ℝ) ≤ Real.log (p n) :=
    ((lt_div_iff₀ hnreal).mp hr).le
  calc
    Real.exp (-ε * (n : ℝ)) ≤ Real.exp (Real.log (p n)) :=
      Real.exp_le_exp.mpr hloglower
    _ = p n := Real.exp_log hpn

/-- The exponential-lower-bound and logarithmic formulations of subexponential
probability decay are equivalent on positive probabilities at most one. -/
theorem exp_lower_iff_log_div_tendsto_zero {l : Filter ℕ} (hl : l ≤ atTop)
    {p : ℕ → ℝ} (hp : ∀ᶠ n in l, 0 < p n ∧ p n ≤ 1) :
    (∀ ε : ℝ, 0 < ε →
      ∀ᶠ (n : ℕ) in l, Real.exp (-ε * (n : ℝ)) ≤ p n) ↔
      Tendsto (fun n => Real.log (p n) / (n : ℝ)) l (𝓝 0) := by
  constructor
  · exact tendsto_log_div_zero_of_exp_lower hl hp
  · intro hlog ε hε
    exact eventually_exp_lower_of_log_div_zero hl (hp.mono fun _ h => h.1) hlog hε

/-- The nonnegative logarithmic decay rate is also sublinear. -/
theorem tendsto_neg_log_div_zero_of_exp_lower {l : Filter ℕ} (hl : l ≤ atTop)
    {p : ℕ → ℝ} (hp : ∀ᶠ n in l, 0 < p n ∧ p n ≤ 1)
    (hlower : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ (n : ℕ) in l, Real.exp (-ε * (n : ℝ)) ≤ p n) :
    Tendsto (fun n => -Real.log (p n) / (n : ℝ)) l (𝓝 0) := by
  simpa only [neg_div, neg_zero] using (tendsto_log_div_zero_of_exp_lower hl hp hlower).neg

/-- An explicit witness to the notation `p_n = exp(-o(n))`, with a nonnegative
rate on the admissible tail and no assertions away from that filter. -/
theorem exists_nonneg_sublinear_log_rate {l : Filter ℕ} (hl : l ≤ atTop)
    {p : ℕ → ℝ} (hp : ∀ᶠ n in l, 0 < p n ∧ p n ≤ 1)
    (hlower : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ (n : ℕ) in l, Real.exp (-ε * (n : ℝ)) ≤ p n) :
    ∃ r : ℕ → ℝ, (∀ᶠ n in l, 0 ≤ r n) ∧
      Tendsto (fun n => r n / (n : ℝ)) l (𝓝 0) ∧
      (∀ᶠ n in l, p n = Real.exp (-r n)) := by
  refine ⟨fun n => -Real.log (p n), ?_,
    tendsto_neg_log_div_zero_of_exp_lower hl hp hlower, ?_⟩
  · filter_upwards [hp] with n hpn
    exact neg_nonneg.mpr (Real.log_nonpos hpn.1.le hpn.2)
  · filter_upwards [hp] with n hpn
    simp only [neg_neg]
    exact (Real.exp_log hpn.1).symm

end CriticalTrees.Probability
