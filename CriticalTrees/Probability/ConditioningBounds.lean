module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Tactic.Ring

/-!
# Exponential estimates after conditioning

These helper lemmas isolate the probability algebra in `cauchy_revision.tex`,
lines 1024–1055 and the conditional bridge-maximum argument. They do not identify
any event with a Bienaymé-tree statistic, and do not assert the paper's
subexponential lower estimate for the conditioning event.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace CriticalTrees.Probability

/-- A pointwise exponential denominator lower bound preserves the difference
of the numerator and denominator decay rates. -/
theorem div_le_exp_sub {a b c d x : ℝ}
    (ha : a ≤ Real.exp (-c * x)) (hb : Real.exp (-d * x) ≤ b) :
    a / b ≤ Real.exp (-(c - d) * x) := by
  have hbpos : 0 < b := lt_of_lt_of_le (Real.exp_pos _) hb
  apply (div_le_iff₀ hbpos).2
  calc
    a ≤ Real.exp (-c * x) := ha
    _ = Real.exp (-(c - d) * x) * Real.exp (-d * x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (-(c - d) * x) * b :=
      mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le

/-- Exponential rarity survives a subexponentially small positive denominator.
The denominator hypothesis implies its eventual strict positivity. The filter
may restrict to admissible sizes; no assumption is made at inadmissible sizes. -/
theorem eventually_div_le_exp_half {l : Filter ℕ} {a b : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (ha : ∀ᶠ n in l, a n ≤ Real.exp (-c * (n : ℝ)))
    (hb : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ (n : ℕ) in l, Real.exp (-ε * (n : ℝ)) ≤ b n) :
    ∀ᶠ n in l, a n / b n ≤ Real.exp (-(c / 2) * (n : ℝ)) := by
  filter_upwards [ha, hb (c / 2) (half_pos hc)] with n han hbn
  have heq : c - c / 2 = c / 2 := by ring
  simpa only [heq] using div_le_exp_sub han hbn

/-- A nonnegative exponentially rare numerator divided by a subexponential
positive denominator tends to zero along any filter refining `atTop`, including
an admissible-size filter. All bounds need only hold along that filter. -/
theorem tendsto_div_zero_of_exp_subexponential {l : Filter ℕ} (hl : l ≤ atTop)
    {a b : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (ha0 : ∀ᶠ n in l, 0 ≤ a n)
    (ha : ∀ᶠ n in l, a n ≤ Real.exp (-c * (n : ℝ)))
    (hb : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ (n : ℕ) in l, Real.exp (-ε * (n : ℝ)) ≤ b n) :
    Tendsto (fun n => a n / b n) l (𝓝 0) := by
  have hnonneg : ∀ᶠ n in l, 0 ≤ a n / b n := by
    filter_upwards [ha0, hb (c / 2) (half_pos hc)] with n han hbn
    exact div_nonneg han (le_trans (Real.exp_pos _).le hbn)
  have hlinear : Tendsto (fun n : ℕ => (c / 2) * (n : ℝ)) l atTop :=
    Tendsto.const_mul_atTop (half_pos hc)
      ((tendsto_natCast_atTop_atTop (R := ℝ)).mono_left hl)
  have hneg : Tendsto (fun n : ℕ => -((c / 2) * (n : ℝ))) l atBot :=
    tendsto_neg_atTop_atBot.comp hlinear
  have hexp : Tendsto (fun n : ℕ => Real.exp (-(c / 2) * (n : ℝ))) l (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_atBot.comp hneg
  exact squeeze_zero' hnonneg (eventually_div_le_exp_half hc ha hb) hexp

/-- The real mass of a conditional measure equals the usual intersection ratio.
For a genuine conditional probability law the conditioning set must additionally
have positive finite measure; this algebraic identity also includes zero mass. -/
theorem cond_toReal_eq_div {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s t : Set Ω) (hs : MeasurableSet s) :
    ((ProbabilityTheory.cond μ s) t).toReal =
      (μ (s ∩ t)).toReal / (μ s).toReal := by
  rw [ProbabilityTheory.cond_apply hs, ENNReal.toReal_mul, ENNReal.toReal_inv]
  simp only [div_eq_mul_inv, mul_comm]

/-- Dropping the conditioning intersection gives the elementary conditional
upper bound for a finite measure. Positivity is needed when using the
conditional measure as a probability law, rather than for this inequality. -/
theorem cond_toReal_le_div {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (s t : Set Ω) (hs : MeasurableSet s) :
    ((ProbabilityTheory.cond μ s) t).toReal ≤
      (μ t).toReal / (μ s).toReal := by
  rw [cond_toReal_eq_div μ s t hs]
  exact div_le_div_of_nonneg_right
    (ENNReal.toReal_mono (measure_ne_top μ t) (measure_mono Set.inter_subset_right))
    ENNReal.toReal_nonneg

/-- Transfer exponential rarity to actual conditional event probabilities.
The sample spaces may change with `n`, as for finite walks of increasing length.
All hypotheses are restricted to `l`; no estimate is imposed at inadmissible sizes. -/
theorem eventually_cond_toReal_le_exp_half {l : Filter ℕ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (s t : (n : ℕ) → Set (Ω n)) (hs : ∀ n, MeasurableSet (s n))
    {c : ℝ} (hc : 0 < c)
    (ha : ∀ᶠ n in l, (μ n (t n)).toReal ≤ Real.exp (-c * (n : ℝ)))
    (hb : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ (n : ℕ) in l, Real.exp (-ε * (n : ℝ)) ≤ (μ n (s n)).toReal) :
    ∀ᶠ n in l, ((ProbabilityTheory.cond (μ n) (s n)) (t n)).toReal ≤
      Real.exp (-(c / 2) * (n : ℝ)) := by
  have hratio := eventually_div_le_exp_half hc ha hb
  filter_upwards [hratio] with n hn
  exact (cond_toReal_le_div (μ n) (s n) (t n) (hs n)).trans hn

/-- Exponentially rare events remain negligible after conditioning on events
with subexponential positive mass, along any cofinal admissible-size filter. -/
theorem tendsto_cond_toReal_zero_of_exp_subexponential
    {l : Filter ℕ} (hl : l ≤ atTop)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (s t : (n : ℕ) → Set (Ω n)) (hs : ∀ n, MeasurableSet (s n))
    {c : ℝ} (hc : 0 < c)
    (ha : ∀ᶠ n in l, (μ n (t n)).toReal ≤ Real.exp (-c * (n : ℝ)))
    (hb : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ (n : ℕ) in l, Real.exp (-ε * (n : ℝ)) ≤ (μ n (s n)).toReal) :
    Tendsto (fun n => ((ProbabilityTheory.cond (μ n) (s n)) (t n)).toReal)
      l (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
    (Eventually.of_forall fun n => cond_toReal_le_div (μ n) (s n) (t n) (hs n))
  exact tendsto_div_zero_of_exp_subexponential hl hc
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ha hb

end CriticalTrees.Probability
