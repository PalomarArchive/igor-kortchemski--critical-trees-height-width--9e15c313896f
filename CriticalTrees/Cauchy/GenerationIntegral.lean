module

public import CriticalTrees.Cauchy.IntegralScale
public import CriticalTrees.Cauchy.SurvivalEstimate
import Mathlib.Tactic

/-! # Strict residual-integral bounds over each actual generation step -/

@[expose] public section

namespace CriticalTrees.Cauchy

/-- A non-unary critical law has strictly decreasing positive survival. -/
theorem survival_succ_lt (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1) (n : ℕ) :
    survival μ (n + 1) < survival μ n := by
  have hq := survival_pos μ hm n
  have ht := ell_pos μ hm hne hq (survival_le_one μ n)
  rw [survival_succ]
  nlinarith

/-- Strict endpoint rectangles bound the integral over one generation step.
The survival recurrence makes the lower rectangle exactly one. -/
theorem generationIntegral_bounds (μ : PMF ℕ) (hm : Law.IsCritical μ)
    (hne : μ 1 ≠ 1) (n : ℕ) :
    1 < (∫ x in survival μ (n + 1)..survival μ n, 1 / (x * ell μ x)) ∧
    (∫ x in survival μ (n + 1)..survival μ n, 1 / (x * ell μ x)) <
      (1 / (1 - ell μ (survival μ n))) *
        (ell μ (survival μ n) / ell μ (survival μ (n + 1))) := by
  let p := survival μ (n + 1)
  let q := survival μ n
  let t := ell μ q
  let u := ell μ p
  let r : ℝ → ℝ := fun x => 1 / (x * ell μ x)
  have hp : 0 < p := survival_pos μ hm (n + 1)
  have hq : 0 < q := survival_pos μ hm n
  have hpone : p ≤ 1 := survival_le_one μ (n + 1)
  have hqone : q ≤ 1 := survival_le_one μ n
  have hpq : p < q := survival_succ_lt μ hm hne n
  have ht : 0 < t := ell_pos μ hm hne hq hqone
  have hu : 0 < u := ell_pos μ hm hne hp hpone
  have htone : 0 < 1 - t := by
    have hle := ell_le_zero_atom μ hm hq.le hqone
    have hlt := zero_atom_lt_one μ hm
    change t ≤ (μ 0).toReal at hle
    linarith
  have hrec : p = q * (1 - t) := survival_succ μ n
  have hgap : q - p = q * t := by rw [hrec]; ring
  have hanti : StrictAntiOn r (Set.Ioc 0 1) := by
    intro x hx y hy hxy
    exact one_div_lt_one_div_of_lt
      (mul_pos hx.1 (ell_pos μ hm hne hx.1 hx.2))
      (strictMonoOn_mul_ell μ hm hne hx hy hxy)
  have hcont : ContinuousOn r (Set.Icc p q) :=
    (continuousOn_inverse_residual μ hm hne).mono fun x hx =>
      ⟨hp.trans_le hx.1, hx.2.trans hqone⟩
  have hlower : (∫ _ in p..q, r q) < ∫ x in p..q, r x := by
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hpq continuousOn_const hcont
    · intro x hx
      exact hanti.antitoneOn ⟨hp.trans hx.1, hx.2.trans hqone⟩ ⟨hq, hqone⟩ hx.2
    · exact ⟨p, ⟨le_rfl, hpq.le⟩, hanti ⟨hp, hpone⟩ ⟨hq, hqone⟩ hpq⟩
  have hupper : (∫ x in p..q, r x) < ∫ _ in p..q, r p := by
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hpq hcont continuousOn_const
    · intro x hx
      exact hanti.antitoneOn ⟨hp, hpone⟩ ⟨hp.trans hx.1, hx.2.trans hqone⟩ hx.1.le
    · exact ⟨q, ⟨hpq.le, le_rfl⟩, hanti ⟨hp, hpone⟩ ⟨hq, hqone⟩ hpq⟩
  have hlower_eq : (∫ _ in p..q, r q) = 1 := by
    rw [intervalIntegral.integral_const]
    change (q - p) * (1 / (q * t)) = 1
    rw [hgap]
    field_simp [ne_of_gt hq, ne_of_gt ht]
  have hupper_eq : (∫ _ in p..q, r p) = (1 / (1 - t)) * (t / u) := by
    rw [intervalIntegral.integral_const]
    change (q - p) * (1 / (p * u)) = (1 / (1 - t)) * (t / u)
    rw [hgap, hrec]
    field_simp [ne_of_gt hq, ne_of_gt htone, ne_of_gt hu]
  change 1 < (∫ x in p..q, r x) ∧
    (∫ x in p..q, r x) < (1 / (1 - t)) * (t / u)
  exact ⟨hlower_eq ▸ hlower, hupper_eq ▸ hupper⟩

/-- Exact telescoping identity, using actual interval integrability. -/
theorem survivalScale_survival_succ (μ : PMF ℕ) (hm : Law.IsCritical μ)
    (hne : μ 1 ≠ 1) (n : ℕ) :
    survivalScale μ (survival μ (n + 1)) =
      (∫ x in survival μ (n + 1)..survival μ n, 1 / (x * ell μ x)) +
        survivalScale μ (survival μ n) := by
  exact (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_inverse_residual μ hm hne
      ⟨survival_pos μ hm (n + 1), survival_le_one μ (n + 1)⟩
      ⟨survival_pos μ hm n, survival_le_one μ n⟩)
    (intervalIntegrable_inverse_residual μ hm hne
      ⟨survival_pos μ hm n, survival_le_one μ n⟩ ⟨zero_lt_one, le_rfl⟩)).symm

/-- The lower source bound is strict after at least one generation. -/
theorem nat_lt_survivalScale_survival (μ : PMF ℕ) (hm : Law.IsCritical μ)
    (hne : μ 1 ≠ 1) (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) < survivalScale μ (survival μ n) := by
  have hweak : ∀ k : ℕ, (k : ℝ) ≤ survivalScale μ (survival μ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [survivalScale_survival_succ μ hm hne]
      have hstep := (generationIntegral_bounds μ hm hne k).1
      push_cast
      linarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [survivalScale_survival_succ μ hm hne]
  have hstep := (generationIntegral_bounds μ hm hne k).1
  have hprev := hweak k
  push_cast
  linarith

/-- The upper rectangle and the proved survival ratio bound give a finite-sum
correction; the zero-index equality is used only in the induction base. -/
theorem survivalScale_survival_lt_sum (μ : PMF ℕ) (hm : Law.IsCritical μ)
    (hne : μ 1 ≠ 1) (n : ℕ) (hn : 1 ≤ n) :
    survivalScale μ (survival μ n) < (n : ℝ) +
      (2 / (1 - (μ 0).toReal) ^ 2) * ∑ i ∈ Finset.range n, ell μ (survival μ i) := by
  let C := 2 / (1 - (μ 0).toReal) ^ 2
  have hstep (k : ℕ) :
      (∫ x in survival μ (k + 1)..survival μ k, 1 / (x * ell μ x)) <
        1 + C * ell μ (survival μ k) :=
    (generationIntegral_bounds μ hm hne k).2.trans_le (survival_ratio_bound μ hm hne k)
  have hweak : ∀ k : ℕ, survivalScale μ (survival μ k) ≤ (k : ℝ) +
      C * ∑ i ∈ Finset.range k, ell μ (survival μ i) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [survivalScale_survival_succ μ hm hne, Finset.sum_range_succ]
      have h := hstep k
      push_cast
      nlinarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [survivalScale_survival_succ μ hm hne, Finset.sum_range_succ]
  have h := hstep k
  have hprev := hweak k
  change _ < ((k + 1 : ℕ) : ℝ) + C * _
  push_cast
  nlinarith

end CriticalTrees.Cauchy
