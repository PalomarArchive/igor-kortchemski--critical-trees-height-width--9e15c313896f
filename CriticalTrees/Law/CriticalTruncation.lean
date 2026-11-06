module

public import CriticalTrees.Law.CriticalSupport
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Finite critical truncations dominated by the original offspring law

Retain the atoms at `1,...,K` and set the zero atom to their excess offspring
mass. The resulting finite subprobability measure has equal total mass and
first moment. Normalizing therefore gives a genuine finite-support critical
PMF. Its lost total mass tends to zero as the cutoff grows.
-/

@[expose] public section

open Filter
open scoped ENNReal Topology

namespace CriticalTrees.Law

private theorem critical_excess_term (μ : PMF ℕ) (j : ℕ) :
    (j : ℝ≥0∞) * μ j + (if j = 0 then μ 0 else 0) =
      μ j + ((j - 1 : ℕ) : ℝ≥0∞) * μ j := by
  cases j with
  | zero => simp
  | succ j => simp [Nat.cast_add, add_mul, add_comm]

/-- Criticality equates the leaf atom to the total excess of higher offspring counts. -/
theorem critical_excess_identity {μ : PMF ℕ} (hm : IsCritical μ) :
    (∑' j : ℕ, ((j - 1 : ℕ) : ℝ≥0∞) * μ j) = μ 0 := by
  have hmean : (∑' j : ℕ, (j : ℝ≥0∞) * μ j) = 1 := hm
  have hsum :
      (∑' j : ℕ, ((j : ℝ≥0∞) * μ j + (if j = 0 then μ 0 else 0))) =
      (∑' j : ℕ, (μ j + ((j - 1 : ℕ) : ℝ≥0∞) * μ j)) :=
    tsum_congr (fun j => critical_excess_term μ j)
  rw [ENNReal.tsum_add, ENNReal.tsum_add, hmean, μ.tsum_coe] at hsum
  have hspike : (∑' j : ℕ, if j = 0 then μ 0 else 0) = μ 0 := by simp
  rw [hspike] at hsum
  exact ((ENNReal.add_right_inj ENNReal.one_ne_top).mp hsum).symm

/-- Shifted excess form convenient for finite truncations. -/
theorem critical_shifted_excess_identity {μ : PMF ℕ} (hm : IsCritical μ) :
    (∑' k : ℕ, (k : ℝ≥0∞) * μ (k + 1)) = μ 0 := by
  have h := critical_excess_identity hm
  rw [tsum_eq_zero_add' ENNReal.summable] at h
  simpa using h

/-- The replacement leaf mass at cutoff `K`. -/
noncomputable def criticalTruncationZero (μ : PMF ℕ) (K : ℕ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range K, (k : ℝ≥0∞) * μ (k + 1)

/-- Unnormalized critical truncation, retaining positive atoms up to `K`. -/
noncomputable def criticalTruncationMass (μ : PMF ℕ) (K j : ℕ) : ℝ≥0∞ :=
  if j = 0 then criticalTruncationZero μ K else if j ≤ K then μ j else 0

/-- Total retained first moment, also the total mass of the truncation. -/
noncomputable def criticalTruncationScale (μ : PMF ℕ) (K : ℕ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range (K + 1), (j : ℝ≥0∞) * μ j

@[simp] theorem criticalTruncationMass_zero (μ : PMF ℕ) (K : ℕ) :
    criticalTruncationMass μ K 0 = criticalTruncationZero μ K := by
  simp [criticalTruncationMass]

theorem criticalTruncationMass_of_pos (μ : PMF ℕ) (K : ℕ) {j : ℕ}
    (hj : 0 < j) (hK : j ≤ K) : criticalTruncationMass μ K j = μ j := by
  rw [criticalTruncationMass, ite_eq_right (Nat.ne_of_gt hj), ite_eq_left hK]

theorem criticalTruncationMass_eq_zero_of_lt (μ : PMF ℕ) (K : ℕ) {j : ℕ}
    (hK : K < j) : criticalTruncationMass μ K j = 0 := by
  have hj : j ≠ 0 := by omega
  rw [criticalTruncationMass, ite_eq_right hj, ite_eq_right (by omega)]

/-- Finite critical truncation never increases the original leaf atom. -/
theorem criticalTruncationZero_le {μ : PMF ℕ} (hm : IsCritical μ) (K : ℕ) :
    criticalTruncationZero μ K ≤ μ 0 := by
  rw [criticalTruncationZero, ← critical_shifted_excess_identity hm]
  exact ENNReal.sum_le_tsum _

/-- The whole unnormalized truncation is pointwise dominated by the original law. -/
theorem criticalTruncationMass_le {μ : PMF ℕ} (hm : IsCritical μ) (K j : ℕ) :
    criticalTruncationMass μ K j ≤ μ j := by
  by_cases hj : j = 0
  · subst j
    rw [criticalTruncationMass_zero]
    exact criticalTruncationZero_le hm K
  · by_cases hK : j ≤ K
    · rw [criticalTruncationMass, ite_eq_right hj, ite_eq_left hK]
    · rw [criticalTruncationMass, ite_eq_right hj, ite_eq_right hK]
      exact bot_le

/-- All nonzero truncation atoms lie in the finite interval `0,...,K`. -/
theorem criticalTruncationMass_finite_support (μ : PMF ℕ) (K : ℕ) :
    (Function.support (criticalTruncationMass μ K)).Finite := by
  apply (Finset.finite_toSet (Finset.range (K + 1))).subset
  intro j hj
  change criticalTruncationMass μ K j ≠ 0 at hj
  apply Finset.mem_range.mpr
  by_contra h
  exact hj (criticalTruncationMass_eq_zero_of_lt μ K (by omega))

private theorem criticalTruncationScale_eq (μ : PMF ℕ) (K : ℕ) :
    criticalTruncationScale μ K = criticalTruncationZero μ K +
      ∑ k ∈ Finset.range K, μ (k + 1) := by
  rw [criticalTruncationScale, Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero]
  simp_rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  rw [Finset.sum_add_distrib]
  rfl

/-- Total mass equals the finite retained first moment, before normalization. -/
theorem tsum_criticalTruncationMass (μ : PMF ℕ) (K : ℕ) :
    (∑' j : ℕ, criticalTruncationMass μ K j) = criticalTruncationScale μ K := by
  rw [tsum_eq_sum (s := Finset.range (K + 1)) (fun j hj =>
    criticalTruncationMass_eq_zero_of_lt μ K (by
      have h : ¬ j < K + 1 := by simpa only [Finset.mem_range] using hj
      omega))]
  rw [Finset.sum_range_succ', criticalTruncationMass_zero]
  have hsum : (∑ k ∈ Finset.range K, criticalTruncationMass μ K (k + 1)) =
      ∑ k ∈ Finset.range K, μ (k + 1) := by
    apply Finset.sum_congr rfl
    intro k hk
    exact criticalTruncationMass_of_pos μ K (by omega) (by
      have h := Finset.mem_range.mp hk
      omega)
  rw [hsum, criticalTruncationScale_eq, add_comm]

/-- The unnormalized first moment equals the same scale as the total mass. -/
theorem tsum_mul_criticalTruncationMass (μ : PMF ℕ) (K : ℕ) :
    (∑' j : ℕ, (j : ℝ≥0∞) * criticalTruncationMass μ K j) =
      criticalTruncationScale μ K := by
  rw [tsum_eq_sum (s := Finset.range (K + 1)) (fun j hj => by
    rw [criticalTruncationMass_eq_zero_of_lt μ K (by
      have h : ¬ j < K + 1 := by simpa only [Finset.mem_range] using hj
      omega), mul_zero])]
  unfold criticalTruncationScale
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hj0 : j = 0
  · simp [hj0]
  · rw [criticalTruncationMass_of_pos μ K (Nat.pos_of_ne_zero hj0) (by
      have h := Finset.mem_range.mp hj
      omega)]

/-- The retained scale lies in `[0,1]` for every critical law. -/
theorem criticalTruncationScale_le_one {μ : PMF ℕ} (hm : IsCritical μ) (K : ℕ) :
    criticalTruncationScale μ K ≤ 1 := by
  change (∑ j ∈ Finset.range (K + 1), (j : ℝ≥0∞) * μ j) ≤ 1
  calc
    _ ≤ ∑' j : ℕ, (j : ℝ≥0∞) * μ j := ENNReal.sum_le_tsum _
    _ = 1 := hm

theorem criticalTruncationScale_ne_top {μ : PMF ℕ} (hm : IsCritical μ) (K : ℕ) :
    criticalTruncationScale μ K ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (criticalTruncationScale_le_one hm K)

/-- Normalize a nonzero finite critical truncation into a genuine offspring PMF. -/
noncomputable def criticalTruncationPMF (μ : PMF ℕ) (hm : IsCritical μ) (K : ℕ)
    (hK : criticalTruncationScale μ K ≠ 0) : PMF ℕ :=
  PMF.normalize (criticalTruncationMass μ K)
    (by rw [tsum_criticalTruncationMass]; exact hK)
    (by rw [tsum_criticalTruncationMass]; exact criticalTruncationScale_ne_top hm K)

theorem criticalTruncationPMF_apply (μ : PMF ℕ) (hm : IsCritical μ) (K j : ℕ)
    (hK : criticalTruncationScale μ K ≠ 0) :
    criticalTruncationPMF μ hm K hK j =
      criticalTruncationMass μ K j * (criticalTruncationScale μ K)⁻¹ := by
  rw [criticalTruncationPMF, PMF.normalize_apply, tsum_criticalTruncationMass]

/-- Scaling the normalized atom back recovers exactly the unnormalized truncation. -/
theorem scale_mul_criticalTruncationPMF (μ : PMF ℕ) (hm : IsCritical μ) (K j : ℕ)
    (hK : criticalTruncationScale μ K ≠ 0) :
    criticalTruncationScale μ K * criticalTruncationPMF μ hm K hK j =
      criticalTruncationMass μ K j := by
  rw [criticalTruncationPMF_apply, mul_comm (criticalTruncationMass μ K j), ← mul_assoc,
    ENNReal.mul_inv_cancel hK (criticalTruncationScale_ne_top hm K), one_mul]

/-- The normalized finite-support law is critical, not merely subcritical. -/
theorem criticalTruncationPMF_isCritical (μ : PMF ℕ) (hm : IsCritical μ) (K : ℕ)
    (hK : criticalTruncationScale μ K ≠ 0) :
    IsCritical (criticalTruncationPMF μ hm K hK) := by
  unfold IsCritical
  simp_rw [criticalTruncationPMF_apply, ← mul_assoc]
  rw [ENNReal.tsum_mul_right, tsum_mul_criticalTruncationMass,
    ENNReal.mul_inv_cancel hK (criticalTruncationScale_ne_top hm K)]

/-- The domination used when comparing independent samples to the original law. -/
theorem scale_mul_criticalTruncationPMF_le (μ : PMF ℕ) (hm : IsCritical μ) (K j : ℕ)
    (hK : criticalTruncationScale μ K ≠ 0) :
    criticalTruncationScale μ K * criticalTruncationPMF μ hm K hK j ≤ μ j := by
  rw [scale_mul_criticalTruncationPMF]
  exact criticalTruncationMass_le hm K j

/-- Normalizing does not enlarge the finite support. -/
theorem criticalTruncationPMF_finite_support (μ : PMF ℕ) (hm : IsCritical μ) (K : ℕ)
    (hK : criticalTruncationScale μ K ≠ 0) :
    (criticalTruncationPMF μ hm K hK).support.Finite := by
  unfold criticalTruncationPMF
  rw [PMF.support_normalize]
  exact criticalTruncationMass_finite_support μ K

/-- On positive indices, the finite critical law retains exactly the original support below `K`. -/
theorem mem_support_criticalTruncationPMF_of_pos (μ : PMF ℕ) (hm : IsCritical μ) (K : ℕ)
    (hK : criticalTruncationScale μ K ≠ 0) {j : ℕ} (hj : 0 < j) :
    j ∈ (criticalTruncationPMF μ hm K hK).support ↔ j ≤ K ∧ μ j ≠ 0 := by
  unfold criticalTruncationPMF
  rw [PMF.mem_support_normalize_iff]
  rw [criticalTruncationMass, ite_eq_right (Nat.ne_of_gt hj)]
  by_cases hbound : j ≤ K <;> simp [hbound]

/-- Finite critical truncations lose asymptotically no mass. -/
theorem tendsto_criticalTruncationScale {μ : PMF ℕ} (hm : IsCritical μ) :
    Tendsto (criticalTruncationScale μ) atTop (𝓝 1) := by
  change Tendsto (fun K : ℕ => ∑ j ∈ Finset.range (K + 1), (j : ℝ≥0∞) * μ j)
    atTop (𝓝 1)
  have hmean : (∑' j : ℕ, (j : ℝ≥0∞) * μ j) = 1 := hm
  simpa only [Function.comp_def, hmean] using
    (ENNReal.tendsto_nat_tsum (fun j : ℕ => (j : ℝ≥0∞) * μ j)).comp
      (tendsto_add_atTop_nat 1)

/-- Any retained positive atom makes the normalizing scale nonzero. -/
theorem criticalTruncationScale_ne_zero_of_atom (μ : PMF ℕ) {K k : ℕ}
    (hk : 0 < k) (hkK : k ≤ K) (hμ : μ k ≠ 0) :
    criticalTruncationScale μ K ≠ 0 := by
  have hcoeff : (k : ℝ≥0∞) ≠ 0 := by simpa using Nat.ne_of_gt hk
  have hterm : (k : ℝ≥0∞) * μ k ≠ 0 := mul_ne_zero hcoeff hμ
  have hle : (k : ℝ≥0∞) * μ k ≤ criticalTruncationScale μ K := by
    unfold criticalTruncationScale
    apply Finset.single_le_sum (f := fun j : ℕ => (j : ℝ≥0∞) * μ j)
      (s := Finset.range (K + 1)) (fun _ _ => bot_le)
    exact Finset.mem_range.mpr (by omega)
  intro hz
  rw [hz] at hle
  exact hterm (le_antisymm hle bot_le)

/-- Retaining a higher offspring atom creates a positive replacement leaf atom. -/
theorem criticalTruncationZero_ne_zero_of_atom (μ : PMF ℕ) {K k : ℕ}
    (hk : 2 ≤ k) (hkK : k ≤ K) (hμ : μ k ≠ 0) :
    criticalTruncationZero μ K ≠ 0 := by
  have hcoeff : ((k - 1 : ℕ) : ℝ≥0∞) ≠ 0 := by
    have hk' : k - 1 ≠ 0 := by omega
    exact Nat.cast_ne_zero.mpr hk'
  have hterm : ((k - 1 : ℕ) : ℝ≥0∞) * μ k ≠ 0 := mul_ne_zero hcoeff hμ
  have hle : ((k - 1 : ℕ) : ℝ≥0∞) * μ k ≤ criticalTruncationZero μ K := by
    have hi : k - 1 ∈ Finset.range K := Finset.mem_range.mpr (by omega)
    have h := Finset.single_le_sum (s := Finset.range K)
      (f := fun j : ℕ => (j : ℝ≥0∞) * μ (j + 1)) (fun j _ => bot_le) hi
    have heq : k - 1 + 1 = k := by omega
    simpa only [heq, criticalTruncationZero] using h
  intro hz
  rw [hz] at hle
  exact hterm (le_antisymm hle bot_le)

/-- The normalized truncation has leaves whenever a higher atom was retained. -/
theorem criticalTruncationPMF_zero_ne_zero (μ : PMF ℕ) (hm : IsCritical μ) {K k : ℕ}
    (hK : criticalTruncationScale μ K ≠ 0) (hk : 2 ≤ k) (hkK : k ≤ K)
    (hμ : μ k ≠ 0) : criticalTruncationPMF μ hm K hK 0 ≠ 0 := by
  intro hzero
  have h := scale_mul_criticalTruncationPMF μ hm K 0 hK
  rw [hzero, mul_zero, criticalTruncationMass_zero] at h
  exact criticalTruncationZero_ne_zero_of_atom μ hk hkK hμ h.symm

/-- Retaining a higher atom excludes the deterministic unary truncation. -/
theorem criticalTruncationPMF_nonunary (μ : PMF ℕ) (hm : IsCritical μ) {K k : ℕ}
    (hK : criticalTruncationScale μ K ≠ 0) (hk : 2 ≤ k) (hkK : k ≤ K)
    (hμ : μ k ≠ 0) : criticalTruncationPMF μ hm K hK 1 ≠ 1 := by
  intro hone
  have hsupport := ((criticalTruncationPMF μ hm K hK).apply_eq_one_iff 1).mp hone
  have hkq : k ∈ (criticalTruncationPMF μ hm K hK).support :=
    (mem_support_criticalTruncationPMF_of_pos μ hm K hK (by omega)).mpr ⟨hkK, hμ⟩
  rw [hsupport] at hkq
  have heq : k = 1 := by simpa using hkq
  omega

/-- The complete support agrees with the original support inside the cutoff,
including zero, once at least one higher atom is retained. -/
theorem support_criticalTruncationPMF_eq (μ : PMF ℕ) (hm : IsCritical μ) {K k : ℕ}
    (hK : criticalTruncationScale μ K ≠ 0) (hk : 2 ≤ k) (hkK : k ≤ K)
    (hμ : μ k ≠ 0) :
    (criticalTruncationPMF μ hm K hK).support = {j | j ≤ K ∧ μ j ≠ 0} := by
  have hzeroq := criticalTruncationPMF_zero_ne_zero μ hm hK hk hkK hμ
  have hzerom : μ 0 ≠ 0 := by
    intro hz
    have hle := criticalTruncationZero_le hm K
    rw [hz] at hle
    exact criticalTruncationZero_ne_zero_of_atom μ hk hkK hμ (le_antisymm hle bot_le)
  ext j
  by_cases hj : j = 0
  · subst j
    simp [PMF.mem_support_iff, hzeroq, hzerom]
  · exact mem_support_criticalTruncationPMF_of_pos μ hm K hK (Nat.pos_of_ne_zero hj)

/-- Every supported truncation value is bounded by its cutoff, without a
nondegeneracy condition. -/
theorem support_criticalTruncationPMF_le (μ : PMF ℕ) (hm : IsCritical μ) (K : ℕ)
    (hK : criticalTruncationScale μ K ≠ 0) {j : ℕ}
    (hj : j ∈ (criticalTruncationPMF μ hm K hK).support) : j ≤ K := by
  unfold criticalTruncationPMF at hj
  rw [PMF.mem_support_normalize_iff] at hj
  by_contra hle
  exact hj (criticalTruncationMass_eq_zero_of_lt μ K (by omega))

/-- Finite cutoff support supplies every finite or infinite `Lp` moment of the
natural offspring value, under its actual PMF measure. -/
theorem criticalTruncationPMF_memLp_natCast (μ : PMF ℕ) (hm : IsCritical μ) (K : ℕ)
    (hK : criticalTruncationScale μ K ≠ 0) (p : ℝ≥0∞) :
    MeasureTheory.MemLp (fun j : ℕ => (j : ℝ)) p
      (criticalTruncationPMF μ hm K hK).toMeasure := by
  let q := criticalTruncationPMF μ hm K hK
  have hae : ∀ᵐ (j : ℕ) ∂q.toMeasure, j ∈ q.support := by
    rw [← q.restrict_toMeasure_support]
    exact MeasureTheory.ae_restrict_mem q.support_countable.measurableSet
  have hbound : ∀ᵐ (j : ℕ) ∂q.toMeasure, ‖(j : ℝ)‖ ≤ (K : ℝ) := by
    apply hae.mono
    intro j hj
    have hk : j ≤ K := support_criticalTruncationPMF_le μ hm K hK hj
    have hreal : (j : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hk
    rw [Real.norm_eq_abs,
      abs_of_nonneg (show (0 : ℝ) ≤ (j : ℝ) from Nat.cast_nonneg j)]
    exact hreal
  exact MeasureTheory.MemLp.of_bound
    (measurable_of_countable (fun j : ℕ => (j : ℝ))).aestronglyMeasurable (K : ℝ) hbound

/-- In particular the finite critical truncation has a genuine second moment. -/
theorem criticalTruncationPMF_memLp_two (μ : PMF ℕ) (hm : IsCritical μ) (K : ℕ)
    (hK : criticalTruncationScale μ K ≠ 0) :
    MeasureTheory.MemLp (fun j : ℕ => (j : ℝ)) 2
      (criticalTruncationPMF μ hm K hK).toMeasure :=
  criticalTruncationPMF_memLp_natCast μ hm K hK 2

end CriticalTrees.Law
