module

public import CriticalTrees.Probability.IIDConcentration
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-! # Kolmogorov's maximal inequality on finite product spaces -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace CriticalTrees.Probability

/-- Prefix sums of coordinate observables on a finite product. -/
def coordPrefixSum (g : ℕ → ℝ) {m : ℕ} (ω : Fin m → ℕ) (j : ℕ) : ℝ :=
  ∑ i : Fin m, if (i : ℕ) < j then g (ω i) else 0

/-- The first coordinate prefix whose absolute value exceeds `t`. -/
def firstCrossing (g : ℕ → ℝ) {m : ℕ} (t : ℝ) (k : ℕ) : Set (Fin m → ℕ) :=
  {ω | t < |coordPrefixSum g ω k| ∧ ∀ j < k, |coordPrefixSum g ω j| ≤ t}

/-- The maximal absolute-prefix event. -/
def maxPrefixEvent (g : ℕ → ℝ) {m : ℕ} (t : ℝ) : Set (Fin m → ℕ) :=
  {ω | ∃ j : ℕ, j ≤ m ∧ t < |coordPrefixSum g ω j|}

/-- Coordinates before `k`. -/
def coordPrefixIndices {m : ℕ} (k : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i => (i : ℕ) < k

private theorem integrable_of_abs_le {m : ℕ} (μ : PMF ℕ) {q : (Fin m → ℕ) → ℝ}
    {C : ℝ} (hq : ∀ ω, |q ω| ≤ C) :
    Integrable q (Measure.pi fun _ : Fin m => μ.toMeasure) := by
  exact Integrable.of_bound (measurable_of_countable q).aestronglyMeasurable C
    (Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using hq ω)

private theorem abs_coordPrefixSum_le (g : ℕ → ℝ) {m : ℕ} {C : ℝ}
    (hgC : ∀ k, |g k| ≤ C) (hC : 0 ≤ C) (ω : Fin m → ℕ) (j : ℕ) :
    |coordPrefixSum g ω j| ≤ m * C := by
  calc
    |coordPrefixSum g ω j| ≤ ∑ i : Fin m, |(if (i : ℕ) < j then g (ω i) else 0)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin m, C := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs
      · exact hgC _
      · simpa using hC
    _ = m * C := by simp

private theorem coord_prefix_sum_eq_sum (g : ℕ → ℝ) {m : ℕ} (ω : Fin m → ℕ) (j : ℕ) :
    coordPrefixSum g ω j = ∑ i ∈ coordPrefixIndices (m := m) j, g (ω i) := by
  rw [coordPrefixSum, coordPrefixIndices, Finset.sum_filter]

private theorem coord_prefix_add_remainder (g : ℕ → ℝ) {m : ℕ} (ω : Fin m → ℕ) (k : ℕ) :
    coordPrefixSum g ω m = coordPrefixSum g ω k +
      ∑ i ∈ (coordPrefixIndices (m := m) k)ᶜ, g (ω i) := by
  rw [coord_prefix_sum_eq_sum, coord_prefix_sum_eq_sum]
  have hSm : coordPrefixIndices (m := m) m = Finset.univ := by
    ext i
    simp [coordPrefixIndices, Fin.is_lt]
  rw [hSm]
  exact (Finset.sum_add_sum_compl (coordPrefixIndices (m := m) k) fun i => g (ω i)).symm

private theorem integral_coord (μ : PMF ℕ) (q : ℕ → ℝ) {m : ℕ} (i : Fin m) :
    (∫ ω : Fin m → ℕ, q (ω i) ∂(Measure.pi fun _ : Fin m => μ.toMeasure)) =
      ∫ k, q k ∂μ.toMeasure := by
  have hpres := measurePreserving_eval (fun _ : Fin m => μ.toMeasure) i
  calc
    (∫ ω : Fin m → ℕ, q (ω i) ∂(Measure.pi fun _ : Fin m => μ.toMeasure)) =
        ∫ k, q k ∂((Measure.pi fun _ : Fin m => μ.toMeasure).map (Function.eval i)) := by
      rw [integral_map hpres.measurable.aemeasurable
        (measurable_of_countable q).aestronglyMeasurable]
    _ = _ := by rw [hpres.map_eq]

private theorem integral_coord_sum_zero (μ : PMF ℕ) (g : ℕ → ℝ) {m : ℕ}
    (hg0 : ∫ k, g k ∂μ.toMeasure = 0) (s : Finset (Fin m))
    (hgC : ∃ C, ∀ k, |g k| ≤ C) :
    (∫ ω : Fin m → ℕ, (∑ i ∈ s, g (ω i)) ∂(Measure.pi fun _ : Fin m => μ.toMeasure)) = 0 := by
  obtain ⟨C, hgC⟩ := hgC
  have hYi (i : Fin m) : Integrable (fun ω : Fin m → ℕ => g (ω i))
      (Measure.pi fun _ : Fin m => μ.toMeasure) :=
    integrable_of_abs_le μ (fun ω => hgC (ω i))
  rw [integral_finsetSum _ (fun i _ => hYi i)]
  apply Finset.sum_eq_zero
  intro i _
  rw [integral_coord, hg0]

private theorem integral_coordPrefixSum_sq (μ : PMF ℕ) (g : ℕ → ℝ) {m : ℕ}
    (hg0 : ∫ k, g k ∂μ.toMeasure = 0) {C : ℝ} (hgC : ∀ k, |g k| ≤ C) :
    (∫ ω : Fin m → ℕ, (coordPrefixSum g ω m) ^ 2 ∂(Measure.pi fun _ : Fin m => μ.toMeasure)) =
      (m : ℝ) * ∫ k, g k ^ 2 ∂μ.toMeasure := by
  let P := Measure.pi fun _ : Fin m => μ.toMeasure
  let Y : Fin m → (Fin m → ℕ) → ℝ := fun i ω => g (ω i)
  have hC : 0 ≤ C := (abs_nonneg (g 0)).trans (hgC 0)
  have hYi (i : Fin m) : Integrable (Y i) P := integrable_of_abs_le μ (fun ω => hgC (ω i))
  have hpair (i j : Fin m) : Integrable (fun ω => Y i ω * Y j ω) P := by
    apply integrable_of_abs_le μ (C := C ^ 2)
    intro ω
    rw [abs_mul]
    exact (mul_le_mul (hgC _) (hgC _) (abs_nonneg _) hC).trans_eq (pow_two C).symm
  have hcoordIndep : iIndepFun Y P := iIndepFun_pi (fun _ => (measurable_of_countable g).aemeasurable)
  have hpair_mean (i j : Fin m) (hij : i ≠ j) :
      (∫ ω, Y i ω * Y j ω ∂P) = 0 := by
    rw [(hcoordIndep.indepFun hij).integral_fun_mul_eq_mul_integral
      (measurable_of_countable _).aestronglyMeasurable (measurable_of_countable _).aestronglyMeasurable,
      integral_coord, integral_coord, hg0]
    simp
  have hsq (i : Fin m) : (∫ ω, Y i ω * Y i ω ∂P) = ∫ k, g k ^ 2 ∂μ.toMeasure := by
    change (∫ ω, g (ω i) * g (ω i) ∂(Measure.pi fun _ : Fin m => μ.toMeasure)) = _
    convert integral_coord μ (fun k => g k ^ 2) i using 1; simp only [pow_two]
  change (∫ ω, coordPrefixSum g ω m ^ 2 ∂P) = _
  simp_rw [coordPrefixSum, show ∀ ω : Fin m → ℕ,
    (∑ i : Fin m, if (i : ℕ) < m then g (ω i) else 0) = ∑ i : Fin m, Y i ω from
      fun ω => by simp [Y, Fin.is_lt]]
  have hpow : (fun ω : Fin m → ℕ => (∑ i, Y i ω) ^ 2) =
      (fun ω => (∑ i, Y i ω) * (∑ i, Y i ω)) := by
    funext ω
    rw [pow_two]
  have hprod : (fun ω : Fin m → ℕ => (∑ i, Y i ω) * (∑ i, Y i ω)) =
      (fun ω => ∑ i : Fin m, ∑ j : Fin m, Y i ω * Y j ω) := by
    funext ω
    rw [Finset.sum_mul_sum]
  rw [hpow, hprod]
  simp_rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hpair i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hpair _ _)]
  calc
    (∑ i : Fin m, ∑ j : Fin m, ∫ ω, Y i ω * Y j ω ∂P) =
        ∑ _i : Fin m, ∫ k, g k ^ 2 ∂μ.toMeasure := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · exact hsq i
      · intro j _ hji
        exact hpair_mean i j (Ne.symm hji)
      · simp
    _ = (m : ℝ) * ∫ k, g k ^ 2 ∂μ.toMeasure := by simp

private theorem firstCrossing_pairwise_disjoint (g : ℕ → ℝ) {m : ℕ} (t : ℝ) :
    Set.Pairwise (↑(Finset.range (m + 1)) : Set ℕ)
    (fun k l => Disjoint (firstCrossing g (m := m) t k) (firstCrossing g (m := m) t l)) := by
  intro k _ l _ hkl
  apply Set.disjoint_left.2
  intro ω hk hl
  have hkm := hk
  have hlm := hl
  change t < |coordPrefixSum g ω k| ∧ _ at hkm
  change t < |coordPrefixSum g ω l| ∧ _ at hlm
  rcases lt_or_gt_of_ne hkl with h | h
  · exact (not_lt_of_ge (hlm.2 k h)) hkm.1
  · exact (not_lt_of_ge (hkm.2 l h)) hlm.1

private theorem maxPrefixEvent_eq_iUnion (g : ℕ → ℝ) {m : ℕ} (t : ℝ) :
    maxPrefixEvent g (m := m) t = ⋃ k ∈ Finset.range (m + 1), firstCrossing g (m := m) t k := by
  ext ω
  constructor
  · intro h
    let hex : ∃ j, j ≤ m ∧ t < |coordPrefixSum g ω j| := h
    let k := Nat.find hex
    have hk := Nat.find_spec hex
    apply Set.mem_iUnion₂.mpr
    have hk1 : k ≤ m := by dsimp only [k]; exact hk.1
    refine ⟨k, by simp only [Finset.mem_range, Nat.lt_succ_iff, hk1], hk.2, ?_⟩
    intro i hi
    apply le_of_not_gt
    intro hci
    exact Nat.find_min hex hi ⟨by omega, hci⟩
  · intro h
    obtain ⟨k, hk, hcross, hprev⟩ := Set.mem_iUnion₂.mp h
    exact ⟨k, by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk, hcross⟩

private theorem integral_firstCrossing_remainder_mul (μ : PMF ℕ) (g : ℕ → ℝ)
    {m : ℕ} (hg0 : ∫ k, g k ∂μ.toMeasure = 0) {C : ℝ}
    (hgC : ∀ k, |g k| ≤ C) (t : ℝ) (k : ℕ) :
    (∫ ω : Fin m → ℕ,
      ((firstCrossing g (m := m) t k).indicator (coordPrefixSum g · k) ω) *
        (∑ i ∈ (coordPrefixIndices (m := m) k)ᶜ, g (ω i))
      ∂(Measure.pi fun _ : Fin m => μ.toMeasure)) =
      (∫ ω : Fin m → ℕ,
        (firstCrossing g (m := m) t k).indicator (coordPrefixSum g · k) ω
        ∂(Measure.pi fun _ : Fin m => μ.toMeasure)) * 0 := by
  let P := Measure.pi fun _ : Fin m => μ.toMeasure
  let S := coordPrefixIndices (m := m) k
  let prefixS : (S → ℕ) → ℕ → ℝ := fun u j =>
    ∑ i : S, if (i : ℕ) < j then g (u i) else 0
  let AS : Set (S → ℕ) := {u |
    t < |prefixS u k| ∧ ∀ j < k, |prefixS u j| ≤ t}
  let fS : (S → ℕ) → ℝ := AS.indicator (prefixS · k)
  let fR : ((Sᶜ : Finset (Fin m)) → ℕ) → ℝ := fun u => ∑ i : (Sᶜ : Finset (Fin m)), g (u i)
  let F : (Fin m → ℕ) → ℝ :=
    (firstCrossing g (m := m) t k).indicator (coordPrefixSum g · k)
  let R : (Fin m → ℕ) → ℝ := fun ω => ∑ i ∈ Sᶜ, g (ω i)
  have hprefix (ω : Fin m → ℕ) (j : ℕ) (hj : j ≤ k) :
      prefixS (fun i : S => ω i) j = coordPrefixSum g ω j := by
    calc
      prefixS (fun i : S => ω i) j =
          ∑ i ∈ S, if (i : ℕ) < j then g (ω i) else 0 := by
        change (∑ i : S, if (i : ℕ) < j then g (ω i) else 0) = _
        rw [Finset.univ_eq_attach]
        exact Finset.sum_attach S (fun i => if (i : ℕ) < j then g (ω i) else 0)
      _ = coordPrefixSum g ω j := by
        dsimp only [S, coordPrefixIndices]
        rw [coordPrefixSum, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hik : (i : ℕ) < k
        · by_cases hij : (i : ℕ) < j
          · simp [hik, hij]
          · simp [hik, hij]
        · by_cases hij : (i : ℕ) < j
          · omega
          · simp [hik, hij]
  have hA (ω : Fin m → ℕ) : (fun i : S => ω i) ∈ AS ↔
      ω ∈ firstCrossing g (m := m) t k := by
    change (t < |prefixS (fun i : S => ω i) k| ∧
      ∀ j < k, |prefixS (fun i : S => ω i) j| ≤ t) ↔
        (t < |coordPrefixSum g ω k| ∧ ∀ j < k, |coordPrefixSum g ω j| ≤ t)
    rw [hprefix ω k le_rfl]
    constructor <;> rintro ⟨hc, hp⟩ <;> refine ⟨hc, ?_⟩
    · intro j hj
      rw [← hprefix ω j (by omega)]
      exact hp j hj
    · intro j hj
      rw [hprefix ω j (by omega)]
      exact hp j hj
  have hF : (fS ∘ (fun ω : Fin m → ℕ => fun i : S => ω i)) = F := by
    funext ω
    dsimp only [fS, F, Function.comp_apply]
    by_cases h : ω ∈ firstCrossing g (m := m) t k
    · have hs : (fun i : S => ω i) ∈ AS := (hA ω).2 h
      rw [Set.indicator_of_mem h, Set.indicator_of_mem hs, hprefix ω k le_rfl]
    · have hs : (fun i : S => ω i) ∉ AS := fun hs => h ((hA ω).1 hs)
      simp [Set.indicator, h, hs]
  have hR : (fR ∘ (fun ω : Fin m → ℕ => fun i : (Sᶜ : Finset (Fin m)) => ω i)) = R := by
    funext ω
    dsimp only [fR, R, Function.comp_apply]
    rw [Finset.univ_eq_attach]
    exact Finset.sum_attach Sᶜ (fun i => g (ω i))
  have hc : iIndepFun (fun i (ω : Fin m → ℕ) => ω i) P :=
    iIndepFun_pi (fun _ => Measurable.aemeasurable measurable_id)
  have hblocks := hc.indepFun_finset S Sᶜ disjoint_compl_right
    (fun _ => measurable_of_countable _)
  have hInd : IndepFun F R P := by
    have h := hblocks.comp (measurable_of_countable fS) (measurable_of_countable fR)
    rwa [hF, hR] at h
  have hmean : (∫ ω, R ω ∂P) = 0 := by
    dsimp only [R, P, S]
    exact integral_coord_sum_zero μ g hg0 _ ⟨C, hgC⟩
  change (∫ ω, F ω * R ω ∂P) = (∫ ω, F ω ∂P) * 0
  rw [hInd.integral_fun_mul_eq_mul_integral
    (measurable_of_countable F).aestronglyMeasurable (measurable_of_countable R).aestronglyMeasurable,
    hmean]

private theorem sq_measureReal_firstCrossing_le (μ : PMF ℕ) (g : ℕ → ℝ) {m : ℕ}
    (hg0 : ∫ k, g k ∂μ.toMeasure = 0) {C : ℝ} (hgC : ∀ k, |g k| ≤ C)
    {t : ℝ} (ht : 0 < t) (k : ℕ) :
    t ^ 2 * ((Measure.pi fun _ : Fin m => μ.toMeasure).real (firstCrossing g (m := m) t k)) ≤
      ∫ ω in firstCrossing g (m := m) t k, (coordPrefixSum g ω m) ^ 2
        ∂(Measure.pi fun _ : Fin m => μ.toMeasure) := by
  let P := Measure.pi fun _ : Fin m => μ.toMeasure
  let A := firstCrossing g (m := m) t k
  let R : (Fin m → ℕ) → ℝ := fun ω => ∑ i ∈ (coordPrefixIndices (m := m) k)ᶜ, g (ω i)
  let F : (Fin m → ℕ) → ℝ := A.indicator (coordPrefixSum g · k)
  have hC : 0 ≤ C := (abs_nonneg (g 0)).trans (hgC 0)
  have hT (j : ℕ) (ω : Fin m → ℕ) : |coordPrefixSum g ω j| ≤ m * C :=
    abs_coordPrefixSum_le g hgC hC ω j
  have hdecomp (ω : Fin m → ℕ) : coordPrefixSum g ω m = coordPrefixSum g ω k + R ω := by
    exact coord_prefix_add_remainder g ω k
  have hRabs (ω : Fin m → ℕ) : |R ω| ≤ 2 * (m * C) := by
    have hR : R ω = coordPrefixSum g ω m - coordPrefixSum g ω k := by
      have := hdecomp ω
      linarith
    rw [hR]
    calc
      |coordPrefixSum g ω m - coordPrefixSum g ω k| ≤
          |coordPrefixSum g ω m| + |coordPrefixSum g ω k| := abs_sub _ _
      _ ≤ m * C + m * C := add_le_add (hT m ω) (hT k ω)
      _ = 2 * (m * C) := by ring
  have hFabs (ω : Fin m → ℕ) : |F ω| ≤ m * C := by
    by_cases hω : ω ∈ A
    · simpa only [F, Set.indicator_of_mem hω, Real.norm_eq_abs] using hT k ω
    · simp [F, Set.indicator_of_notMem hω, mul_nonneg (Nat.cast_nonneg m) hC]
  have hTint (j : ℕ) : Integrable (fun ω : Fin m → ℕ => (coordPrefixSum g ω j) ^ 2) P := by
    apply integrable_of_abs_le μ (C := (m * C) ^ 2)
    intro ω
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hT j ω) 2
  have hRint : Integrable (fun ω : Fin m → ℕ => R ω ^ 2) P := by
    apply integrable_of_abs_le μ (C := (2 * (m * C)) ^ 2)
    intro ω
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hRabs ω) 2
  have hFint : Integrable F P := integrable_of_abs_le μ hFabs
  have hFRint : Integrable (fun ω : Fin m → ℕ => F ω * R ω) P := by
    apply integrable_of_abs_le μ (C := (m * C) * (2 * (m * C)))
    intro ω
    rw [abs_mul]
    exact mul_le_mul (hFabs ω) (hRabs ω) (abs_nonneg _)
      (mul_nonneg (Nat.cast_nonneg m) hC)
  have hcross : (∫ ω, F ω * R ω ∂P) = 0 := by
    dsimp only [F, R, A, P]
    rw [integral_firstCrossing_remainder_mul μ g hg0 hgC t k]
    simp
  have hcrossSet : (∫ ω in A, F ω * R ω ∂P) = 0 := by
    calc
      (∫ ω in A, F ω * R ω ∂P) =
          ∫ ω, A.indicator (fun ω => F ω * R ω) ω ∂P :=
        (integral_indicator (Set.to_countable A).measurableSet).symm
      _ = ∫ ω, F ω * R ω ∂P := by
        apply integral_congr_ae
        filter_upwards with ω
        by_cases hω : ω ∈ A
        · simp [Set.indicator, hω, F]
        · simp [Set.indicator, hω, F]
      _ = 0 := hcross
  have hpoint : ∀ ω ∈ A, t ^ 2 ≤ (coordPrefixSum g ω k) ^ 2 := by
    intro ω hω
    have hc : t < |coordPrefixSum g ω k| := hω.1
    have hs := sq_abs (coordPrefixSum g ω k)
    nlinarith
  have hcst : t ^ 2 * P.real A = ∫ _ω in A, t ^ 2 ∂P := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hbase : t ^ 2 * P.real A ≤ ∫ ω in A, (coordPrefixSum g ω k) ^ 2 ∂P := by
    rw [hcst]
    apply integral_mono_ae (integrable_const _).integrableOn (hTint k).integrableOn
    filter_upwards [ae_restrict_mem (Set.to_countable A).measurableSet] with ω hω
    exact hpoint ω hω
  have hLeft : IntegrableOn
      (fun ω : Fin m → ℕ => (coordPrefixSum g ω k) ^ 2 + 2 * (F ω * R ω)) A P :=
    ((hTint k).add (hFRint.const_mul 2)).integrableOn
  have h1 : (∫ ω in A,
      ((coordPrefixSum g ω k) ^ 2 + 2 * (F ω * R ω)) + R ω ^ 2 ∂P) =
      (∫ ω in A, (coordPrefixSum g ω k) ^ 2 + 2 * (F ω * R ω) ∂P) +
        ∫ ω in A, R ω ^ 2 ∂P :=
    integral_add hLeft hRint.integrableOn
  have h2 : (∫ ω in A, (coordPrefixSum g ω k) ^ 2 + 2 * (F ω * R ω) ∂P) =
      (∫ ω in A, (coordPrefixSum g ω k) ^ 2 ∂P) + ∫ ω in A, 2 * (F ω * R ω) ∂P :=
    integral_add (hTint k).integrableOn (hFRint.const_mul 2).integrableOn
  have h3 : (∫ ω in A, 2 * (F ω * R ω) ∂P) = 2 * ∫ ω in A, F ω * R ω ∂P :=
    integral_const_mul _ _
  have htotal : (∫ ω in A, (coordPrefixSum g ω m) ^ 2 ∂P) =
      (∫ ω in A, (coordPrefixSum g ω k) ^ 2 ∂P) +
        2 * (∫ ω in A, F ω * R ω ∂P) + ∫ ω in A, R ω ^ 2 ∂P := by
    calc
      (∫ ω in A, (coordPrefixSum g ω m) ^ 2 ∂P) =
          ∫ ω in A, ((coordPrefixSum g ω k) ^ 2 + 2 * (F ω * R ω) + R ω ^ 2) ∂P := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (Set.to_countable A).measurableSet] with ω hω
        simp only [F, Set.indicator_of_mem hω]
        rw [hdecomp ω]
        ring
      _ = _ := by rw [h1, h2, h3]
  change t ^ 2 * P.real A ≤ ∫ ω in A, (coordPrefixSum g ω m) ^ 2 ∂P
  rw [htotal, hcrossSet]
  have hRnonneg : 0 ≤ ∫ ω in A, R ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  linarith

/-- Kolmogorov's maximal inequality for centered, bounded iid coordinate
observables on a finite product. -/
theorem kolmogorov_maximal_iid (μ : PMF ℕ) (g : ℕ → ℝ) {m : ℕ}
    (hg0 : ∫ k, g k ∂μ.toMeasure = 0) {C : ℝ} (hgC : ∀ k, |g k| ≤ C)
    {t : ℝ} (ht : 0 < t) :
    ((Measure.pi fun _ : Fin m => μ.toMeasure).real (maxPrefixEvent g (m := m) t)) ≤
      (m : ℝ) * (∫ k, g k ^ 2 ∂μ.toMeasure) / t ^ 2 := by
  let P := Measure.pi fun _ : Fin m => μ.toMeasure
  let A : ℕ → Set (Fin m → ℕ) := firstCrossing g t
  let Tm : (Fin m → ℕ) → ℝ := fun ω => (coordPrefixSum g ω m) ^ 2
  have hC : 0 ≤ C := (abs_nonneg (g 0)).trans (hgC 0)
  have hdisj : Set.Pairwise (↑(Finset.range (m + 1)) : Set ℕ)
      (fun k l => Disjoint (A k) (A l)) := firstCrossing_pairwise_disjoint g t
  have hmeas (k : ℕ) : MeasurableSet (A k) := (Set.to_countable _).measurableSet
  have hTm : Integrable Tm P := by
    apply integrable_of_abs_le μ (C := (m * C) ^ 2)
    intro ω
    change |(coordPrefixSum g ω m) ^ 2| ≤ (m * C) ^ 2
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_coordPrefixSum_le g hgC hC ω m) 2
  have hprob : P.real (maxPrefixEvent g (m := m) t) = ∑ k ∈ Finset.range (m + 1), P.real (A k) := by
    rw [maxPrefixEvent_eq_iUnion]
    exact measureReal_biUnion_finset hdisj (fun k _ => hmeas k)
  have hpartition : (∫ ω in maxPrefixEvent g (m := m) t, Tm ω ∂P) =
      ∑ k ∈ Finset.range (m + 1), ∫ ω in A k, Tm ω ∂P := by
    rw [maxPrefixEvent_eq_iUnion]
    exact integral_biUnion_finset (Finset.range (m + 1))
      (fun k _ => hmeas k) hdisj (fun k _ => hTm.integrableOn)
  have hmain : t ^ 2 * P.real (maxPrefixEvent g (m := m) t) ≤
      (m : ℝ) * ∫ k, g k ^ 2 ∂μ.toMeasure := by
    calc
      t ^ 2 * P.real (maxPrefixEvent g (m := m) t) =
          ∑ k ∈ Finset.range (m + 1), t ^ 2 * P.real (A k) := by rw [hprob, Finset.mul_sum]
      _ ≤ ∑ k ∈ Finset.range (m + 1), ∫ ω in A k, Tm ω ∂P := by
        apply Finset.sum_le_sum
        intro k _
        exact sq_measureReal_firstCrossing_le μ g hg0 hgC ht k
      _ = ∫ ω in maxPrefixEvent g (m := m) t, Tm ω ∂P := hpartition.symm
      _ ≤ ∫ ω, Tm ω ∂P := setIntegral_le_integral hTm (Eventually.of_forall fun ω => sq_nonneg _)
      _ = (m : ℝ) * ∫ k, g k ^ 2 ∂μ.toMeasure := by
        dsimp only [Tm, P]
        exact integral_coordPrefixSum_sq μ g hg0 hgC
  apply (le_div_iff₀ (sq_pos_of_pos ht)).2
  simpa only [mul_comm] using hmain

end CriticalTrees.Probability
