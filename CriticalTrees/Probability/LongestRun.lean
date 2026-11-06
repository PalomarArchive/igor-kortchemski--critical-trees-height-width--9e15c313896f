module

public import CriticalTrees.Probability.BernoulliBlocks
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Basic

import Mathlib.Tactic

/-!
# The Erdős–Rényi law for the longest run of heads

We use finite cylinders for the upper bound and disjoint independent blocks for
the lower bound. Borel–Cantelli along powers of two gives both bounds; ordinary
monotonicity then passes from that subsequence to every prefix length.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology BigOperators

namespace CriticalTrees.Probability

noncomputable section

/-- The Bernoulli law used in the statement. The fallback outside `0 ≤ p ≤ 1`
is irrelevant to the theorem and keeps the definition total. -/
noncomputable def coinPMF (p : ℝ) : PMF Bool :=
  if h : 0 ≤ 1 - p ∧ 1 - p ≤ 1 then
    PMF.bernoulli (⟨1 - p, h.1⟩ : NNReal) (by exact_mod_cast h.2)
  else PMF.pure false

/-- The law of independent coin flips with head probability `1 - p`. -/
noncomputable def coinLaw (p : ℝ) : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ => (coinPMF p).toMeasure)

instance coinLaw_isProbability (p : ℝ) : IsProbabilityMeasure (coinLaw p) :=
  inferInstanceAs (IsProbabilityMeasure
    (Measure.infinitePi (fun _ : ℕ => (coinPMF p).toMeasure)))

@[simp] theorem coinPMF_true {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (coinPMF p true).toReal = 1 - p := by
  have h : 0 ≤ 1 - p ∧ 1 - p ≤ 1 := by constructor <;> linarith
  rw [coinPMF, dif_pos h]
  simp [PMF.bernoulli, PMF.ofFintype_apply]
  rfl

/-- There is a head run of length `k` in the prefix of length `m`. -/
def HasRun (ω : ℕ → Bool) (m k : ℕ) : Prop :=
  ∃ start : ℕ, start + k ≤ m ∧ ∀ j < k, ω (start + j) = true

/-- Longest block of consecutive `true` values among the indices `< m`. -/
noncomputable def longestRun (ω : ℕ → Bool) (m : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (HasRun ω m) m

theorem hasRun_zero (ω : ℕ → Bool) (m : ℕ) : HasRun ω m 0 := by
  exact ⟨0, by simp, by simp⟩

theorem hasRun_of_le_length {ω : ℕ → Bool} {m k l : ℕ}
    (h : HasRun ω m k) (hlk : l ≤ k) : HasRun ω m l := by
  obtain ⟨s, hs, hω⟩ := h
  exact ⟨s, (Nat.add_le_add_left hlk s).trans hs, fun j hj => hω j (hj.trans_le hlk)⟩

theorem hasRun_mono {ω : ℕ → Bool} {m n k : ℕ}
    (h : HasRun ω m k) (hmn : m ≤ n) : HasRun ω n k := by
  obtain ⟨s, hs, hω⟩ := h
  exact ⟨s, hs.trans hmn, hω⟩

theorem le_longestRun_iff {ω : ℕ → Bool} {m k : ℕ} (hkm : k ≤ m) :
    k ≤ longestRun ω m ↔ HasRun ω m k := by
  classical
  constructor
  · intro h
    have htop : HasRun ω m (longestRun ω m) :=
      Nat.findGreatest_spec (Nat.zero_le m) (hasRun_zero ω m)
    exact hasRun_of_le_length htop h
  · exact fun h => Nat.le_findGreatest hkm h

@[simp] theorem longestRun_le (ω : ℕ → Bool) (m : ℕ) : longestRun ω m ≤ m := by
  classical
  exact Nat.findGreatest_le _

theorem longestRun_mono (ω : ℕ → Bool) {m n : ℕ} (hmn : m ≤ n) :
    longestRun ω m ≤ longestRun ω n := by
  classical
  rw [le_longestRun_iff ((longestRun_le ω m).trans hmn)]
  exact hasRun_mono ((le_longestRun_iff (longestRun_le ω m)).mp le_rfl) hmn

/-- The event that a specified interval consists entirely of heads. -/
def headBlock (s k : ℕ) : Set (ℕ → Bool) :=
  Set.pi (Finset.Ico s (s + k)) (fun _ => {true})

theorem measurableSet_headBlock (s k : ℕ) : MeasurableSet (headBlock s k) :=
  MeasurableSet.pi (Finset.countable_toSet _) (fun _ _ => measurableSet_singleton _)

theorem mem_headBlock {ω : ℕ → Bool} {s k : ℕ} :
    ω ∈ headBlock s k ↔ ∀ j < k, ω (s + j) = true := by
  simp only [headBlock, Set.mem_pi, Set.mem_singleton_iff]
  constructor
  · intro h j hj
    exact h (s + j) (by simp; omega)
  · intro h i hi
    have hi' : s ≤ i ∧ i < s + k := Finset.mem_Ico.mp hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi'.1
    exact h j (by omega)

theorem headBlock_mass (p : ℝ) (s k : ℕ) :
    coinLaw p (headBlock s k) = (coinPMF p true) ^ k := by
  rw [headBlock, coinLaw, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  simp [PMF.toMeasure_apply_singleton]

theorem hasRun_eq_iUnion (m k : ℕ) :
    {ω | HasRun ω m k} = ⋃ s ∈ Finset.range (m + 1),
      if s + k ≤ m then headBlock s k else ∅ := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range]
  constructor
  · rintro ⟨s, hs, hω⟩
    exact ⟨s, by omega, by simp [hs, mem_headBlock.mpr hω]⟩
  · rintro ⟨s, hs, hω⟩
    split_ifs at hω with hsk
    · exact ⟨s, hsk, mem_headBlock.mp hω⟩
    · simp at hω

theorem measurableSet_hasRun (m k : ℕ) : MeasurableSet {ω | HasRun ω m k} := by
  rw [hasRun_eq_iUnion]
  apply Finset.measurableSet_biUnion
  intro s hs
  split_ifs
  · exact measurableSet_headBlock s k
  · exact MeasurableSet.empty

/-- Finite-prefix upper bound by the union of all possible head blocks. -/
theorem measure_longestRun_ge_toReal_le {p : ℝ} {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m) :
    (coinLaw p {ω | k ≤ longestRun ω m}).toReal ≤
      (m : ℝ) * (coinPMF p true).toReal ^ k := by
  classical
  have heq : {ω | k ≤ longestRun ω m} = {ω | HasRun ω m k} := by
    ext ω; exact le_longestRun_iff hkm
  rw [heq]
  have hsub : {ω | HasRun ω m k} ⊆ ⋃ s ∈ Finset.range m, headBlock s k := by
    intro ω ⟨s, hs, hω⟩
    simp only [Set.mem_iUnion, Finset.mem_range]
    exact ⟨s, by omega, mem_headBlock.mpr hω⟩
  calc
    _ ≤ (coinLaw p (⋃ s ∈ Finset.range m, headBlock s k)).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    _ ≤ (∑ s ∈ Finset.range m, coinLaw p (headBlock s k)).toReal :=
      ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun _ _ => measure_ne_top _ _))
        (measure_biUnion_finset_le _ _)
    _ = (m : ℝ) * (coinPMF p true).toReal ^ k := by
      simp [headBlock_mass, ENNReal.toReal_pow]

/-- Consecutive disjoint finite blocks in an infinite coin sequence. -/
def sampleBlocks (r k : ℕ) (ω : ℕ → Bool) : Fin r → Fin k → Bool :=
  fun i j => ω ((finProdFinEquiv (i, j) : Fin (r * k)).val)

theorem sampleBlocks_index {r k : ℕ} (i : Fin r) (j : Fin k) :
    ((finProdFinEquiv (i, j) : Fin (r * k)).val) = i.val * k + j.val := by
  change j.val + k * i.val = i.val * k + j.val
  ac_rfl

theorem measurable_sampleBlocks (r k : ℕ) : Measurable (sampleBlocks r k) :=
  Measurable.of_eval (fun _ => Measurable.of_eval (fun _ => measurable_pi_apply _))

theorem map_sampleBlocks (μ : PMF Bool) (r k : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => μ.toMeasure)).map (sampleBlocks r k) =
      boolBlocksLaw μ r k := by
  have hinj : Function.Injective (fun q : Fin r × Fin k =>
      ((finProdFinEquiv q : Fin (r * k)).val)) := by
    intro a b h
    apply finProdFinEquiv.injective
    exact Fin.ext h
  have hi := Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : ℕ => μ.toMeasure) hinj
  calc
    _ = ((Measure.infinitePi (fun _ : ℕ => μ.toMeasure)).map
          (fun ω (q : Fin r × Fin k) =>
            ω ((finProdFinEquiv q : Fin (r * k)).val))).map
          (MeasurableEquiv.curry (Fin r) (Fin k) Bool) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    _ = _ := by
      rw [hi, Measure.infinitePi_map_curry
        (fun (_ : Fin r) (_ : Fin k) => μ.toMeasure), Measure.infinitePi_eq_pi]
      simp only [boolBlocksLaw, boolBlockLaw, Measure.infinitePi_eq_pi]

theorem hasRun_of_allHeads {ω : ℕ → Bool} {m r k : ℕ}
    (hr : r * k ≤ m) (i : Fin r) (h : ∀ j, sampleBlocks r k ω i j = true) :
    HasRun ω m k := by
  refine ⟨i.val * k, ?_, ?_⟩
  · have hi := (Nat.mul_le_mul_right k (Nat.succ_le_of_lt i.isLt)).trans hr
    simpa only [Nat.succ_mul] using hi
  · intro j hj
    have hi := h ⟨j, hj⟩
    simpa only [sampleBlocks, sampleBlocks_index] using hi

/-- Failure to contain a run is bounded by failure of all prescribed disjoint blocks. -/
theorem measure_not_hasRun_toReal_le_exp (p : ℝ) {m r k : ℕ} (hr : r * k ≤ m) :
    (coinLaw p {ω | ¬HasRun ω m k}).toReal ≤
      Real.exp (-((r : ℝ) * (coinPMF p true).toReal ^ k)) := by
  have hsub : {ω | ¬HasRun ω m k} ⊆ sampleBlocks r k ⁻¹' allBlocksFail r k := by
    intro ω hω
    change sampleBlocks r k ω ∈ allBlocksFail r k
    rw [mem_allBlocksFail]
    intro i hi
    exact hω (hasRun_of_allHeads hr i hi)
  calc
    _ ≤ (coinLaw p (sampleBlocks r k ⁻¹' allBlocksFail r k)).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    _ = (boolBlocksLaw (coinPMF p) r k (allBlocksFail r k)).toReal := by
      rw [coinLaw, ← Measure.map_apply (measurable_sampleBlocks r k) (measurableSet_allBlocksFail r k),
        map_sampleBlocks]
    _ ≤ _ := allBlocksFail_le_exp _ _ _


/-- Upper exponential form of `q ^ ceil (a * log m)`. -/
theorem pow_ceil_mul_log_le {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {m : ℕ} (hm : 1 ≤ m) :
    q ^ Nat.ceil (a * Real.log m) ≤ m ^ (a * Real.log q) := by
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hlogq : Real.log q < 0 := Real.log_neg hq0 hq1
  calc
    q ^ Nat.ceil (a * Real.log m) =
        Real.exp ((Nat.ceil (a * Real.log m) : ℝ) * Real.log q) := by
      rw [Real.exp_nat_mul, Real.exp_log hq0]
    _ ≤ Real.exp ((a * Real.log m) * Real.log q) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (Nat.le_ceil _) hlogq.le)
    _ = m ^ (a * Real.log q) := by
      rw [Real.rpow_def_of_pos hmpos]
      congr 1
      ring

/-- Lower exponential form of `q ^ ceil (a * log m)`, losing only one factor `q`. -/
theorem mul_rpow_log_le_pow_ceil {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {m : ℕ} (hm : 1 ≤ m) (ha : 0 ≤ a) :
    q * m ^ (a * Real.log q) ≤ q ^ Nat.ceil (a * Real.log m) := by
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hlogq : Real.log q < 0 := Real.log_neg hq0 hq1
  have hlogm : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  have hceil := (Nat.ceil_lt_add_one (mul_nonneg ha hlogm)).le
  calc
    q * m ^ (a * Real.log q) =
        Real.exp (((a * Real.log m) + 1) * Real.log q) := by
      rw [Real.rpow_def_of_pos hmpos]
      nth_rewrite 1 [← Real.exp_log hq0]
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp ((Nat.ceil (a * Real.log m) : ℝ) * Real.log q) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hceil hlogq.le)
    _ = q ^ Nat.ceil (a * Real.log m) := by
      rw [Real.exp_nat_mul, Real.exp_log hq0]

/-- Every fixed multiple of `log m` is eventually below any positive power of `m`. -/
theorem eventually_mul_log_le_rpow {A η : ℝ} (hA : 0 < A) (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, A * Real.log m ≤ (m : ℝ) ^ η := by
  have h := ((isLittleO_log_rpow_atTop hη).comp_tendsto
    tendsto_natCast_atTop_atTop).bound (inv_pos.mpr hA)
  filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with m hm hmlarge
  have hmone : (1 : ℝ) ≤ m := by exact_mod_cast hmlarge
  simp only [Function.comp_apply, Real.norm_eq_abs,
    abs_of_nonneg (Real.log_nonneg hmone), abs_of_nonneg (Real.rpow_nonneg (by positivity) _)] at hm
  have hnonneg : 0 ≤ (m : ℝ) ^ η := Real.rpow_nonneg (by positivity) _
  rw [abs_of_nonneg hnonneg] at hm
  have hmul := mul_le_mul_of_nonneg_left hm hA.le
  calc
    A * Real.log m ≤ A * (A⁻¹ * (m : ℝ) ^ η) := hmul
    _ = (m : ℝ) ^ η := by field_simp

/-- A basic exponential-geometric summability estimate. -/
theorem summable_exp_neg_pow {b : ℝ} (hb : 1 < b) :
    Summable (fun j : ℕ => Real.exp (-(b ^ j))) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hs : Summable (fun j : ℕ => (b⁻¹) ^ j) :=
    summable_geometric_of_lt_one (inv_nonneg.mpr hb0.le) (inv_lt_one_of_one_lt₀ hb)
  apply hs.of_nonneg_of_le (fun _ => Real.exp_nonneg _)
  intro j
  have hexp : b ^ j ≤ Real.exp (b ^ j) := by
    linarith [Real.add_one_le_exp (b ^ j)]
  calc
    Real.exp (-(b ^ j)) = (Real.exp (b ^ j))⁻¹ := by rw [← Real.exp_neg]
    _ ≤ (b ^ j)⁻¹ := inv_anti₀ (pow_pos hb0 _) hexp
    _ = (b⁻¹) ^ j := by rw [inv_pow]

/-- Summability of `exp (-(2^j)^η)` for positive `η`. -/
theorem summable_exp_neg_two_rpow {η : ℝ} (hη : 0 < η) :
    Summable (fun j : ℕ => Real.exp (-(((2 : ℝ) ^ j) ^ η))) := by
  have hb : 1 < (2 : ℝ) ^ η := Real.one_lt_rpow (by norm_num) hη
  refine (summable_exp_neg_pow hb).congr (fun j => ?_)
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]


/-- Eventual size and linear-logarithmic upper bound for the ceiling threshold. -/
theorem eventually_threshold_bounds {a : ℝ} (ha : 0 < a) :
    ∀ᶠ m : ℕ in atTop,
      0 < Nat.ceil (a * Real.log m) ∧ 2 * Nat.ceil (a * Real.log m) ≤ m ∧
        (Nat.ceil (a * Real.log m) : ℝ) ≤ 2 * a * Real.log m := by
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (max 1 a⁻¹)
  filter_upwards [eventually_mul_log_le_rpow (A := 2 * a + 2) (by positivity) one_pos,
    hlog, eventually_ge_atTop (2 : ℕ)] with m hm hlogm hm2
  rw [Real.rpow_one] at hm
  have hmone : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hL1 : 1 ≤ Real.log (m : ℝ) := le_trans (le_max_left _ _) hlogm
  have haL : 1 ≤ a * Real.log (m : ℝ) := by
    have hai : a⁻¹ ≤ Real.log (m : ℝ) := le_trans (le_max_right _ _) hlogm
    have := mul_le_mul_of_nonneg_left hai ha.le
    calc
      1 = a * a⁻¹ := (mul_inv_cancel₀ ha.ne').symm
      _ ≤ a * Real.log m := this
  have hceil := (Nat.ceil_lt_add_one (by positivity : 0 ≤ a * Real.log (m : ℝ))).le
  have hkR : 2 * (Nat.ceil (a * Real.log m) : ℝ) ≤ m := by nlinarith
  have hkN : 2 * Nat.ceil (a * Real.log m) ≤ m := by exact_mod_cast hkR
  refine ⟨?_, hkN, ?_⟩
  · exact Nat.one_le_ceil_iff.mpr (by positivity)
  · nlinarith

/-- Elementary real lower bound for the integer number of disjoint blocks. -/
theorem cast_div_ge_div_two {m k : ℕ} (hk : 0 < k) (hkm : 2 * k ≤ m) :
    (m : ℝ) / (2 * k) ≤ ((m / k : ℕ) : ℝ) := by
  have hr : 0 < m / k := Nat.div_pos (by omega) hk
  have hmod := Nat.mod_lt m hk
  have hlt : m < k * (m / k + 1) := by
    calc
      m = k * (m / k) + m % k := (Nat.div_add_mod m k).symm
      _ < k * (m / k) + k := Nat.add_lt_add_left hmod _
      _ = k * (m / k + 1) := by ring
  have htwo : m < 2 * (m / k) * k := by
    calc
      m < k * (m / k + 1) := hlt
      _ ≤ k * (2 * (m / k)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (m / k) * k := by ring
  have htwoR : (m : ℝ) ≤ 2 * ((m / k : ℕ) : ℝ) * k := by exact_mod_cast htwo.le
  have hkR : (0 : ℝ) < 2 * k := by positivity
  apply (div_le_iff₀ hkR).mpr
  nlinarith

/-- Eventually the expected number of successful disjoint lower-bound blocks is
at least a fixed positive power of the prefix length. -/
theorem eventually_rpow_le_block_expectation {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha : 0 < a) (haq : 1 + a * Real.log q > 0) :
    let η := (1 + a * Real.log q) / 2
    ∀ᶠ m : ℕ in atTop,
      (m : ℝ) ^ η ≤ ((m / Nat.ceil (a * Real.log m) : ℕ) : ℝ) *
        q ^ Nat.ceil (a * Real.log m) := by
  dsimp only
  let η := (1 + a * Real.log q) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  have hlogq : Real.log q < 0 := Real.log_neg hq0 hq1
  filter_upwards [eventually_threshold_bounds ha,
    eventually_mul_log_le_rpow (A := 4 * a / q) (by positivity) hη,
    eventually_ge_atTop (2 : ℕ)] with m hm hdom hm2
  obtain ⟨hkpos, h2km, hkupper⟩ := hm
  have hm1 : 1 ≤ m := by omega
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hLpos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast hm2)
  have hcount := cast_div_ge_div_two hkpos h2km
  have hpow := mul_rpow_log_le_pow_ceil hq0 hq1 hm1 ha.le
  have h4 : 4 * a * Real.log (m : ℝ) ≤ q * (m : ℝ) ^ η := by
    have hmul := mul_le_mul_of_nonneg_left hdom hq0.le
    calc
      4 * a * Real.log m = q * ((4 * a / q) * Real.log m) := by field_simp
      _ ≤ q * (m : ℝ) ^ η := hmul
  have hlarge : (m : ℝ) ^ η * (2 * (Nat.ceil (a * Real.log m) : ℝ)) ≤
      (m : ℝ) * q * m ^ (a * Real.log q) := by
    calc
      (m : ℝ) ^ η * (2 * (Nat.ceil (a * Real.log m) : ℝ)) ≤
          (m : ℝ) ^ η * (2 * (2 * a * Real.log m)) :=
        mul_le_mul_of_nonneg_left (by nlinarith : 2 * (Nat.ceil (a * Real.log m) : ℝ) ≤
          2 * (2 * a * Real.log m)) (Real.rpow_nonneg hmpos.le _)
      _ = (4 * a * Real.log m) * (m : ℝ) ^ η := by ring
      _ ≤ (q * (m : ℝ) ^ η) * (m : ℝ) ^ η :=
        mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hmpos.le _)
      _ = (m : ℝ) * q * m ^ (a * Real.log q) := by
        rw [mul_assoc q, ← Real.rpow_add hmpos]
        have hsum : η + η = 1 + a * Real.log q := by dsimp [η]; ring
        rw [hsum, Real.rpow_add hmpos, Real.rpow_one]
        ring
  have hmain : (m : ℝ) ^ η ≤
      ((m : ℝ) / (2 * Nat.ceil (a * Real.log m))) * (q * m ^ (a * Real.log q)) := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Nat.ceil (a * Real.log m))).mpr
    convert hlarge using 1 <;> ring
  exact hmain.trans (mul_le_mul hcount hpow (by positivity) (by positivity))


theorem two_pow_rpow_swap (j : ℕ) (e : ℝ) :
    ((2 : ℝ) ^ j) ^ e = ((2 : ℝ) ^ e) ^ j := by
  calc
    ((2 : ℝ) ^ j) ^ e = 2 ^ ((j : ℝ) * e) :=
      (Real.rpow_natCast_mul (by norm_num) j e).symm
    _ = 2 ^ (e * (j : ℝ)) := by ring
    _ = ((2 : ℝ) ^ e) ^ (j : ℝ) := Real.rpow_mul (by norm_num) _ _
    _ = ((2 : ℝ) ^ e) ^ j := Real.rpow_natCast _ _

/-- Convert a real summability proof for finite measures to the hypothesis of
Borel--Cantelli. -/
theorem tsum_measure_ne_top_of_summable_toReal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (s : ℕ → Set Ω)
    (h : Summable (fun j => (μ (s j)).toReal)) : ∑' j, μ (s j) ≠ ∞ := by
  have ht := h.tsum_ofReal_ne_top
  simpa only [ENNReal.ofReal_toReal (measure_ne_top _ _)] using ht

/-- Summable upper bad-event probabilities along powers of two. -/
theorem summable_upper_tail_two_pow {p q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hqp : (coinPMF p true).toReal = q) (ha : 0 < a) (haq : 1 + a * Real.log q < 0) :
    Summable (fun j : ℕ =>
      (coinLaw p {ω | Nat.ceil (a * Real.log (2 ^ j : ℕ)) ≤ longestRun ω (2 ^ j)}).toReal) := by
  let b := (2 : ℝ) ^ (1 + a * Real.log q)
  have hb0 : 0 ≤ b := Real.rpow_nonneg (by norm_num) _
  have hb1 : b < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) haq
  have hs : Summable (fun j : ℕ => b ^ j) := summable_geometric_of_lt_one hb0 hb1
  apply hs.of_norm_bounded_eventually_nat
  have hp := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2 : ℕ))).eventually
    (eventually_threshold_bounds ha)
  filter_upwards [hp] with j hj
  obtain ⟨hkpos, h2km, hkupper⟩ := hj
  have hm1 : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by norm_num)
  have hmpos : (0 : ℝ) < (2 ^ j : ℕ) := by positivity
  have hmeas := measure_longestRun_ge_toReal_le (p := p) (m := 2 ^ j)
    (k := Nat.ceil (a * Real.log (2 ^ j : ℕ))) hkpos (by omega)
  rw [hqp] at hmeas
  have hpow := pow_ceil_mul_log_le (a := a) hq0 hq1 hm1
  rw [Real.norm_eq_abs, abs_of_nonneg (ENNReal.toReal_nonneg)]
  calc
    (coinLaw p {ω | Nat.ceil (a * Real.log (2 ^ j : ℕ)) ≤ longestRun ω (2 ^ j)}).toReal ≤
        ((2 ^ j : ℕ) : ℝ) * q ^ Nat.ceil (a * Real.log (2 ^ j : ℕ)) := hmeas
    _ ≤ ((2 ^ j : ℕ) : ℝ) * ((2 ^ j : ℕ) : ℝ) ^ (a * Real.log q) :=
      mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
    _ = ((2 ^ j : ℕ) : ℝ) ^ (1 + a * Real.log q) := by
      rw [Real.rpow_add hmpos, Real.rpow_one]
    _ = b ^ j := by
      push_cast
      exact two_pow_rpow_swap j _

/-- Summable lower bad-event probabilities along powers of two. -/
theorem summable_lower_tail_two_pow {p q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hqp : (coinPMF p true).toReal = q) (ha : 0 < a) (haq : 1 + a * Real.log q > 0) :
    Summable (fun j : ℕ =>
      (coinLaw p {ω | longestRun ω (2 ^ j) < Nat.ceil (a * Real.log (2 ^ j : ℕ))}).toReal) := by
  let η := (1 + a * Real.log q) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  have hs := summable_exp_neg_two_rpow hη
  apply hs.of_norm_bounded_eventually_nat
  have hp : Tendsto (fun j : ℕ => 2 ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [hp.eventually (eventually_threshold_bounds ha),
    hp.eventually (eventually_rpow_le_block_expectation hq0 hq1 ha haq)] with j hj hexpect
  obtain ⟨hkpos, h2km, hkupper⟩ := hj
  have hkm : Nat.ceil (a * Real.log (2 ^ j : ℕ)) ≤ 2 ^ j := by omega
  have heq : {ω | longestRun ω (2 ^ j) < Nat.ceil (a * Real.log (2 ^ j : ℕ))} =
      {ω | ¬HasRun ω (2 ^ j) (Nat.ceil (a * Real.log (2 ^ j : ℕ)))} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [← le_longestRun_iff hkm]
    omega
  rw [heq]
  have hmeas := measure_not_hasRun_toReal_le_exp p (m := 2 ^ j)
    (r := 2 ^ j / Nat.ceil (a * Real.log (2 ^ j : ℕ)))
    (k := Nat.ceil (a * Real.log (2 ^ j : ℕ))) (Nat.div_mul_le_self _ _)
  rw [hqp] at hmeas
  rw [Real.norm_eq_abs, abs_of_nonneg (ENNReal.toReal_nonneg)]
  calc
    _ ≤ Real.exp (-(((2 ^ j / Nat.ceil (a * Real.log (2 ^ j : ℕ)) : ℕ) : ℝ) *
        q ^ Nat.ceil (a * Real.log (2 ^ j : ℕ)))) := hmeas
    _ ≤ Real.exp (-(((2 ^ j : ℕ) : ℝ) ^ η)) := by
      apply Real.exp_le_exp.mpr
      exact neg_le_neg hexpect
    _ = Real.exp (-(((2 : ℝ) ^ j) ^ η)) := by norm_num


/-- Base-two integer logarithms tend to infinity. -/
theorem tendsto_nat_log_two_atTop : Tendsto (fun m : ℕ => Nat.log 2 m) atTop atTop := by
  refine tendsto_atTop_atTop.mpr (fun N => ⟨2 ^ N, fun m hm => ?_⟩)
  exact Nat.le_log_of_pow_le Nat.one_lt_two hm

/-- Deterministic passage from an upper bound at powers of two to all prefixes. -/
theorem eventually_div_log_lt_of_upper_two_pow {L : ℕ → ℕ} (hL : Monotone L)
    {a b : ℝ} (hb : 0 < b) (hba : b < a)
    (hsub : ∀ᶠ j : ℕ in atTop,
      L (2 ^ j) < Nat.ceil (b * Real.log (2 ^ j : ℕ))) :
    ∀ᶠ m : ℕ in atTop, (L m : ℝ) / Real.log m < a := by
  have hi : Tendsto (fun j : ℕ => (j : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun j : ℕ => b * (1 + (j : ℝ)⁻¹)) atTop (𝓝 b) := by
    simpa using (tendsto_const_nhds (x := b) (f := atTop (α := ℕ))).mul
      ((tendsto_const_nhds (x := (1 : ℝ)) (f := atTop (α := ℕ))).add hi)
  have hnext : Tendsto (fun m : ℕ => Nat.log 2 m + 1) atTop atTop := by
    refine tendsto_atTop_atTop.mpr (fun N => ⟨2 ^ N, fun m hm => ?_⟩)
    have h := Nat.le_log_of_pow_le Nat.one_lt_two hm
    omega
  filter_upwards [hnext.eventually hsub, tendsto_nat_log_two_atTop.eventually
    ((tendsto_order.1 ht).2 a hba), tendsto_nat_log_two_atTop.eventually
    (eventually_ge_atTop (1 : ℕ)), eventually_ge_atTop (2 : ℕ)] with m hs hfac hj hm
  have hm0 : m ≠ 0 := by omega
  have hpow : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 hm0
  have hnextpow : m ≤ 2 ^ (Nat.log 2 m + 1) :=
    (Nat.lt_pow_succ_log_self Nat.one_lt_two m).le
  have hmono := (hL hnextpow).trans_lt hs
  have hrun : (L m : ℝ) < b * Real.log (2 ^ (Nat.log 2 m + 1) : ℕ) := by
    exact_mod_cast Nat.lt_ceil.mp hmono
  have hlogtwo : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast hm)
  have hloglower : (Nat.log 2 m : ℝ) * Real.log 2 ≤ Real.log (m : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hpow)
  have hlogupper : Real.log (m : ℝ) ≤
      ((Nat.log 2 m : ℝ) + 1) * Real.log 2 := by
    rw [← Nat.cast_one, ← Nat.cast_add, ← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hnextpow)
  rw [Nat.cast_pow, Real.log_pow] at hrun
  have hjR : (0 : ℝ) < Nat.log 2 m := by exact_mod_cast hj
  have hfac' : b * ((Nat.log 2 m : ℝ) + 1) < a * Nat.log 2 m := by
    have hmul := mul_lt_mul_of_pos_right hfac hjR
    calc
      b * ((Nat.log 2 m : ℝ) + 1) = b * (1 + (Nat.log 2 m : ℝ)⁻¹) * Nat.log 2 m := by
        field_simp
      _ < a * Nat.log 2 m := hmul
  apply (div_lt_iff₀ hlogm).mpr
  calc
    (L m : ℝ) < b * (((Nat.log 2 m : ℝ) + 1) * Real.log 2) := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hrun
    _ < a * ((Nat.log 2 m : ℝ) * Real.log 2) := by
      nlinarith [mul_lt_mul_of_pos_right hfac' hlogtwo]
    _ ≤ a * Real.log m := mul_le_mul_of_nonneg_left hloglower (by linarith)

/-- Deterministic passage from a lower bound at powers of two to all prefixes. -/
theorem eventually_lt_div_log_of_lower_two_pow {L : ℕ → ℕ} (hL : Monotone L)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a < b)
    (hsub : ∀ᶠ j : ℕ in atTop,
      Nat.ceil (b * Real.log (2 ^ j : ℕ)) ≤ L (2 ^ j)) :
    ∀ᶠ m : ℕ in atTop, a < (L m : ℝ) / Real.log m := by
  have ht : Tendsto (fun j : ℕ => b * ((j : ℝ) / (j + 1))) atTop (𝓝 b) := by
    simpa using (tendsto_const_nhds (x := b) (f := atTop (α := ℕ))).mul
      (tendsto_natCast_div_add_atTop (1 : ℝ))
  filter_upwards [tendsto_nat_log_two_atTop.eventually hsub,
    tendsto_nat_log_two_atTop.eventually ((tendsto_order.1 ht).1 a hab),
    tendsto_nat_log_two_atTop.eventually (eventually_ge_atTop (1 : ℕ)),
    eventually_ge_atTop (2 : ℕ)] with m hs hfac hj hm
  have hm0 : m ≠ 0 := by omega
  have hpow : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 hm0
  have hnextpow : m ≤ 2 ^ (Nat.log 2 m + 1) :=
    (Nat.lt_pow_succ_log_self Nat.one_lt_two m).le
  have hrunNat := hs.trans (hL hpow)
  have hrun : b * Real.log (2 ^ Nat.log 2 m : ℕ) ≤ (L m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hrunNat)
  have hlogtwo : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast hm)
  have hlogupper : Real.log (m : ℝ) ≤
      ((Nat.log 2 m : ℝ) + 1) * Real.log 2 := by
    rw [← Nat.cast_one, ← Nat.cast_add, ← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hnextpow)
  rw [Nat.cast_pow, Real.log_pow] at hrun
  have hfac' : a * ((Nat.log 2 m : ℝ) + 1) < b * Nat.log 2 m := by
    have hj1 : (0 : ℝ) < (Nat.log 2 m : ℝ) + 1 := by positivity
    have hmul := mul_lt_mul_of_pos_right hfac hj1
    calc
      a * ((Nat.log 2 m : ℝ) + 1) <
          (b * ((Nat.log 2 m : ℝ) / ((Nat.log 2 m : ℝ) + 1))) *
            ((Nat.log 2 m : ℝ) + 1) := hmul
      _ = b * Nat.log 2 m := by field_simp
  apply (lt_div_iff₀ hlogm).mpr
  calc
    a * Real.log m ≤ a * (((Nat.log 2 m : ℝ) + 1) * Real.log 2) :=
      mul_le_mul_of_nonneg_left hlogupper ha.le
    _ < b * ((Nat.log 2 m : ℝ) * Real.log 2) := by nlinarith
    _ ≤ (L m : ℝ) := by simpa only [Nat.cast_ofNat] using hrun


/-- Almost-sure eventual upper bound at every level above the Erdős--Rényi constant. -/
theorem longestRun_ae_upper {p q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hqp : (coinPMF p true).toReal = q) (ha : -1 / Real.log q < a) :
    ∀ᵐ ω ∂coinLaw p, ∀ᶠ m : ℕ in atTop,
      (longestRun ω m : ℝ) / Real.log m < a := by
  let c := -1 / Real.log q
  let b := (a + c) / 2
  have hlogq : Real.log q < 0 := Real.log_neg hq0 hq1
  have hc : 0 < c := div_pos_of_neg_of_neg (by norm_num) hlogq
  have hc_log : c * Real.log q = -1 := by
    dsimp [c]
    field_simp
    rw [div_self hlogq.ne]
  have hbc : c < b := by dsimp [b]; change c < (a + c) / 2; change c < a at ha; linarith
  have hba : b < a := by dsimp [b]; change (a + c) / 2 < a; change c < a at ha; linarith
  have hb : 0 < b := hc.trans hbc
  have hbq : 1 + b * Real.log q < 0 := by
    have hmul := mul_lt_mul_of_neg_right hbc hlogq
    nlinarith
  have hs := summable_upper_tail_two_pow hq0 hq1 hqp hb hbq
  have hbc0 := ae_eventually_notMem (tsum_measure_ne_top_of_summable_toReal _ hs)
  filter_upwards [hbc0] with ω hω
  apply eventually_div_log_lt_of_upper_two_pow (fun _ _ h => longestRun_mono ω h) hb hba
  simpa only [Set.mem_ofPred_eq, not_le] using hω

/-- Almost-sure eventual lower bound at every positive level below the
Erdős--Rényi constant. -/
theorem longestRun_ae_lower {p q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hqp : (coinPMF p true).toReal = q) (ha0 : 0 < a) (hac : a < -1 / Real.log q) :
    ∀ᵐ ω ∂coinLaw p, ∀ᶠ m : ℕ in atTop,
      a < (longestRun ω m : ℝ) / Real.log m := by
  let c := -1 / Real.log q
  let b := (a + c) / 2
  have hlogq : Real.log q < 0 := Real.log_neg hq0 hq1
  have hc : 0 < c := div_pos_of_neg_of_neg (by norm_num) hlogq
  have hc_log : c * Real.log q = -1 := by
    dsimp [c]
    field_simp
    rw [div_self hlogq.ne]
  have hab : a < b := by dsimp [b]; change a < (a + c) / 2; change a < c at hac; linarith
  have hbc : b < c := by dsimp [b]; change (a + c) / 2 < c; change a < c at hac; linarith
  have hb : 0 < b := ha0.trans hab
  have hbq : 1 + b * Real.log q > 0 := by
    have hmul := mul_lt_mul_of_neg_right hbc hlogq
    nlinarith
  have hs := summable_lower_tail_two_pow hq0 hq1 hqp hb hbq
  have hbc0 := ae_eventually_notMem (tsum_measure_ne_top_of_summable_toReal _ hs)
  filter_upwards [hbc0] with ω hω
  apply eventually_lt_div_log_of_lower_two_pow (fun _ _ h => longestRun_mono ω h) ha0 hb hab
  simpa only [Set.mem_ofPred_eq, not_lt] using hω

/-- The classical Erdős--Rényi almost-sure longest-run law, normalized by the
logarithm of the actual prefix length. -/
theorem longestRun_ae_tendsto_classical {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ᵐ ω ∂coinLaw p, Tendsto (fun m : ℕ => (longestRun ω m : ℝ) / Real.log m)
      atTop (𝓝 (1 / Real.log (1 / (1 - p)))) := by
  let q := 1 - p
  let c := -1 / Real.log q
  let u : ℕ → ℝ := fun n => c + ((n : ℝ) + 1)⁻¹
  let l : ℕ → ℝ := fun n => c * (1 - ((n : ℝ) + 2)⁻¹)
  have hq0 : 0 < q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hqp : (coinPMF p true).toReal = q := coinPMF_true hp0 hp1
  have hlogq : Real.log q < 0 := Real.log_neg hq0 hq1
  have hc : 0 < c := div_pos_of_neg_of_neg (by norm_num) hlogq
  have ht1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    have ht := tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop)
    simpa only [Function.comp_def] using ht
  have ht2 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
    have ht := tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop)
    simpa only [Function.comp_def] using ht
  have hu : Tendsto u atTop (𝓝 c) := by
    dsimp [u]
    simpa using (tendsto_const_nhds (x := c) (f := atTop (α := ℕ))).add ht1
  have hl : Tendsto l atTop (𝓝 c) := by
    dsimp [l]
    simpa using (tendsto_const_nhds (x := c) (f := atTop (α := ℕ))).mul
      ((tendsto_const_nhds (x := (1 : ℝ)) (f := atTop (α := ℕ))).sub ht2)
  have hu0 : ∀ n, 0 < u n := by
    intro n
    exact add_pos_of_pos_of_nonneg hc (inv_nonneg.mpr (by positivity))
  have huc : ∀ n, c < u n := by
    intro n
    dsimp [u]
    have : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    linarith
  have hl0 : ∀ n, 0 < l n := by
    intro n
    dsimp [l]
    have hn : (1 : ℝ) < (n : ℝ) + 2 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      linarith
    have hi : ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hn
    positivity
  have hlc : ∀ n, l n < c := by
    intro n
    dsimp [l]
    have hi : 0 < ((n : ℝ) + 2)⁻¹ := inv_pos.mpr (by positivity)
    nlinarith
  have hU : ∀ n, ∀ᵐ ω ∂coinLaw p, ∀ᶠ m : ℕ in atTop,
      (longestRun ω m : ℝ) / Real.log m < u n := by
    intro n
    exact longestRun_ae_upper hq0 hq1 hqp (huc n)
  have hL : ∀ n, ∀ᵐ ω ∂coinLaw p, ∀ᶠ m : ℕ in atTop,
      l n < (longestRun ω m : ℝ) / Real.log m := by
    intro n
    exact longestRun_ae_lower hq0 hq1 hqp (hl0 n) (hlc n)
  have hmain : ∀ᵐ ω ∂coinLaw p, Tendsto
      (fun m : ℕ => (longestRun ω m : ℝ) / Real.log m) atTop (𝓝 c) := by
    filter_upwards [ae_all_iff.mpr hU, ae_all_iff.mpr hL] with ω hωU hωL
    apply tendsto_order.mpr
    constructor
    · intro a ha
      obtain ⟨n, hn⟩ := ((tendsto_order.1 hl).1 a ha).exists
      exact (hωL n).mono (fun _ h => hn.trans h)
    · intro a ha
      obtain ⟨n, hn⟩ := ((tendsto_order.1 hu).2 a ha).exists
      exact (hωU n).mono (fun _ h => h.trans hn)
  have hc_eq : 1 / Real.log (1 / (1 - p)) = c := by
    dsimp [c, q]
    simp only [one_div, Real.log_inv]
    ring
  rw [hc_eq]
  exact hmain


/-- The natural logarithm of `floor (δ*n)`, normalized by `log n`, tends to one. -/
theorem tendsto_log_floor_mul_div_log {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => Real.log (Nat.floor (δ * n) : ℝ) / Real.log n)
      atTop (𝓝 1) := by
  let M : ℕ → ℕ := fun n => Nat.floor (δ * n)
  have hMtop : Tendsto M atTop atTop := tendsto_nat_floor_mul_atTop δ hδ
  have hratio : Tendsto (fun n : ℕ => (M n : ℝ) / n) atTop (𝓝 δ) := by
    simpa only [M, Function.comp_def, Nat.cast_div] using
      (tendsto_nat_floor_mul_div_atTop hδ.le).comp tendsto_natCast_atTop_atTop
  have hlogratio : Tendsto (fun n : ℕ => Real.log ((M n : ℝ) / n))
      atTop (𝓝 (Real.log δ)) :=
    (Real.continuousAt_log hδ.ne').tendsto.comp hratio
  have hlogn : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hzero : Tendsto (fun n : ℕ => Real.log ((M n : ℝ) / n) / Real.log n)
      atTop (𝓝 0) := by
    simpa using hlogratio.div_atTop hlogn
  have hone : Tendsto (fun n : ℕ => 1 + Real.log ((M n : ℝ) / n) / Real.log n)
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop (α := ℕ))).add hzero
  apply hone.congr'
  filter_upwards [hMtop.eventually (eventually_ge_atTop (1 : ℕ)),
    eventually_ge_atTop (2 : ℕ)] with n hM hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hM0 : (M n : ℝ) ≠ 0 := by positivity
  have hlogn0 : Real.log (n : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast hn)).ne'
  rw [Real.log_div hM0 hn0]
  field_simp
  dsimp [M]
  ring

/-- The almost-sure Erdős--Rényi law in the `δ*n` window, with the source's
normalization by `log n`. -/
theorem longestRun_ae_tendsto {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂(coinLaw p), Tendsto (fun n : ℕ => (longestRun ω ⌊δ * n⌋₊ : ℝ) / Real.log n)
      atTop (𝓝 (-1 / Real.log (1 - p))) := by
  have hMtop : Tendsto (fun n : ℕ => Nat.floor (δ * n)) atTop atTop :=
    tendsto_nat_floor_mul_atTop δ hδ
  filter_upwards [longestRun_ae_tendsto_classical hp0 hp1] with ω hω
  have hcomp := hω.comp hMtop
  have hprod := hcomp.mul (tendsto_log_floor_mul_div_log hδ)
  have hlim : Tendsto
      (fun n : ℕ => ((longestRun ω (Nat.floor (δ * n)) : ℝ) /
        Real.log (Nat.floor (δ * n) : ℝ)) *
        (Real.log (Nat.floor (δ * n) : ℝ) / Real.log n))
      atTop (𝓝 (1 / Real.log (1 / (1 - p)))) := by
    simpa only [Function.comp_apply, mul_one] using hprod
  have heq : (fun n : ℕ => ((longestRun ω (Nat.floor (δ * n)) : ℝ) /
        Real.log (Nat.floor (δ * n) : ℝ)) *
        (Real.log (Nat.floor (δ * n) : ℝ) / Real.log n)) =ᶠ[atTop]
      (fun n : ℕ => (longestRun ω (Nat.floor (δ * n)) : ℝ) / Real.log n) := by
    filter_upwards [hMtop.eventually (eventually_ge_atTop (2 : ℕ))] with n hn
    have hlog : Real.log (Nat.floor (δ * n) : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast hn)).ne'
    field_simp
  have hfinal := hlim.congr' heq
  convert hfinal using 1
  simp only [one_div, Real.log_inv]
  ring

end
end CriticalTrees.Probability
