module

public import CriticalTrees.Cauchy.WidthLimit
import Mathlib.Tactic
import Mathlib.Data.List.GetD

/-! # Functional limit of the exploration processes

Conditional on `DTVLocConclusion`, the artificial Vervaat excursions are close to
`linearJumpLimit` in the explicit Skorokhod sense.  The proof uses only the
maximal weak law and the first-minimum description of the Vervaat rotation.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology BigOperators

namespace CriticalTrees.Cauchy

/-- The piecewise-linear time change sending `0` to `c`, written without a
piecewise definition so that continuity is immediate. -/
private noncomputable def jumpTimeChange (c t : ℝ) : ℝ := t + c * (1 - |t|)

private theorem strictMono_jumpTimeChange {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    StrictMono (jumpTimeChange c) := by
  intro s t hst
  have habs := abs_abs_sub_abs_le_abs_sub t s
  rw [abs_of_pos (sub_pos.mpr hst)] at habs
  have hlow : |t| - |s| ≤ t - s := (abs_le.mp habs).2
  have hpos : 0 < (1 - c) * (t - s) := mul_pos (sub_pos.mpr hc1) (sub_pos.mpr hst)
  have hmul := mul_le_mul_of_nonneg_left hlow hc0.le
  dsimp [jumpTimeChange]
  nlinarith

private theorem continuous_jumpTimeChange (c : ℝ) : Continuous (jumpTimeChange c) := by
  unfold jumpTimeChange
  fun_prop

private theorem jumpTimeChange_zero (c : ℝ) : jumpTimeChange c 0 = c := by
  simp [jumpTimeChange]

private theorem jumpTimeChange_mem {c t : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) : jumpTimeChange c t ∈ Set.Icc (-1 : ℝ) 1 := by
  have hm := (strictMono_jumpTimeChange hc0 hc1).monotone
  constructor
  · have := hm ht.1
    simpa [jumpTimeChange] using this
  · have := hm ht.2
    simpa [jumpTimeChange] using this

private theorem abs_jumpTimeChange_sub {c t : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) : |jumpTimeChange c t - t| ≤ c := by
  have habs : |t| ≤ 1 := abs_le.mpr ht
  have hnonneg : 0 ≤ 1 - |t| := sub_nonneg.mpr habs
  rw [show jumpTimeChange c t - t = c * (1 - |t|) by simp [jumpTimeChange]]
  rw [abs_of_nonneg (mul_nonneg hc0.le hnonneg)]
  have hm := mul_le_mul_of_nonneg_left
    (show 1 - |t| ≤ 1 by linarith [abs_nonneg t]) hc0.le
  simpa using hm

private theorem isTimeChange_jumpTimeChange {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    IsTimeChange (jumpTimeChange c) := by
  refine ⟨(strictMono_jumpTimeChange hc0 hc1).strictMonoOn _,
    (continuous_jumpTimeChange c).continuousOn, ?_, ?_⟩ <;>
    norm_num [jumpTimeChange]

private theorem skorokhodClose_mono {ε δ : ℝ} {x y : ℝ → ℝ}
    (h : SkorokhodClose δ x y) (hδ : δ ≤ ε) : SkorokhodClose ε x y := by
  obtain ⟨τ, hτ, hclose⟩ := h
  exact ⟨τ, hτ, fun t ht => ⟨(hclose t ht).1.trans hδ, (hclose t ht).2.trans hδ⟩⟩

/-- On the maximal-weak-law good event, the artificial excursion is uniformly
close to the jump after an explicit time change.  The four error terms are,
respectively, the two walk errors, the early-minimum and floor errors, and the
terminal value `-1 / b`. -/
theorem artificial_skorokhodClose_of_walk_bounds {n : ℕ} (hn : 2 ≤ n)
    (ω : Fin (n - 1) → ℕ) {b η : ℝ} (hb : 0 < b) (hη : 0 < η)
    (hsmall : 2 * η + 1 / (n : ℝ) ≤ 1 / 4)
    (E : ∀ j : ℕ, j ≤ n - 1 → |(walkSum ω j : ℝ) + (j : ℝ) / n * b| ≤ η * b) :
    SkorokhodClose (4 * η + 2 / (n : ℝ) + 1 / b)
      (rescaledPath (cumulativePath (artificialWord n ω)) n b) linearJumpLimit := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hcastm : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hη4 : η ≤ 1 / 4 := by
    have hinv : 0 ≤ 1 / (n : ℝ) := by positivity
    linarith
  have hsumS : (stepWord ω).sum = walkSum ω (n - 1) := by
    have h := take_stepWord_sum ω (n - 1) le_rfl
    have hl : (stepWord ω).length = n - 1 := by simp [stepWord]
    have h2 : ((stepWord ω).take (stepWord ω).length).sum = (stepWord ω).sum := by
      rw [List.take_length]
    rw [hl] at h2
    rw [← h2, h]
  have hS0 : (stepWord ω).sum ≤ 0 := by
    rw [hsumS]
    have hfrac : (1 : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) / n := by
      rw [hcastm, le_div_iff₀ hnpos]
      linarith
    have hE := (abs_le.mp (E (n - 1) le_rfl)).2
    have h1 : (walkSum ω (n - 1) : ℝ) ≤ 0 := by
      have h2 : (1 : ℝ) / 2 * b ≤ ((n - 1 : ℕ) : ℝ) / n * b :=
        mul_le_mul_of_nonneg_right hfrac hb.le
      nlinarith
    exact_mod_cast h1
  have hmem := append_mem_bridgeWords (by omega) ω hS0
  set x : List ℤ := stepWord ω ++ [-1 - (stepWord ω).sum] with hx
  have hxlen : x.length = n := hmem.1
  have hZ : artificialWord n ω = x.rotate (vervaatIndex ⟨x, hmem⟩).val := by
    rw [artificialWord_eq_vervaat ω hmem]; rfl
  set r : ℕ := (vervaatIndex ⟨x, hmem⟩).val with hr
  have hrn : r < n := (vervaatIndex ⟨x, hmem⟩).isLt
  have hmin := vervaatIndex_firstMin ⟨x, hmem⟩
  change (∀ j < r, (x.take r).sum + 1 ≤ (x.take j).sum) ∧
    (∀ j, r ≤ j → j < n → (x.take r).sum ≤ (x.take j).sum) at hmin
  have hT : ∀ j, j ≤ n - 1 → (x.take j).sum = walkSum ω j := by
    intro j hj
    rw [hx, List.take_append_of_le_length (by simp [stepWord]; omega)]
    exact take_stepWord_sum ω j (by omega)
  have hTn : (x.take n).sum = -1 := by
    rw [← hxlen, List.take_length]
    exact hmem.2.2
  have hTrE := E r (by omega)
  have hrLarge : ((n - r : ℕ) : ℝ) / n ≤ 2 * η + 1 / n := by
    have hmE := (abs_le.mp (E (n - 1) le_rfl)).2
    have hmr := hmin.2 (n - 1) (by omega) (by omega)
    rw [hT (n - 1) le_rfl] at hmr
    rw [hT r (by omega)] at hmr
    have hdiff : (((n - 1 : ℕ) : ℝ) - r) / n * b ≤ 2 * η * b := by
      have hlow := (abs_le.mp hTrE).1
      have hmrR : (walkSum ω r : ℝ) ≤ walkSum ω (n - 1) := by exact_mod_cast hmr
      push_cast at hmrR ⊢
      have hid : (((n - 1 : ℕ) : ℝ) - r) / n * b =
          ((n - 1 : ℕ) : ℝ) / n * b - (r : ℝ) / n * b := by ring
      rw [hid]
      linarith
    have hdiv : (((n - 1 : ℕ) : ℝ) - r) / n ≤ 2 * η := by
      exact le_of_mul_le_mul_right (by simpa [mul_assoc] using hdiff) hb
    have hceil : ((n - r : ℕ) : ℝ) / n =
        (((n - 1 : ℕ) : ℝ) - r) / n + 1 / n := by
      rw [Nat.cast_sub (by omega), hcastm]
      field_simp
      ring
    rw [hceil]
    linarith
  let c : ℝ := ((n - r : ℕ) : ℝ) / n
  have hc0 : 0 < c := by
    dsimp [c]
    exact div_pos (by exact_mod_cast (show 0 < n - r by omega)) hnpos
  have hc_le : c ≤ 2 * η + 1 / n := hrLarge
  have hc1 : c < 1 := by linarith
  let δ : ℝ := 4 * η + 2 / (n : ℝ) + 1 / b
  have htime : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |jumpTimeChange c t - t| ≤ δ := by
    intro t ht
    exact (abs_jumpTimeChange_sub hc0 hc1 ht).trans (by
      calc
        c ≤ 2 * η + 1 / n := hc_le
        _ ≤ δ := by
          dsimp [δ]
          have hn' : 0 ≤ 2 / (n : ℝ) := by positivity
          have hb' : 0 ≤ 1 / b := by positivity
          have heq : 2 / (n : ℝ) = 2 * (1 / n) := by ring
          rw [heq]
          linarith)
  refine ⟨jumpTimeChange c, isTimeChange_jumpTimeChange hc0 hc1, fun t ht => ⟨htime t ht, ?_⟩⟩
  have hτmem := jumpTimeChange_mem hc0 hc1 ht
  have hlen : (cumulativePath (artificialWord n ω)).length = n + 1 := by
    simp [hZ, hxlen]
  have hvalue : ∀ u : ℝ, 0 ≤ n * u → n * u ≤ n →
      rescaledPath (cumulativePath (artificialWord n ω)) n b u =
        (((x.rotate r).take (⌊n * u⌋.toNat)).sum : ℝ) / b := by
    intro u hu huN
    have hf0 : 0 ≤ ⌊n * u⌋ := Int.floor_nonneg.mpr hu
    have hkN : (⌊n * u⌋.toNat : ℕ) ≤ n := by
      have hf : ⌊n * u⌋ ≤ (n : ℤ) := by
        have h := (Int.floor_le (n * u)).trans huN
        exact_mod_cast h
      exact Int.toNat_le.mpr hf
    have hklt : ⌊n * u⌋.toNat < (cumulativePath (artificialWord n ω)).length := by
      omega
    unfold rescaledPath
    simp only [not_lt.mpr hf0, ↓reduceIte]
    rw [List.getD_eq_getElem _ _ hklt,
      cumulativePath_getElem _ _ (by simpa only [length_cumulativePath] using hklt)]
    rw [hZ]
  have hfloor_dist : ∀ u : ℝ, 0 ≤ n * u → n * u ≤ n →
      |u - (⌊n * u⌋.toNat : ℝ) / n| ≤ 1 / n := by
    intro u hu huN
    have hf0 : 0 ≤ ⌊n * u⌋ := Int.floor_nonneg.mpr hu
    have hkcastZ : ((⌊n * u⌋.toNat : ℕ) : ℤ) = ⌊n * u⌋ := Int.toNat_of_nonneg hf0
    have hkcast : ((⌊n * u⌋.toNat : ℕ) : ℝ) = (⌊n * u⌋ : ℝ) := by exact_mod_cast hkcastZ
    have hlo := Int.floor_le (n * u)
    have hhi := Int.lt_floor_add_one (n * u)
    have hdivlo : ((⌊n * u⌋.toNat : ℕ) : ℝ) / n ≤ u := by
      apply (div_le_iff₀ hnpos).2
      rw [hkcast]
      nlinarith
    have hdivhi : u < ((⌊n * u⌋.toNat : ℕ) : ℝ) / n + 1 / n := by
      calc
        u < ((⌊n * u⌋ : ℝ) + 1) / n := (lt_div_iff₀ hnpos).2 (by simpa [mul_comm] using hhi)
        _ = ((⌊n * u⌋.toNat : ℕ) : ℝ) / n + 1 / n := by rw [hkcast]; ring
    rw [abs_le]
    constructor <;> linarith
  by_cases ht0 : t < 0
  · have hlimit : linearJumpLimit t = 0 := by simp [linearJumpLimit, not_le.mpr ht0]
    rw [hlimit, sub_zero]
    by_cases hneg : n * jumpTimeChange c t < 0
    · have hf : ⌊n * jumpTimeChange c t⌋ < 0 := by
        have h := (Int.floor_le (n * jumpTimeChange c t)).trans_lt hneg
        exact_mod_cast h
      simp only [rescaledPath, hf, ↓reduceIte, abs_zero]
      positivity
    · have hu : 0 ≤ n * jumpTimeChange c t := le_of_not_gt hneg
      have huN : n * jumpTimeChange c t ≤ n := by
        nlinarith [mul_le_mul_of_nonneg_left hτmem.2 hnpos.le]
      rw [hvalue _ hu huN]
      set k : ℕ := ⌊n * jumpTimeChange c t⌋.toNat with hk
      have hkN : k ≤ n := by
        have hf : ⌊n * jumpTimeChange c t⌋ ≤ (n : ℤ) := by
          have h := (Int.floor_le (n * jumpTimeChange c t)).trans huN
          exact_mod_cast h
        exact Int.toNat_le.mpr hf
      have hτc : jumpTimeChange c t < c := by
        have h := strictMono_jumpTimeChange hc0 hc1 ht0
        simpa [jumpTimeChange_zero] using h
      have hkc : (k : ℝ) < (n - r : ℕ) := by
        have hf : (⌊n * jumpTimeChange c t⌋ : ℝ) < (n - r : ℕ) := by
          have hmul : n * jumpTimeChange c t < (n - r : ℕ) := by
            have hτc' : jumpTimeChange c t < ((n - r : ℕ) : ℝ) / n := by
              simpa only [c] using hτc
            have hm := (lt_div_iff₀ hnpos).mp hτc'
            simpa [mul_comm] using hm
          exact (Int.floor_le _).trans_lt hmul
        have hf0 : 0 ≤ ⌊n * jumpTimeChange c t⌋ := Int.floor_nonneg.mpr hu
        rw [hk]
        have hz : ((⌊n * jumpTimeChange c t⌋.toNat : ℕ) : ℤ) =
            ⌊n * jumpTimeChange c t⌋ := Int.toNat_of_nonneg hf0
        exact_mod_cast hz ▸ hf
      have hkpre : k < n - r := by exact_mod_cast hkc
      have hrot := sum_take_rotate x (i := r) (k := k) (by omega) (by omega)
      rw [hxlen, if_pos (show k ≤ n - r by omega)] at hrot
      have hnonneg : 0 ≤ (((x.rotate r).take k).sum : ℝ) := by
        rw [hrot]
        have hm := hmin.2 (r + k) (by omega) (by omega)
        exact_mod_cast (sub_nonneg.mpr hm)
      rw [abs_of_nonneg (div_nonneg hnonneg hb.le)]
      apply (div_le_iff₀ hb).2
      rw [hrot, hT r (by omega), hT (r + k) (by omega)]
      have h1 := (abs_le.mp hTrE).1
      have h2 := (abs_le.mp (E (r + k) (by omega))).2
      have hZ : ((walkSum ω (r + k) : ℝ) - walkSum ω r) ≤ 2 * η * b := by
        push_cast at h2
        have hadd : ((r : ℝ) + k) / n * b = (r : ℝ) / n * b + (k : ℝ) / n * b := by ring
        rw [hadd] at h2
        have hknonneg : 0 ≤ (k : ℝ) / n * b := by positivity
        nlinarith
      push_cast
      calc
        ((walkSum ω (r + k) : ℝ) - walkSum ω r) ≤ 2 * η * b := hZ
        _ ≤ δ * b := mul_le_mul_of_nonneg_right (by
          dsimp [δ]
          have hn' : 0 ≤ 2 / (n : ℝ) := by positivity
          have hb' : 0 ≤ 1 / b := by positivity
          linarith) hb.le
  · have ht0' : 0 ≤ t := le_of_not_gt ht0
    have hlimit : linearJumpLimit t = 1 - t := by simp [linearJumpLimit, ht0']
    rw [hlimit]
    have hu : 0 ≤ n * jumpTimeChange c t :=
      mul_nonneg hnpos.le (by
        have h := (strictMono_jumpTimeChange hc0 hc1).monotone ht0'
        have hc : c ≤ jumpTimeChange c t := by simpa [jumpTimeChange_zero] using h
        exact hc0.le.trans hc)
    have huN : n * jumpTimeChange c t ≤ n := by
      nlinarith [mul_le_mul_of_nonneg_left hτmem.2 hnpos.le]
    rw [hvalue _ hu huN]
    set k : ℕ := ⌊n * jumpTimeChange c t⌋.toNat with hk
    have hf0 : 0 ≤ ⌊n * jumpTimeChange c t⌋ := Int.floor_nonneg.mpr hu
    have hkN : k ≤ n := by
      have hf : ⌊n * jumpTimeChange c t⌋ ≤ (n : ℤ) := by
        have h := (Int.floor_le (n * jumpTimeChange c t)).trans huN
        exact_mod_cast h
      exact Int.toNat_le.mpr hf
    have hck : n - r ≤ k := by
      have hτc : c ≤ jumpTimeChange c t := by
        have h := (strictMono_jumpTimeChange hc0 hc1).monotone ht0'
        simpa [jumpTimeChange_zero] using h
      have hmul : (n - r : ℕ) ≤ n * jumpTimeChange c t := by
        have hm := (div_le_iff₀ hnpos).mp (show c ≤ jumpTimeChange c t from hτc)
        dsimp [c] at hm
        nlinarith
      have hf : ((n - r : ℕ) : ℤ) ≤ ⌊n * jumpTimeChange c t⌋ := by
        rw [Int.le_floor]
        exact_mod_cast hmul
      have := Int.toNat_le_toNat hf
      simpa using this
    let l : ℕ := k - (n - r)
    have hrot := sum_take_rotate x (i := r) (k := k) (by omega) (by omega)
    rw [hxlen] at hrot
    have hform : ((x.rotate r).take k).sum = (x.take l).sum - (x.take r).sum - 1 := by
      rw [hrot]
      split_ifs with hcond
      · have heq : r + k = n := by omega
        have hl : l = 0 := by dsimp [l]; omega
        rw [hl]
        simp only [List.take_zero, List.sum_nil, zero_sub]
        have := hTn
        rw [← heq] at this
        omega
      · rw [hmem.2.2]
        dsimp [l]
        omega
    rw [hform, hT r (by omega), hT l (by omega)]
    have hlN : l ≤ n - 1 := by dsimp [l]; omega
    have happrox : |((walkSum ω l : ℝ) - walkSum ω r) -
        (((r : ℝ) - l) / n * b)| ≤ 2 * η * b := by
      have helic : ((walkSum ω l : ℝ) - walkSum ω r) - (((r : ℝ) - l) / n * b) =
          ((walkSum ω l : ℝ) + (l : ℝ) / n * b) -
            ((walkSum ω r : ℝ) + (r : ℝ) / n * b) := by ring
      rw [helic]
      calc
        |(walkSum ω l : ℝ) + (l : ℝ) / n * b -
          ((walkSum ω r : ℝ) + (r : ℝ) / n * b)| ≤
            |(walkSum ω l : ℝ) + (l : ℝ) / n * b| +
            |(walkSum ω r : ℝ) + (r : ℝ) / n * b| := abs_sub _ _
        _ ≤ η * b + η * b := add_le_add (E l hlN) hTrE
        _ = 2 * η * b := by ring
    have hrl : ((r : ℝ) - l) = (n : ℝ) - k := by
      dsimp [l]
      rw [Nat.cast_sub hck, Nat.cast_sub hrn.le]
      ring
    have hid : ((((walkSum ω l : ℤ) - walkSum ω r - 1 : ℤ) : ℝ) / b - (1 - t)) =
        (((walkSum ω l : ℝ) - walkSum ω r) - (((r : ℝ) - l) / n * b)) / b +
          (t - (k : ℝ) / n) - 1 / b := by
      push_cast
      rw [hrl]
      field_simp
      ring
    rw [hid]
    have hfloor := hfloor_dist (jumpTimeChange c t) hu huN
    change |jumpTimeChange c t - (k : ℝ) / n| ≤ 1 / n at hfloor
    have htime' : |t - (k : ℝ) / n| ≤ c + 1 / n := by
      calc
        |t - (k : ℝ) / n| ≤ |t - jumpTimeChange c t| +
            |jumpTimeChange c t - (k : ℝ) / n| := by
          calc
            |t - (k : ℝ) / n| = |(t - jumpTimeChange c t) +
                (jumpTimeChange c t - (k : ℝ) / n)| := congrArg abs (by ring)
            _ ≤ _ := abs_add_le _ _
        _ ≤ c + 1 / n := add_le_add
          (by simpa [abs_sub_comm] using abs_jumpTimeChange_sub hc0 hc1 ht) hfloor
    calc
      |(((walkSum ω l : ℝ) - walkSum ω r) - (((r : ℝ) - l) / n * b)) / b +
          (t - (k : ℝ) / n) - 1 / b| ≤
          |(((walkSum ω l : ℝ) - walkSum ω r) - (((r : ℝ) - l) / n * b)) / b| +
            |t - (k : ℝ) / n| + |1 / b| := by
              exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = |((walkSum ω l : ℝ) - walkSum ω r) - (((r : ℝ) - l) / n * b)| / b +
            |t - (k : ℝ) / n| + 1 / b := by
              rw [abs_div, abs_of_pos hb, abs_of_pos (one_div_pos.mpr hb)]
      _ ≤ 2 * η + (c + 1 / n) + 1 / b := by
              gcongr
              exact (div_le_iff₀ hb).2 (by simpa [mul_assoc] using happrox)
      _ ≤ δ := by
        dsimp [δ]
        have heq : 2 / (n : ℝ) = 2 * (1 / n) := by ring
        rw [heq]
        linarith

/-- The artificial paths are Skorokhod-close to the deterministic jump outside
an event of arbitrarily small probability. -/
theorem artificial_functional_bad_prob (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) {ε ζ : ℝ} (hε : 0 < ε) (hζ : 0 < ζ) :
    ∀ᶠ n : ℕ in atTop, artificialProb μ n {p : List ℤ |
      ¬ SkorokhodClose ε (rescaledPath p n (centering μ a n)) linearJumpLimit} ≤ ζ := by
  let ρ : ℝ := min (min (ε / 8) ζ) (1 / 32)
  have hρ : 0 < ρ := lt_min (lt_min (by positivity) hζ) (by norm_num)
  have hρε : ρ ≤ ε / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have hρζ : ρ ≤ ζ := (min_le_left _ _).trans (min_le_right _ _)
  have hρ32 : ρ ≤ 1 / 32 := min_le_right _ _
  have h4ρε : 4 * ρ < ε := by nlinarith
  have hbt := centering_tendsto_atTop μ hμ ha (ha.tendsto_atTop hμ)
  have hinvb : Tendsto (fun n : ℕ => 1 / centering μ a n) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hbt
  have hinvn : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have htwo : Tendsto (fun n : ℕ => 2 / (n : ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (2 : ℝ))).mul hinvn
    simpa [div_eq_mul_inv, mul_comm] using h
  have hδlim : Tendsto (fun n : ℕ =>
      4 * ρ + 2 / (n : ℝ) + 1 / centering μ a n) atTop (𝓝 (4 * ρ)) := by
    have h := (tendsto_const_nhds (x := 4 * ρ)).add (htwo.add hinvb)
    simpa [add_assoc] using h
  have hδε : ∀ᶠ n : ℕ in atTop,
      4 * ρ + 2 / (n : ℝ) + 1 / centering μ a n < ε :=
    hδlim.eventually (Iio_mem_nhds h4ρε)
  filter_upwards [maximal_weak_law μ hμ ha hρ, hδε,
    hbt.eventually_gt_atTop 0, eventually_ge_atTop (16 : ℕ)] with n hlaw hδ hb hn
  have hn2 : 2 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn16 : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hsmall : 2 * ρ + 1 / (n : ℝ) ≤ 1 / 4 := by
    have hninv : 1 / (n : ℝ) ≤ 1 / 16 := by
      apply one_div_le_one_div_of_le (by norm_num) hn16
    nlinarith
  set P := Measure.pi fun _ : Fin (n - 1) => μ.toMeasure with hP
  set O : Set (Fin (n - 1) → ℕ) := {ω | ∃ j : ℕ, j ≤ n - 1 ∧
    ρ * centering μ a n < |(walkSum ω j : ℝ) +
      (j : ℝ) / n * centering μ a n|} with hO
  have hOle : (P O).toReal ≤ ρ := hlaw (n - 1) (by omega)
  have hsub : {ω : Fin (n - 1) → ℕ | cumulativePath (artificialWord n ω) ∈ {p : List ℤ |
      ¬ SkorokhodClose ε (rescaledPath p n (centering μ a n)) linearJumpLimit}} ⊆ O := by
    intro ω hω
    by_contra hnot
    have hE : ∀ j : ℕ, j ≤ n - 1 → |(walkSum ω j : ℝ) +
        (j : ℝ) / n * centering μ a n| ≤ ρ * centering μ a n := by
      intro j hj
      by_contra h
      exact hnot ⟨j, hj, not_le.mp h⟩
    have hclose := artificial_skorokhodClose_of_walk_bounds hn2 ω hb hρ hsmall hE
    exact hω (skorokhodClose_mono hclose hδ.le)
  have hmeasure : artificialProb μ n {p : List ℤ |
      ¬ SkorokhodClose ε (rescaledPath p n (centering μ a n)) linearJumpLimit} ≤
        (P O).toReal :=
    ENNReal.toReal_mono (measure_ne_top P O) (measure_mono hsub)
  linarith

/-- Source `prop:W`, conditional on `thm:dTVLoc`. -/
theorem prop_W_of_dTVLoc (μ : PMF ℕ) (hμ : IsLocalCauchy μ) (hdtv : DTVLocConclusion μ)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (Law.sizeLaw μ n {t : PlaneTree |
      ¬ SkorokhodClose ε (rescaledPath t.dfsPath n (centering μ a n)) linearJumpLimit}).toReal)
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (Law.sizeLaw μ n {t : PlaneTree |
      ¬ SkorokhodClose ε (rescaledPath t.bfsPath n (centering μ a n)) linearJumpLimit}).toReal)
      atTop (𝓝 0) := by
  constructor
  · rw [tendsto_order]
    refine ⟨fun u hu => Eventually.of_forall fun n => lt_of_lt_of_le hu ENNReal.toReal_nonneg, ?_⟩
    intro u hu
    obtain ⟨hd, _⟩ := hdtv (u / 4) (by positivity)
    filter_upwards [hd, artificial_functional_bad_prob μ hμ ha (ζ := u / 4) hε (by positivity)] with n hdn harn
    let A : Set (List ℤ) := {p |
      ¬ SkorokhodClose ε (rescaledPath p n (centering μ a n)) linearJumpLimit}
    have hdn' := (abs_le.mp (hdn A)).2
    have hle : (Law.sizeLaw μ n {t : PlaneTree |
        ¬ SkorokhodClose ε (rescaledPath t.dfsPath n (centering μ a n))
          linearJumpLimit}).toReal ≤ artificialProb μ n A + u / 4 := by
      simpa [A, add_comm] using hdn'
    change (Law.sizeLaw μ n {t : PlaneTree |
      ¬ SkorokhodClose ε (rescaledPath t.dfsPath n (centering μ a n))
        linearJumpLimit}).toReal < u
    change artificialProb μ n A ≤ u / 4 at harn
    have hu2 : u / 4 + u / 4 = u / 2 := by ring
    linarith
  · rw [tendsto_order]
    refine ⟨fun u hu => Eventually.of_forall fun n => lt_of_lt_of_le hu ENNReal.toReal_nonneg, ?_⟩
    intro u hu
    obtain ⟨_, hb⟩ := hdtv (u / 4) (by positivity)
    filter_upwards [hb, artificial_functional_bad_prob μ hμ ha (ζ := u / 4) hε (by positivity)] with n hbn harn
    let A : Set (List ℤ) := {p |
      ¬ SkorokhodClose ε (rescaledPath p n (centering μ a n)) linearJumpLimit}
    have hbn' := (abs_le.mp (hbn A)).2
    have hle : (Law.sizeLaw μ n {t : PlaneTree |
        ¬ SkorokhodClose ε (rescaledPath t.bfsPath n (centering μ a n))
          linearJumpLimit}).toReal ≤ artificialProb μ n A + u / 4 := by
      simpa [A, add_comm] using hbn'
    change (Law.sizeLaw μ n {t : PlaneTree |
      ¬ SkorokhodClose ε (rescaledPath t.bfsPath n (centering μ a n))
        linearJumpLimit}).toReal < u
    change artificialProb μ n A ≤ u / 4 at harn
    have hu2 : u / 4 + u / 4 = u / 2 := by ring
    linarith

end CriticalTrees.Cauchy
