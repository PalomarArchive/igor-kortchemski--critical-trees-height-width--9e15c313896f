module

public import CriticalTrees.Cauchy.MaximalWeakLaw
public import CriticalTrees.Cauchy.ArtificialExcursion
public import CriticalTrees.Cauchy.ScaleKeyProofs
public import CriticalTrees.Law.Conditioned
public import CriticalTrees.Tree.BreadthFirst
public import CriticalTrees.Tree.DegreeBound
public import CriticalTrees.Walk.Path
public import CriticalTrees.Walk.Vervaat

/-! # Width of Cauchy trees from the total-variation approximation

Conditional providers for source `cor:width` and the width half of `thm:heightCauchy0`
(blueprint Lemmas 9, 10, equations (17)–(18)).  The total-variation approximation of
the exploration paths (`thm:dTVLoc`) is an explicit hypothesis `DTVLocConclusion`.

* Deterministic: the width is controlled by the BFS path (maximum value) and by the
  DFS path (maximal increment = maximal degree minus one).
* Probabilistic: the maximum and the maximal increment of the artificial excursion
  `Z⁽ⁿ⁾` are asymptotic to `b n`, from the maximal weak law.
* Transfer through `hdtv` and the scale comparison `lem_equiv`.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Cauchy

/-- The conclusion of the frozen `key_thm_dTVLoc`, quantified over all `ε > 0`. -/
def DTVLocConclusion (μ : PMF ℕ) : Prop := ∀ ε : ℝ, 0 < ε →
    (∀ᶠ n : ℕ in atTop, ∀ A : Set (List ℤ),
      |(Law.sizeLaw μ n {t : PlaneTree | t.dfsPath ∈ A}).toReal - artificialProb μ n A| ≤ ε) ∧
    (∀ᶠ n : ℕ in atTop, ∀ A : Set (List ℤ),
      |(Law.sizeLaw μ n {t : PlaneTree | t.bfsPath ∈ A}).toReal - artificialProb μ n A| ≤ ε)

/-- Paths with a value `x` such that `x + 1 ≥ (1 + δ) b` (a too wide queue). -/
def WidthUp (δ b : ℝ) : Set (List ℤ) := {p | ∃ x ∈ p, (1 + δ) * b ≤ (x : ℝ) + 1}

/-- Paths all of whose increments `y` satisfy `y + 1 ≤ (1 - δ) b` (small maximal degree). -/
def WidthLow (δ b : ℝ) : Set (List ℤ) :=
  {p | ∀ i : ℕ, i + 1 < p.length →
    (((p.getD (i + 1) 0 - p.getD i 0 : ℤ) : ℝ) + 1 ≤ (1 - δ) * b)}

/-! ### Deterministic path lemmas for trees -/

theorem cumulativePath_mem_widthLow_iff (xs : List ℤ) (δ b : ℝ) :
    cumulativePath xs ∈ WidthLow δ b ↔ ∀ y ∈ xs, (y : ℝ) + 1 ≤ (1 - δ) * b := by
  have key : ∀ i (hi : i < xs.length),
      (cumulativePath xs).getD (i + 1) 0 - (cumulativePath xs).getD i 0 = xs[i] := by
    intro i hi
    have hd := cumulativePath_succ xs i hi
    have g : ∀ (l : List ℤ) (i : ℕ) (h : i < l.length), l.getD i 0 = l[i] := by
      intro l i h; simp [List.getD_eq_getElem?_getD, h]
    rw [g _ _ (by simp; omega), g _ _ (by simp; omega)]
    omega
  constructor
  · intro h y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
    have := h i (by simpa using hi)
    rwa [key i hi] at this
  · intro h i hi
    have hi' : i < xs.length := by simpa using hi
    rw [key i hi']
    exact h _ (List.getElem_mem hi')

/-- A width deviation forces the BFS path into `WidthUp` or the DFS path into `WidthLow`. -/
theorem width_event_subset (t : PlaneTree) {ε b : ℝ} (hb : 0 < b)
    (h : ε ≤ |(t.width : ℝ) / b - 1|) :
    t.bfsPath ∈ WidthUp ε b ∨ t.dfsPath ∈ WidthLow ε b := by
  rcases le_abs'.mp h with h1 | h1
  · -- `width / b - 1 ≤ -ε`: the maximal degree is small
    right
    have hw : (t.width : ℝ) ≤ (1 - ε) * b := by
      have : (t.width : ℝ) / b ≤ 1 - ε := by linarith
      rwa [div_le_iff₀ hb] at this
    unfold PlaneTree.dfsPath
    rw [cumulativePath_mem_widthLow_iff]
    intro y hy
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hy
    have hdm : d ≤ t.maxDegree :=
      (PlaneTree.maxDegree_le_iff_forall_mem_degrees t t.maxDegree).mp le_rfl d hd
    have hdw : (d : ℝ) ≤ t.width := by
      exact_mod_cast hdm.trans (PlaneTree.maxDegree_le_width t)
    push_cast
    linarith
  · left
    have hw : (1 + ε) * b ≤ (t.width : ℝ) := by
      have : 1 + ε ≤ (t.width : ℝ) / b := by linarith
      rwa [le_div_iff₀ hb] at this
    have hsize : 0 < t.size := PlaneTree.size_pos t
    obtain ⟨i, hi, hsup⟩ := Finset.exists_mem_eq_sup (Finset.range t.size)
      ⟨0, Finset.mem_range.mpr hsize⟩ (fun i => (t.breadthFirstWalk i).toNat)
    have hi' : i < t.size := Finset.mem_range.mp hi
    have hwle := PlaneTree.width_le_maxBreadthFirstWalk_add_one t
    have hmax : t.maxBreadthFirstWalk = (t.breadthFirstWalk i).toNat := hsup
    have hnn := PlaneTree.breadthFirstWalk_nonneg hi'
    have hmem : t.breadthFirstWalk i ∈ t.bfsPath := by
      rw [← PlaneTree.bfsPath_getElem t i hi'.le]
      exact List.getElem_mem _
    refine ⟨_, hmem, ?_⟩
    have hcast : (((t.breadthFirstWalk i).toNat : ℕ) : ℤ) = t.breadthFirstWalk i :=
      Int.toNat_of_nonneg hnn
    have hw2 : (t.width : ℝ) ≤ ((t.breadthFirstWalk i).toNat : ℝ) + 1 := by
      have : t.width ≤ (t.breadthFirstWalk i).toNat + 1 := hmax ▸ hwle
      exact_mod_cast this
    have : (((t.breadthFirstWalk i).toNat : ℕ) : ℝ) = ((t.breadthFirstWalk i : ℤ) : ℝ) := by
      exact_mod_cast hcast
    linarith

/-! ### Deterministic path lemmas for the artificial excursion -/

theorem take_stepWord_sum {m : ℕ} (ω : Fin m → ℕ) (j : ℕ) (hj : j ≤ m) :
    ((stepWord ω).take j).sum = walkSum ω j := by
  induction j with
  | zero => simp [walkSum]
  | succ j ih =>
    have hjm : j < m := hj
    have hlen : j < (stepWord ω).length := by simpa [stepWord] using hjm
    rw [List.sum_take_succ _ _ hlen, ih (by omega)]
    have hget : (stepWord ω)[j] = (ω ⟨j, hjm⟩ : ℤ) - 1 := by simp [stepWord]
    rw [hget]
    unfold walkSum
    have hterm : ∀ i : Fin m, (if (i : ℕ) < j + 1 then ((ω i : ℤ) - 1) else 0) =
        (if (i : ℕ) < j then ((ω i : ℤ) - 1) else 0) +
          (if i = ⟨j, hjm⟩ then ((ω i : ℤ) - 1) else 0) := by
      intro i
      by_cases h1 : (i : ℕ) < j
      · have h2 : i ≠ ⟨j, hjm⟩ := fun h => by simp [h] at h1
        simp [h1, h2, show (i : ℕ) < j + 1 by omega]
      · by_cases h2 : i = ⟨j, hjm⟩
        · subst h2; simp
        · have h3 : ¬ (i : ℕ) < j + 1 := by
            intro h; apply h2; ext; simp only; omega
          simp [h1, h2, h3]
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib]
    simp

theorem append_mem_bridgeWords {n : ℕ} (hn : 1 ≤ n) (ω : Fin (n - 1) → ℕ)
    (hS : (stepWord ω).sum ≤ 0) :
    stepWord ω ++ [-1 - (stepWord ω).sum] ∈ bridgeWords n := by
  refine ⟨by simp [stepWord]; omega, ?_, by simp⟩
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
    omega
  · rw [List.mem_singleton.mp h]; omega

theorem artificialWord_eq_vervaat {n : ℕ} (ω : Fin (n - 1) → ℕ)
    (hmem : stepWord ω ++ [-1 - (stepWord ω).sum] ∈ bridgeWords n) :
    artificialWord n ω = vervaatWord ⟨_, hmem⟩ := by
  unfold artificialWord
  simp only [hmem, ↓reduceDIte]

/-- Maximum and maximal increment of the artificial excursion on the event that the walk
stays within `ε b` of the line `-(j/n) b`. -/
theorem artificial_path_bounds {n : ℕ} (hn : 2 ≤ n) (ω : Fin (n - 1) → ℕ) {b ε : ℝ}
    (hb : 0 < b) (hε : 0 < ε) (hε4 : ε ≤ 1 / 4)
    (E : ∀ j : ℕ, j ≤ n - 1 → |(walkSum ω j : ℝ) + (j : ℝ) / n * b| ≤ ε * b) :
    (∀ x ∈ cumulativePath (artificialWord n ω), (x : ℝ) ≤ (1 + 2 * ε) * b) ∧
    ∃ y ∈ artificialWord n ω, (1 - 1 / (n : ℝ) - ε) * b ≤ (y : ℝ) + 1 := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hcastm : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  -- bounds on the walk
  have hSup : ∀ j, j ≤ n - 1 → (walkSum ω j : ℝ) ≤ ε * b := by
    intro j hj
    have h := (abs_le.mp (E j hj)).2
    have : 0 ≤ (j : ℝ) / n * b := by positivity
    linarith
  have hSlow : ∀ j, j ≤ n - 1 → -((1 + ε) * b) ≤ (walkSum ω j : ℝ) := by
    intro j hj
    have h := (abs_le.mp (E j hj)).1
    have hjn : (j : ℝ) / n ≤ 1 := by
      rw [div_le_one hnpos]; exact_mod_cast (by omega : j ≤ n)
    have : (j : ℝ) / n * b ≤ b := by nlinarith
    linarith
  have hfrac : (1 : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) / n := by
    rw [hcastm, le_div_iff₀ hnpos]; linarith
  have hSm : (walkSum ω (n - 1) : ℝ) ≤ -(((n - 1 : ℕ) : ℝ) / n * b) + ε * b := by
    have h := (abs_le.mp (E (n - 1) le_rfl)).2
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
    have h1 : (walkSum ω (n - 1) : ℝ) ≤ 0 := by
      have : (1 : ℝ) / 2 * b ≤ ((n - 1 : ℕ) : ℝ) / n * b := mul_le_mul_of_nonneg_right hfrac hb.le
      nlinarith
    exact_mod_cast h1
  have hmem := append_mem_bridgeWords (by omega) ω hS0
  set x : List ℤ := stepWord ω ++ [-1 - (stepWord ω).sum] with hx
  have hxlen : x.length = n := hmem.1
  have hZ : artificialWord n ω = x.rotate (vervaatIndex ⟨x, hmem⟩).val := by
    rw [artificialWord_eq_vervaat ω hmem]; rfl
  set r : ℕ := (vervaatIndex ⟨x, hmem⟩).val with hr
  have hrn : r < n := (vervaatIndex ⟨x, hmem⟩).isLt
  have hT : ∀ j, j ≤ n - 1 → (x.take j).sum = walkSum ω j := by
    intro j hj
    rw [hx, List.take_append_of_le_length (by simp [stepWord]; omega)]
    exact take_stepWord_sum ω j (by omega)
  have hTn : (x.take n).sum = -1 := by
    rw [← hxlen, List.take_length]; exact hmem.2.2
  have hTup : ∀ j, j ≤ n → ((x.take j).sum : ℝ) ≤ ε * b := by
    intro j hj
    by_cases hjn : j ≤ n - 1
    · rw [hT j hjn]; exact hSup j hjn
    · have : j = n := by omega
      subst this
      rw [hTn]; push_cast; nlinarith
  have hTr : -((1 + ε) * b) ≤ ((x.take r).sum : ℝ) := by
    rw [hT r (by omega)]; exact hSlow r (by omega)
  refine ⟨?_, ?_⟩
  · intro p hp
    rw [hZ] at hp
    unfold cumulativePath at hp
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hp
    have hkn : (k : ℕ) ≤ n := by
      have := k.isLt
      have h2 := List.length_rotate x r
      omega
    have hform := sum_take_rotate x (i := r) (k := k) (by omega) (by omega)
    rw [hmem.2.2, hxlen] at hform
    rw [hform]
    split_ifs with hk
    · have h1 := hTup (r + k) (by omega)
      simp only [Int.cast_sub]
      linarith
    · have h2 := hTup (k - (n - r)) (by omega)
      simp only [Int.cast_sub, Int.cast_add, Int.cast_neg, Int.cast_one]
      linarith
  · refine ⟨-1 - (stepWord ω).sum, ?_, ?_⟩
    · rw [hZ, List.mem_rotate, hx]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    · rw [hsumS]
      push_cast
      have : (1 : ℝ) - 1 / n = ((n - 1 : ℕ) : ℝ) / n := by
        rw [hcastm]; field_simp
      rw [this]
      linarith

/-! ### The probabilistic estimate for `Z⁽ⁿ⁾` -/

/-- Lemma 10: with probability tending to one, `max Z⁽ⁿ⁾ ≤ (1 + δ) b n` and the maximal
increment of `Z⁽ⁿ⁾` is at least `(1 - δ) b n`. -/
theorem artificial_width_prob (μ : PMF ℕ) (hμ : IsLocalCauchy μ) {a : ℕ → ℝ}
    (ha : IsStepQuantile μ a) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      artificialProb μ n (WidthUp δ (centering μ a n)) ≤ η ∧
      artificialProb μ n (WidthLow δ (centering μ a n)) ≤ η := by
  set ε₀ : ℝ := min (min (δ / 4) η) (1 / 4) with hε₀
  have hε0pos : 0 < ε₀ := lt_min (lt_min (by positivity) hη) (by norm_num)
  have hε0δ : ε₀ ≤ δ / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hε0η : ε₀ ≤ η := (min_le_left _ _).trans (min_le_right _ _)
  have hε04 : ε₀ ≤ 1 / 4 := min_le_right _ _
  have hbt := centering_tendsto_atTop μ hμ ha (ha.tendsto_atTop hμ)
  filter_upwards [maximal_weak_law μ hμ ha hε0pos, hbt.eventually_gt_atTop (2 / δ),
    eventually_gt_atTop (max 2 ⌈2 / δ⌉₊)] with n hlaw hb hn
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn.le
  have hnc : ⌈2 / δ⌉₊ < n := (le_max_right _ _).trans_lt hn
  have hbpos : 0 < centering μ a n := lt_trans (by positivity) hb
  have hnR : 2 / δ < (n : ℝ) := by
    have := Nat.le_ceil (2 / δ)
    have h2 : (⌈2 / δ⌉₊ : ℝ) < n := by exact_mod_cast hnc
    linarith
  have hinv : 1 / (n : ℝ) < δ / 2 := by
    have hnpos : (0 : ℝ) < n := lt_trans (by positivity) hnR
    rw [div_lt_iff₀ hnpos]
    have := (div_lt_iff₀ hδ).mp hnR
    nlinarith
  set b := centering μ a n with hbdef
  set P := Measure.pi fun _ : Fin (n - 1) => μ.toMeasure with hP
  set O : Set (Fin (n - 1) → ℕ) := {ω | ∃ j : ℕ, j ≤ n - 1 ∧ ε₀ * b <
    |(walkSum ω j : ℝ) + (j : ℝ) / n * b|} with hO
  have hOle : (P O).toReal ≤ ε₀ := hlaw (n - 1) (by omega)
  have hsub : ∀ S : Set (List ℤ),
      (∀ ω : Fin (n - 1) → ℕ, ω ∉ O → cumulativePath (artificialWord n ω) ∉ S) →
      artificialProb μ n S ≤ η := by
    intro S hS
    have hss : {ω : Fin (n - 1) → ℕ | cumulativePath (artificialWord n ω) ∈ S} ⊆ O := by
      intro ω hω
      by_contra hno
      exact hS ω hno hω
    have : artificialProb μ n S ≤ (P O).toReal :=
      ENNReal.toReal_mono (measure_ne_top P O) (measure_mono hss)
    linarith
  have hE : ∀ ω : Fin (n - 1) → ℕ, ω ∉ O →
      ∀ j : ℕ, j ≤ n - 1 → |(walkSum ω j : ℝ) + (j : ℝ) / n * b| ≤ ε₀ * b := by
    intro ω hω j hj
    by_contra h
    exact hω ⟨j, hj, not_le.mp h⟩
  refine ⟨hsub _ ?_, hsub _ ?_⟩
  · intro ω hω hmem
    obtain ⟨hmax, y, hy, hyb⟩ := artificial_path_bounds hn2 ω hbpos hε0pos hε04 (hE ω hω)
    obtain ⟨x, hx, hxb⟩ := hmem
    have h1 := hmax x hx
    have h2 : ε₀ * b ≤ δ / 4 * b := mul_le_mul_of_nonneg_right hε0δ hbpos.le
    have h3 : 2 < δ * b := by
      have := (div_lt_iff₀ hδ).mp hb
      linarith
    nlinarith
  · intro ω hω hmem
    obtain ⟨hmax, y, hy, hyb⟩ := artificial_path_bounds hn2 ω hbpos hε0pos hε04 (hE ω hω)
    have h1 := (cumulativePath_mem_widthLow_iff _ δ b).mp hmem y hy
    have h2 : ε₀ * b ≤ δ / 4 * b := mul_le_mul_of_nonneg_right hε0δ hbpos.le
    have h3 : 1 / (n : ℝ) * b ≤ δ / 2 * b := mul_le_mul_of_nonneg_right hinv.le hbpos.le
    nlinarith

/-! ### Transfer through the total-variation approximation -/

theorem sizeLaw_ne_top (μ : PMF ℕ) (n : ℕ) (A : Set PlaneTree) : Law.sizeLaw μ n A ≠ ⊤ := by
  by_cases h : Law.sizeMass μ n = 0
  · rw [Law.sizeLaw_eq_zero h]; simp
  · haveI := Law.isProbabilityMeasure_sizeLaw μ (n := n) (pos_iff_ne_zero.mpr h)
    exact measure_ne_top _ _

/-- Generic transfer: a scale `c` for which `Z⁽ⁿ⁾` has the right maximum and maximal
increment gives the width limit for the trees. -/
theorem width_tendsto_of_artificial (μ : PMF ℕ) (hdtv : DTVLocConclusion μ) {c : ℕ → ℝ}
    (hcpos : ∀ᶠ n : ℕ in atTop, 0 < c n)
    (hart : ∀ δ : ℝ, 0 < δ → ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
      artificialProb μ n (WidthUp δ (c n)) ≤ η ∧ artificialProb μ n (WidthLow δ (c n)) ≤ η)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (Law.sizeLaw μ n
      {t : PlaneTree | ε ≤ |(t.width : ℝ) / c n - 1|}).toReal) atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun n => lt_of_lt_of_le ha ENNReal.toReal_nonneg, ?_⟩
  intro a ha
  have hη : 0 < a / 5 := by positivity
  obtain ⟨hd, hb⟩ := hdtv (a / 5) hη
  filter_upwards [hd, hb, hcpos, hart ε hε (a / 5) hη] with n hdn hbn hcn harn
  set S := Law.sizeLaw μ n with hS
  have hsub : {t : PlaneTree | ε ≤ |(t.width : ℝ) / c n - 1|} ⊆
      {t : PlaneTree | t.bfsPath ∈ WidthUp ε (c n)} ∪
        {t : PlaneTree | t.dfsPath ∈ WidthLow ε (c n)} := by
    intro t ht
    exact width_event_subset t hcn ht
  have h1 : S {t : PlaneTree | ε ≤ |(t.width : ℝ) / c n - 1|} ≤
      S {t : PlaneTree | t.bfsPath ∈ WidthUp ε (c n)} +
        S {t : PlaneTree | t.dfsPath ∈ WidthLow ε (c n)} :=
    (measure_mono hsub).trans (measure_union_le _ _)
  have h2 := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨sizeLaw_ne_top μ n _, sizeLaw_ne_top μ n _⟩) h1
  rw [ENNReal.toReal_add (sizeLaw_ne_top μ n _) (sizeLaw_ne_top μ n _)] at h2
  have h3 := (abs_le.mp (hbn (WidthUp ε (c n)))).2
  have h4 := (abs_le.mp (hdn (WidthLow ε (c n)))).2
  linarith [harn.1, harn.2]

/-- Source `cor:width` (the frozen `key_cor_width`), conditional on `thm:dTVLoc`. -/
theorem cor_width_of_dTVLoc (μ : PMF ℕ) (hμ : IsLocalCauchy μ) (hdtv : DTVLocConclusion μ)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (Law.sizeLaw μ n
      {t : PlaneTree | ε ≤ |(t.width : ℝ) / centering μ a n - 1|}).toReal) atTop (𝓝 0) :=
  width_tendsto_of_artificial μ hdtv
    ((centering_tendsto_atTop μ hμ ha (ha.tendsto_atTop hμ)).eventually_gt_atTop 0)
    (fun _ hδ _ hη => artificial_width_prob μ hμ ha hδ hη) hε

/-- Width half of source `thm:heightCauchy0` (the width conjunct of `key_thm_heightCauchy`),
conditional on `thm:dTVLoc`. -/
theorem heightCauchy_width_of_dTVLoc (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    (hdtv : DTVLocConclusion μ) {a : ℕ → ℝ} (ha : IsOffspringQuantile μ a) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (Law.sizeLaw μ n
      {t : PlaneTree | ε ≤ |(t.width : ℝ) / widthScale μ a n - 1|}).toReal) atTop (𝓝 0) := by
  set a'' : ℕ → ℝ := fun n => a n - 1 with ha''def
  have ha'' : IsStepQuantile μ a'' := by
    refine ha.congr fun n => ?_
    simp only [ha''def]
    rw [stepTail_eq_offspringTail, sub_add_cancel]
  have hρ := (lem_equiv μ hμ ha'' ha).2.1
  have hcpos := (centering_tendsto_atTop μ hμ ha'' (ha''.tendsto_atTop hμ)).eventually_gt_atTop 0
  set η : ℝ := min (ε / 4) (1 / 2) with hηdef
  have hηpos : 0 < η := lt_min (by positivity) (by norm_num)
  have hηε : η ≤ ε / 4 := min_le_left _ _
  have hη2 : η ≤ 1 / 2 := min_le_right _ _
  have hρev := hρ.eventually (Metric.ball_mem_nhds (1 : ℝ) hηpos)
  have hmain := cor_width_of_dTVLoc μ hμ hdtv ha'' (half_pos hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmain
    (Eventually.of_forall fun n => ENNReal.toReal_nonneg) ?_
  filter_upwards [hρev, hcpos] with n hρn hcn
  have hρn' : |centering μ a'' n / widthScale μ a n - 1| < η := by
    simpa [Real.dist_eq] using hρn
  set c := centering μ a'' n with hc
  set s := widthScale μ a n with hs
  set ρ := c / s with hρdef
  have hρlo : 1 / 2 < ρ := by
    have := (abs_lt.mp hρn').1; linarith
  have hρhi : ρ < 3 / 2 := by
    have := (abs_lt.mp hρn').2; linarith
  have hs0 : s ≠ 0 := by
    intro h0
    rw [hρdef, h0, div_zero] at hρlo
    linarith
  apply ENNReal.toReal_mono (sizeLaw_ne_top μ n _)
  apply measure_mono
  intro t ht
  simp only [Set.mem_ofPred_eq] at ht ⊢
  by_contra hno
  push Not at hno
  set u : ℝ := (t.width : ℝ) / c with hu
  have hws : (t.width : ℝ) / s = u * ρ := by
    rw [hu, hρdef]; field_simp
  rw [hws] at ht
  have e1 : u * ρ - 1 = (u - 1) * ρ + (ρ - 1) := by ring
  have e2 : |(u - 1) * ρ| ≤ ε / 2 * (3 / 2) := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < ρ)]
    exact mul_le_mul hno.le hρhi.le (by linarith) (by positivity)
  have e3 := abs_add_le ((u - 1) * ρ) (ρ - 1)
  rw [← e1] at e3
  have := hρn'.le
  linarith

end CriticalTrees.Cauchy
