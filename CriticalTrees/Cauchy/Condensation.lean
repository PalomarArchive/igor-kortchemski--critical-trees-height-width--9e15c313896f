module

public import CriticalTrees.Cauchy.DTVLocProof
public import CriticalTrees.Tree.DegreeBound
public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.Count
import Mathlib.Tactic

/-! # Condensation in size-conditioned Cauchy trees

The largest and second-largest outdegrees are read from the increments of the DFS
path.  Their limits are transferred from the artificial excursion through `thm:dTVLoc`.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Cauchy

/-- The second-largest outdegree, with multiplicity. -/
noncomputable def secondMaxDegree (t : PlaneTree) : ℕ :=
  (t.degrees.mergeSort (· ≥ ·)).getD 1 0

end CriticalTrees.Cauchy

namespace CriticalTrees.PlaneTree

/-- Dot-notation alias for the second-largest outdegree. -/
noncomputable def secondMaxDegree (t : PlaneTree) : ℕ :=
  CriticalTrees.Cauchy.secondMaxDegree t

end CriticalTrees.PlaneTree

namespace CriticalTrees.Cauchy

/-- Increments between successive values of a path. -/
def pathIncrements (p : List ℤ) : List ℤ :=
  (List.range (p.length - 1)).map (fun i => p.getD (i + 1) 0 - p.getD i 0)

/-- Paths having an increment whose associated degree is at least `c`. -/
def DegreeUp (c : ℝ) : Set (List ℤ) :=
  {p | ∃ y ∈ pathIncrements p, c ≤ (y : ℝ) + 1}

/-- Paths having at least two increments whose associated degrees are at least `c`. -/
def DegreeTwo (c : ℝ) : Set (List ℤ) :=
  {p | 2 ≤ (pathIncrements p).countP (fun y : ℤ => decide (c ≤ (y : ℝ) + 1))}

@[simp] theorem pathIncrements_cumulativePath (xs : List ℤ) :
    pathIncrements (cumulativePath xs) = xs := by
  have key : ∀ i (hi : i < xs.length),
      (cumulativePath xs).getD (i + 1) 0 - (cumulativePath xs).getD i 0 = xs[i] := by
    intro i hi
    have hd := cumulativePath_succ xs i hi
    have g : ∀ (l : List ℤ) (i : ℕ) (h : i < l.length), l.getD i 0 = l[i] := by
      intro l i h
      simp [List.getD_eq_getElem?_getD, h]
    rw [g _ _ (by simp; omega), g _ _ (by simp; omega)]
    omega
  apply List.ext_getElem
  · simp [pathIncrements]
  · intro i hi₁ hi₂
    have hi : i < xs.length := by simpa [pathIncrements] using hi₁
    simp only [pathIncrements, List.getElem_map, List.getElem_range]
    exact key i hi

@[simp] theorem cumulativePath_mem_degreeUp_iff (xs : List ℤ) (c : ℝ) :
    cumulativePath xs ∈ DegreeUp c ↔ ∃ y ∈ xs, c ≤ (y : ℝ) + 1 := by
  simp [DegreeUp]

@[simp] theorem cumulativePath_mem_degreeTwo_iff (xs : List ℤ) (c : ℝ) :
    cumulativePath xs ∈ DegreeTwo c ↔
      2 ≤ xs.countP (fun y : ℤ => decide (c ≤ (y : ℝ) + 1)) := by
  simp [DegreeTwo]

/-- The maximum degree occurs in the DFS degree list. -/
theorem maxDegree_mem_degrees (t : PlaneTree) : t.maxDegree ∈ t.degrees := by
  classical
  by_contra hm
  have hlt : ∀ d ∈ t.degrees, d < t.maxDegree := by
    intro d hd
    exact lt_of_le_of_ne
      ((PlaneTree.maxDegree_le_iff_forall_mem_degrees t t.maxDegree).mp le_rfl d hd)
      (fun h => hm (h ▸ hd))
  have hne : t.degrees ≠ [] := by
    intro h
    have hl := congrArg List.length h
    simp only [PlaneTree.length_degrees, List.length_nil] at hl
    have := PlaneTree.size_pos t
    omega
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hne
  have hmpos : 0 < t.maxDegree := (Nat.zero_le d).trans_lt (hlt d hd)
  have hle : t.maxDegree ≤ t.maxDegree - 1 :=
    (PlaneTree.maxDegree_le_iff_forall_mem_degrees t (t.maxDegree - 1)).mpr
      (fun d hd => by have := hlt d hd; omega)
  omega

/-- A normalized maximum-degree deviation gives a path degree event. -/
theorem maxDegree_event_subset (t : PlaneTree) {ε b : ℝ} (hb : 0 < b)
    (h : ε ≤ |(t.maxDegree : ℝ) / b - 1|) :
    t.dfsPath ∈ DegreeUp ((1 + ε) * b) ∨ t.dfsPath ∈ WidthLow ε b := by
  rcases le_abs'.mp h with hlow | hup
  · right
    have hm : (t.maxDegree : ℝ) ≤ (1 - ε) * b := by
      have : (t.maxDegree : ℝ) / b ≤ 1 - ε := by linarith
      rwa [div_le_iff₀ hb] at this
    unfold PlaneTree.dfsPath
    rw [cumulativePath_mem_widthLow_iff]
    intro y hy
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hy
    have hdm : d ≤ t.maxDegree :=
      (PlaneTree.maxDegree_le_iff_forall_mem_degrees t t.maxDegree).mp le_rfl d hd
    have hreal : (d : ℝ) ≤ t.maxDegree := by exact_mod_cast hdm
    push_cast
    linarith
  · left
    have hm : (1 + ε) * b ≤ (t.maxDegree : ℝ) := by
      have : 1 + ε ≤ (t.maxDegree : ℝ) / b := by linarith
      rwa [le_div_iff₀ hb] at this
    unfold PlaneTree.dfsPath
    rw [cumulativePath_mem_degreeUp_iff]
    refine ⟨(t.maxDegree : ℤ) - 1, ?_, ?_⟩
    · exact List.mem_map.mpr ⟨t.maxDegree, maxDegree_mem_degrees t, rfl⟩
    · push_cast
      simpa using hm

private theorem two_le_countP_cast_of_sorted {l : List ℕ} (hl : l.SortedGE)
    {c : ℝ} (hc : 0 < c) (hsecond : c ≤ (l.getD 1 0 : ℝ)) :
    2 ≤ l.countP (fun d : ℕ => decide (c ≤ (d : ℝ))) := by
  cases l with
  | nil => simp at hsecond; linarith
  | cons a l =>
    cases l with
    | nil => simp at hsecond; linarith
    | cons b l =>
      have hba : b ≤ a := (List.sortedGE_cons.mp hl).1 b (by simp)
      have hb : c ≤ (b : ℝ) := by simpa using hsecond
      have ha : c ≤ (a : ℝ) := hb.trans (by exact_mod_cast hba)
      simp [ha, hb]

/-- A lower bound on the second-largest degree gives two large DFS increments. -/
theorem secondMaxDegree_mem_degreeTwo (t : PlaneTree) {c : ℝ} (hc : 0 < c)
    (h : c ≤ (secondMaxDegree t : ℝ)) : t.dfsPath ∈ DegreeTwo c := by
  let s := t.degrees.mergeSort (· ≥ ·)
  have hs : s.SortedGE := List.sortedGE_mergeSort
  have hcount : 2 ≤ s.countP (fun d : ℕ => decide (c ≤ (d : ℝ))) :=
    two_le_countP_cast_of_sorted hs hc h
  have hperm := List.mergeSort_perm t.degrees (· ≥ ·)
  have hdegrees : 2 ≤ t.degrees.countP (fun d : ℕ => decide (c ≤ (d : ℝ))) := by
    rwa [hperm.countP_eq] at hcount
  unfold PlaneTree.dfsPath
  rw [cumulativePath_mem_degreeTwo_iff]
  unfold PlaneTree.increments
  rw [List.countP_map]
  simpa only [Function.comp_def, Int.cast_sub, Int.cast_natCast, Int.cast_one,
    sub_add_cancel] using hdegrees

/-- A normalized second-degree deviation gives a path event. -/
theorem secondMaxDegree_event_subset (t : PlaneTree) {ε b : ℝ} (hb : 0 < b)
    (hε : 0 < ε) (h : ε ≤ (secondMaxDegree t : ℝ) / b) :
    t.dfsPath ∈ DegreeTwo (ε * b) := by
  apply secondMaxDegree_mem_degreeTwo t (mul_pos hε hb)
  exact (le_div_iff₀ hb).mp h


/-! ### Artificial excursion estimates -/

private theorem artificial_step_bounds {n : ℕ} (hn : 2 ≤ n) (ω : Fin (n - 1) → ℕ)
    {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) (hε4 : ε ≤ 1 / 4)
    (E : ∀ j : ℕ, j ≤ n - 1 → |(walkSum ω j : ℝ) + (j : ℝ) / n * b| ≤ ε * b) :
    ∃ r : ℕ, artificialWord n ω =
      (stepWord ω ++ [-1 - (stepWord ω).sum]).rotate r ∧
    (∀ y ∈ stepWord ω, (y : ℝ) + 1 ≤ 2 * ε * b + 1) ∧
    (((-1 - (stepWord ω).sum : ℤ) : ℝ) + 1 ≤ (1 + ε) * b) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hcastm : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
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
    have hhalf : (1 : ℝ) / 2 * b ≤ ((n - 1 : ℕ) : ℝ) / n * b :=
      mul_le_mul_of_nonneg_right hfrac hb.le
    have h := (abs_le.mp (E (n - 1) le_rfl)).2
    have heps : ε * b ≤ (1 : ℝ) / 4 * b :=
      mul_le_mul_of_nonneg_right hε4 hb.le
    have hreal : (walkSum ω (n - 1) : ℝ) ≤ 0 := by nlinarith
    exact_mod_cast hreal
  have hmem := append_mem_bridgeWords (by omega) ω hS0
  have hZ : artificialWord n ω =
      (stepWord ω ++ [-1 - (stepWord ω).sum]).rotate (vervaatIndex ⟨_, hmem⟩).val := by
    rw [artificialWord_eq_vervaat ω hmem]
    rfl
  refine ⟨(vervaatIndex ⟨_, hmem⟩).val, hZ, ?_, ?_⟩
  · intro y hy
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
    have hnext : walkSum ω ((i : ℕ) + 1) =
        walkSum ω i + ((ω i : ℤ) - 1) := by
      rw [← take_stepWord_sum ω ((i : ℕ) + 1) (by omega)]
      have hlen : (i : ℕ) < (stepWord ω).length := by simp [stepWord]
      rw [List.sum_take_succ _ _ hlen, take_stepWord_sum ω i (by omega)]
      simp [stepWord]
    have hnextR := congrArg (fun z : ℤ => (z : ℝ)) hnext
    simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_one] at hnextR
    have hi0 := abs_le.mp (E i (by omega))
    have hi1 := abs_le.mp (E ((i : ℕ) + 1) (by omega))
    have hnonneg : 0 ≤ b / (n : ℝ) := div_nonneg hb.le hnpos.le
    have hfrac : ((i : ℝ) + 1) / n * b - (i : ℝ) / n * b = b / n := by
      field_simp
      ring
    push_cast
    push_cast at hi0 hi1
    linarith [hi0.1, hi1.2]
  · rw [hsumS]
    have h := (abs_le.mp (E (n - 1) le_rfl)).1
    have hfrac : ((n - 1 : ℕ) : ℝ) / n ≤ 1 := by
      rw [div_le_one hnpos]
      exact_mod_cast (by omega : n - 1 ≤ n)
    have hmul : ((n - 1 : ℕ) : ℝ) / n * b ≤ b := by
      simpa using mul_le_mul_of_nonneg_right hfrac hb.le
    have hid : (((-1 - walkSum ω (n - 1) : ℤ) : ℝ) + 1) =
        -(walkSum ω (n - 1) : ℝ) := by push_cast; ring
    rw [hid]
    linarith

/-- The artificial excursion has neither an overly large degree nor two degrees of
order `δ * b`, outside an event of probability at most `η`. -/
theorem artificial_degree_prob (μ : PMF ℕ) (hμ : IsLocalCauchy μ) {a : ℕ → ℝ}
    (ha : IsStepQuantile μ a) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      artificialProb μ n (DegreeUp ((1 + δ) * centering μ a n)) ≤ η ∧
      artificialProb μ n (DegreeTwo (δ * centering μ a n)) ≤ η := by
  set ε₀ : ℝ := min (min (δ / 4) η) (1 / 4) with hε₀
  have hε0pos : 0 < ε₀ := lt_min (lt_min (by positivity) hη) (by norm_num)
  have hε0δ : ε₀ ≤ δ / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hε0η : ε₀ ≤ η := (min_le_left _ _).trans (min_le_right _ _)
  have hε04 : ε₀ ≤ 1 / 4 := min_le_right _ _
  have hbt := centering_tendsto_atTop μ hμ ha (ha.tendsto_atTop hμ)
  filter_upwards [maximal_weak_law μ hμ ha hε0pos, hbt.eventually_gt_atTop (2 / δ),
    eventually_gt_atTop (2 : ℕ)] with n hlaw hb hn
  have hn2 : 2 ≤ n := hn.le
  have hbpos : 0 < centering μ a n := lt_trans (by positivity) hb
  have hone : 1 < δ / 2 * centering μ a n := by
    have := (div_lt_iff₀ hδ).mp hb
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
  have heps : 2 * ε₀ * b ≤ δ / 2 * b := by nlinarith [mul_le_mul_of_nonneg_right hε0δ hbpos.le]
  refine ⟨hsub _ ?_, hsub _ ?_⟩
  · intro ω hω hmem
    obtain ⟨r, hZ, hstep, hjump⟩ := artificial_step_bounds hn2 ω hbpos hε0pos hε04 (hE ω hω)
    rw [cumulativePath_mem_degreeUp_iff, hZ] at hmem
    obtain ⟨y, hy, hyb⟩ := hmem
    have hy' : y ∈ stepWord ω ++ [-1 - (stepWord ω).sum] := List.mem_rotate.mp hy
    rcases List.mem_append.mp hy' with hy | hy
    · have h1 := hstep y hy
      nlinarith
    · have hyEq := List.mem_singleton.mp hy
      rw [hyEq] at hyb
      have h2 : ε₀ * b ≤ δ * b := mul_le_mul_of_nonneg_right (by linarith) hbpos.le
      nlinarith
  · intro ω hω hmem
    obtain ⟨r, hZ, hstep, hjump⟩ := artificial_step_bounds hn2 ω hbpos hε0pos hε04 (hE ω hω)
    rw [cumulativePath_mem_degreeTwo_iff, hZ] at hmem
    rw [(List.rotate_perm _ _).countP_eq] at hmem
    have hzero : (stepWord ω).countP
        (fun y : ℤ => decide (δ * b ≤ (y : ℝ) + 1)) = 0 := by
      rw [List.countP_eq_zero]
      intro y hy hp
      have h1 := hstep y hy
      simp only [decide_eq_true_eq] at hp
      nlinarith
    rw [List.countP_append, hzero] at hmem
    have hle := List.countP_le_length
      (l := [-1 - (stepWord ω).sum])
      (p := fun y : ℤ => decide (δ * b ≤ (y : ℝ) + 1))
    simp only [List.length_singleton] at hle
    omega



/-! ### Transfer to conditioned trees -/

/-- The maximal degree of a size-conditioned Cauchy tree is asymptotic to the centering. -/
theorem maxDegree_div_centering (μ : PMF ℕ) (hμ : IsLocalCauchy μ) {a : ℕ → ℝ}
    (ha : IsStepQuantile μ a) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (Law.sizeLaw μ n
      {t : PlaneTree | ε ≤ |(t.maxDegree : ℝ) / centering μ a n - 1|}).toReal) atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun q hq => Eventually.of_forall fun n =>
    lt_of_lt_of_le hq ENNReal.toReal_nonneg, ?_⟩
  intro q hq
  have hη : 0 < q / 5 := by positivity
  obtain ⟨hd, _⟩ := dTVLocConclusion_of_localCauchy μ hμ (q / 5) hη
  have hcpos := (centering_tendsto_atTop μ hμ ha
    (ha.tendsto_atTop hμ)).eventually_gt_atTop 0
  filter_upwards [hd, hcpos, artificial_degree_prob μ hμ ha hε hη,
    (artificial_width_prob μ hμ ha hε hη).mono fun n h => h.2] with n hdn hcn hdeg hlow
  set S := Law.sizeLaw μ n with hS
  have hsub : {t : PlaneTree | ε ≤ |(t.maxDegree : ℝ) / centering μ a n - 1|} ⊆
      {t : PlaneTree | t.dfsPath ∈ DegreeUp ((1 + ε) * centering μ a n)} ∪
        {t : PlaneTree | t.dfsPath ∈ WidthLow ε (centering μ a n)} := by
    intro t ht
    exact maxDegree_event_subset t hcn ht
  have h1 : S {t : PlaneTree | ε ≤ |(t.maxDegree : ℝ) / centering μ a n - 1|} ≤
      S {t : PlaneTree | t.dfsPath ∈ DegreeUp ((1 + ε) * centering μ a n)} +
        S {t : PlaneTree | t.dfsPath ∈ WidthLow ε (centering μ a n)} :=
    (measure_mono hsub).trans (measure_union_le _ _)
  have h2 := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨sizeLaw_ne_top μ n _, sizeLaw_ne_top μ n _⟩) h1
  rw [ENNReal.toReal_add (sizeLaw_ne_top μ n _) (sizeLaw_ne_top μ n _)] at h2
  have h3 := (abs_le.mp (hdn (DegreeUp ((1 + ε) * centering μ a n)))).2
  have h4 := (abs_le.mp (hdn (WidthLow ε (centering μ a n)))).2
  have hu : (S {t : PlaneTree |
      t.dfsPath ∈ DegreeUp ((1 + ε) * centering μ a n)}).toReal ≤ 2 * q / 5 := by
    linarith [h3, hdeg.1]
  have hl : (S {t : PlaneTree |
      t.dfsPath ∈ WidthLow ε (centering μ a n)}).toReal ≤ 2 * q / 5 := by
    linarith [h4, hlow]
  linarith

/-- The second-largest degree is negligible compared with the centering. -/
theorem secondMaxDegree_div_centering (μ : PMF ℕ) (hμ : IsLocalCauchy μ) {a : ℕ → ℝ}
    (ha : IsStepQuantile μ a) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (Law.sizeLaw μ n
      {t : PlaneTree | ε ≤ (t.secondMaxDegree : ℝ) / centering μ a n}).toReal) atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun q hq => Eventually.of_forall fun n =>
    lt_of_lt_of_le hq ENNReal.toReal_nonneg, ?_⟩
  intro q hq
  have hη : 0 < q / 3 := by positivity
  obtain ⟨hd, _⟩ := dTVLocConclusion_of_localCauchy μ hμ (q / 3) hη
  have hcpos := (centering_tendsto_atTop μ hμ ha
    (ha.tendsto_atTop hμ)).eventually_gt_atTop 0
  filter_upwards [hd, hcpos, (artificial_degree_prob μ hμ ha hε hη).mono
    fun n h => h.2] with n hdn hcn htwo
  have h3 := (abs_le.mp (hdn (DegreeTwo (ε * centering μ a n)))).2
  have h4 := ENNReal.toReal_mono (sizeLaw_ne_top μ n _)
    (measure_mono (show {t : PlaneTree | ε ≤ (t.secondMaxDegree : ℝ) / centering μ a n} ⊆
      {t : PlaneTree | t.dfsPath ∈ DegreeTwo (ε * centering μ a n)} from
        fun t ht => secondMaxDegree_event_subset t hcn hε ht))
  have he : (Law.sizeLaw μ n {t : PlaneTree |
      t.dfsPath ∈ DegreeTwo (ε * centering μ a n)}).toReal ≤ 2 * q / 3 := by
    linarith [h3, htwo]
  linarith


end CriticalTrees.Cauchy
