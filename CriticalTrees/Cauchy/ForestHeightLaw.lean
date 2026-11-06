module

public import CriticalTrees.Cauchy.ScaleKeyProofs
public import CriticalTrees.Cauchy.SurvivalHeight
public import CriticalTrees.Cauchy.MarkedForestComponents
public import CriticalTrees.Walk.ConditionalPrefix
public import CriticalTrees.Probability.ForestMax

/-! # Height maxima in the iid excursion forest

Finite forests of consecutive first-passage excursions are encoded by their
concatenated Łukasiewicz words.  Their product-measure cylinders therefore have
exactly the product of the individual tree weights.
-/

@[expose] public section
namespace CriticalTrees.Cauchy

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Topology

/-- First passages through a word beginning with a forest code are the
cumulative component sizes. -/
theorem firstPassage_increments_append (ts : PlaneForest) (zs : List ℤ)
    (hge : ∀ a ∈ PlaneForest.increments ts ++ zs, -1 ≤ a) {j : ℕ}
    (hj : j ≤ ts.length) :
    firstPassage (PlaneForest.increments ts ++ zs) j =
      PlaneForest.size (ts.take j) := by
  have hr : PlaneForest.size ts ≤ (PlaneForest.increments ts ++ zs).length := by
    rw [List.length_append, PlaneForest.length_increments]
    omega
  have hs : ((PlaneForest.increments ts ++ zs).take (PlaneForest.size ts)).sum ≤
      -(j : ℤ) := by
    rw [← PlaneForest.length_increments ts, List.take_left,
      PlaneForest.sum_increments]
    omega
  rw [← firstPassage_take hge hr hs, ← PlaneForest.length_increments ts,
    List.take_left, firstPassage_increments_take ts hj]

/-- The `k`-th excursion in a word beginning with a forest code is exactly the
`k`-th component of that forest. -/
theorem excursionTree_increments_append (ts : PlaneForest) (zs : List ℤ)
    (hge : ∀ a ∈ PlaneForest.increments ts ++ zs, -1 ≤ a) {k : ℕ}
    (hk : k < ts.length) :
    excursionTree? (PlaneForest.increments ts ++ zs) k = some ts[k] := by
  have hr : PlaneForest.size ts ≤ (PlaneForest.increments ts ++ zs).length := by
    rw [List.length_append, PlaneForest.length_increments]
    omega
  have hs : ((PlaneForest.increments ts ++ zs).take (PlaneForest.size ts)).sum ≤
      -((k + 1 : ℕ) : ℤ) := by
    rw [← PlaneForest.length_increments ts, List.take_left,
      PlaneForest.sum_increments]
    omega
  rw [← excursionTree_take hge hr hs, ← PlaneForest.length_increments ts,
    List.take_left, excursionTree_increments ts hk]


/-- An indexed predicate on the first `K` excursions of a word. -/
def ExcursionEvent (K : ℕ) (P : ℕ → PlaneTree → Prop) (xs : List ℤ) : Prop :=
  ∀ k < K, ∃ t, excursionTree? xs k = some t ∧ P k t

/-- Trees appearing in a cylinder for the first `m` observations. -/
abbrev ForestCodes (m K : ℕ) (P : ℕ → PlaneTree → Prop) :=
  {ts : PlaneForest // ts.length = K ∧ PlaneForest.size ts ≤ m ∧
    ∀ k (hk : k < ts.length), P k ts[k]}

/-- The finite-word cylinder of a forest code. -/
def forestCylinder {m K : ℕ} {P : ℕ → PlaneTree → Prop}
    (ts : ForestCodes m K P) : Set (Fin m → ℕ) :=
  {ω | (stepWord ω).take (PlaneForest.size ts.1) = PlaneForest.increments ts.1}

/-- A bounded first-passage value is an exact first hit. -/
theorem sum_take_firstPassage_of_le_length {xs : List ℤ}
    (hge : ∀ a ∈ xs, -1 ≤ a) {k : ℕ}
    (hp : firstPassage xs k ≤ xs.length) :
    (xs.take (firstPassage xs k)).sum = -(k : ℤ) := by
  classical
  have hex : ∃ i, (xs.take i).sum ≤ -(k : ℤ) := by
    by_contra hn
    have hf : firstPassage xs k = xs.length + 1 := by
      simp only [firstPassage, dite_eq_right hn]
    omega
  obtain ⟨-, hend, -⟩ := firstPassage_spec_of_prefix (k := k)
    (b := firstPassage xs k) hge hp (by
      have he : firstPassage xs k = Nat.find hex := by
        simp only [firstPassage, dite_eq_left hex]
      rw [he]
      exact Nat.find_spec hex)
  exact hend

/-- A successful excursion decoder forces the next first passage to occur in
the finite word. -/
theorem firstPassage_succ_le_length_of_excursion {xs : List ℤ}
    (hge : ∀ a ∈ xs, -1 ≤ a) {k : ℕ} {t : PlaneTree}
    (ht : excursionTree? xs k = some t) :
    firstPassage xs (k + 1) ≤ xs.length := by
  classical
  have hinc : t.increments = (xs.drop (firstPassage xs k)).take
      (firstPassage xs (k + 1) - firstPassage xs k) :=
    PlaneTree.increments_ofIncrements? ht
  by_cases hreach : ∃ b ≤ xs.length, (xs.take b).sum ≤ -(k : ℤ)
  · obtain ⟨b, hb, hsum⟩ := hreach
    obtain ⟨hp, hsp, hpre⟩ := firstPassage_spec_of_prefix hge hb hsum
    by_contra hq
    have hlong : xs.length - firstPassage xs k ≤
        firstPassage xs (k + 1) - firstPassage xs k := by omega
    have hdrop : (xs.drop (firstPassage xs k)).take
        (firstPassage xs (k + 1) - firstPassage xs k) =
        xs.drop (firstPassage xs k) := by
      apply List.take_of_length_le
      simpa using hlong
    rw [hdrop] at hinc
    have hsumdrop : (xs.drop (firstPassage xs k)).sum = -1 := by
      rw [← hinc]
      exact PlaneTree.sum_increments t
    have htotal : xs.sum = -((k + 1 : ℕ) : ℤ) := by
      have hh := List.sum_take_add_sum_drop xs (firstPassage xs k)
      rw [hsp, hsumdrop] at hh
      push_cast
      omega
    have hsucc := firstPassage_spec_of_prefix hge (b := xs.length) le_rfl
      (show (xs.take xs.length).sum ≤ -((k + 1 : ℕ) : ℤ) by
        rw [List.take_length]
        exact htotal.le)
    omega
  · have hpnone : ¬ ∃ i, (xs.take i).sum ≤ -(k : ℤ) := by
      intro hex
      obtain ⟨i, hi⟩ := hex
      by_cases hi' : i ≤ xs.length
      · exact hreach ⟨i, hi', hi⟩
      · apply hreach ⟨xs.length, le_rfl, ?_⟩
        rw [List.take_of_length_le (by omega : xs.length ≤ i)] at hi
        simpa only [List.take_length] using hi
    have hp : firstPassage xs k = xs.length + 1 := by
      simp only [firstPassage, dite_eq_right hpnone]
    have hempty : (xs.drop (firstPassage xs k)).take
        (firstPassage xs (k + 1) - firstPassage xs k) = [] := by
      simp [hp]
    have hnonempty : t.increments ≠ [] := by
      intro he
      have hl : t.increments.length = 0 := by rw [he]; rfl
      rw [PlaneTree.length_increments] at hl
      have hs := PlaneTree.size_pos t
      omega
    exact (hnonempty (hinc.trans hempty)).elim


/-- A word satisfying all indexed excursion predicates starts with a forest
code of exactly `K` trees satisfying the same predicates. -/
theorem exists_forest_of_excursionEvent {xs : List ℤ}
    (hge : ∀ a ∈ xs, -1 ≤ a) {K : ℕ} {P : ℕ → PlaneTree → Prop}
    (h : ExcursionEvent K P xs) :
    ∃ ts : PlaneForest, ts.length = K ∧ PlaneForest.size ts ≤ xs.length ∧
      (∀ k (hk : k < ts.length), P k ts[k]) ∧
      PlaneForest.increments ts ++ xs.drop (firstPassage xs K) = xs := by
  by_cases hK : K = 0
  · subst K
    refine ⟨[], rfl, by simp [PlaneForest.size], by simp, ?_⟩
    simp [PlaneForest.increments]
  · have hlast : firstPassage xs K ≤ xs.length := by
      obtain ⟨t, ht, -⟩ := h (K - 1) (by omega)
      simpa only [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hK)] using
        firstPassage_succ_le_length_of_excursion hge ht
    have hs : (xs.take (firstPassage xs K)).sum ≤ -(K : ℤ) :=
      (sum_take_firstPassage_of_le_length hge hlast).le
    obtain ⟨ts, hforest, hlen, hinc⟩ := firstPassageForest_spec_of_prefix hge
      (Nat.one_le_iff_ne_zero.mpr hK) hlast hs
    have hsplit : PlaneForest.increments ts ++ xs.drop (firstPassage xs K) = xs := by
      rw [hinc, List.take_append_drop]
    have hge' : ∀ a ∈ PlaneForest.increments ts ++
        xs.drop (firstPassage xs K), -1 ≤ a := by rwa [hsplit]
    refine ⟨ts, hlen, ?_, ?_, hsplit⟩
    · rw [← PlaneForest.length_increments ts, hinc]
      simp only [List.length_take]
      omega
    · intro k hk
      obtain ⟨t, ht, hPt⟩ := h k (by omega)
      have heq := excursionTree_increments_append ts
        (xs.drop (firstPassage xs K)) hge' hk
      rw [hsplit] at heq
      rw [heq] at ht
      injection ht with ht
      subst t
      exact hPt

/-- Every forest cylinder satisfies the corresponding indexed excursion
predicates. -/
theorem excursionEvent_of_mem_forestCylinder {m K : ℕ} {P : ℕ → PlaneTree → Prop}
    (ts : ForestCodes m K P) {ω : Fin m → ℕ} (hω : ω ∈ forestCylinder ts) :
    ExcursionEvent K P (stepWord ω) := by
  intro k hk
  have hk' : k < ts.1.length := by rwa [ts.2.1]
  have hge : ∀ a ∈ stepWord ω, -1 ≤ a := by
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    omega
  have hsplit : PlaneForest.increments ts.1 ++
      (stepWord ω).drop (PlaneForest.size ts.1) = stepWord ω := by
    rw [← hω, List.take_append_drop]
  have hge' : ∀ a ∈ PlaneForest.increments ts.1 ++
      (stepWord ω).drop (PlaneForest.size ts.1), -1 ≤ a := by rwa [hsplit]
  rw [← hsplit]
  exact ⟨ts.1[k], excursionTree_increments_append ts.1 _ hge' hk', ts.2.2.2 k hk'⟩

/-- A forest cylinder determines the first-passage forest. -/
theorem firstPassageForest_of_mem_forestCylinder {m K : ℕ} {P : ℕ → PlaneTree → Prop}
    (ts : ForestCodes m K P) {ω : Fin m → ℕ} (hω : ω ∈ forestCylinder ts) :
    firstPassageForest? (stepWord ω) K = some ts.1 := by
  have hsplit : PlaneForest.increments ts.1 ++
      (stepWord ω).drop (PlaneForest.size ts.1) = stepWord ω := by
    rw [← hω, List.take_append_drop]
  have hge : ∀ a ∈ stepWord ω, -1 ≤ a := by
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    omega
  have hge' : ∀ a ∈ PlaneForest.increments ts.1 ++
      (stepWord ω).drop (PlaneForest.size ts.1), -1 ≤ a := by rwa [hsplit]
  have htake : ts.1.take K = ts.1 := by
    apply List.take_of_length_le
    have hlen := ts.2.1
    omega
  rw [← hsplit, firstPassageForest?, firstPassage_increments_append ts.1 _ hge'
    (le_of_eq ts.2.1.symm), htake, ← PlaneForest.length_increments ts.1, List.take_left]
  exact PlaneForest.ofIncrements?_increments _

/-- Exact decomposition of an excursion event into forest cylinders. -/
theorem excursionEvent_set_eq_iUnion (m K : ℕ) (P : ℕ → PlaneTree → Prop) :
    {ω : Fin m → ℕ | ExcursionEvent K P (stepWord ω)} =
      ⋃ ts : ForestCodes m K P, forestCylinder ts := by
  ext ω
  constructor
  · intro h
    have hge : ∀ a ∈ stepWord ω, -1 ≤ a := by
      intro a ha
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      omega
    obtain ⟨ts, hlen, hsize, hP, hsplit⟩ := exists_forest_of_excursionEvent hge h
    have hcyl : (stepWord ω).take (PlaneForest.size ts) =
        PlaneForest.increments ts := by
      rw [← hsplit, ← PlaneForest.length_increments ts, List.take_left]
    have hsize' : PlaneForest.size ts ≤ m := by simpa only [stepWord, List.length_ofFn] using hsize
    have hmem : ω ∈ forestCylinder ⟨ts, hlen, hsize', hP⟩ := hcyl
    exact Set.mem_iUnion.mpr ⟨⟨ts, hlen, hsize', hP⟩, hmem⟩
  · intro h
    obtain ⟨ts, hts⟩ := Set.mem_iUnion.mp h
    exact excursionEvent_of_mem_forestCylinder ts hts

/-- Forest cylinders with a fixed component count are pairwise disjoint. -/
theorem pairwise_disjoint_forestCylinder (m K : ℕ) (P : ℕ → PlaneTree → Prop) :
    Pairwise (Function.onFun Disjoint (forestCylinder (m := m) (K := K) (P := P))) := by
  intro ts ss hne
  apply Set.disjoint_left.mpr
  intro ω hts hss
  apply hne
  apply Subtype.ext
  have ht := firstPassageForest_of_mem_forestCylinder ts hts
  have hs := firstPassageForest_of_mem_forestCylinder ss hss
  exact Option.some.inj (ht.symm.trans hs)

/-- Walk weight of a forest code is the product of its tree weights. -/
theorem walkWeight_forestIncrements (p : ℕ → ℝ≥0∞) (ts : PlaneForest) :
    walkWeight p (PlaneForest.increments ts) = (ts.map (PlaneTree.weight p)).prod := by
  induction ts with
  | nil => simp [walkWeight, PlaneForest.increments]
  | cons t ts ih =>
    change walkWeight p (t.increments ++ PlaneForest.increments ts) =
      PlaneTree.weight p t * (ts.map (PlaneTree.weight p)).prod
    rw [← PlaneTree.walkWeight_increments p t, ← ih]
    simp only [walkWeight, List.map_append, List.prod_append]

/-- Exact mass of a finite-product forest cylinder. -/
theorem forestCylinder_mass (μ : PMF ℕ) {m K : ℕ} {P : ℕ → PlaneTree → Prop}
    (ts : ForestCodes m K P) :
    (Measure.pi fun _ : Fin m => μ.toMeasure) (forestCylinder ts) =
      (ts.1.map (PlaneTree.weight μ)).prod := by
  let C := forestCylinder ts
  rw [← Walk.prefixCounts_preimage_mass μ m C]
  have hpre : Walk.prefixCounts m ⁻¹' C =
      {Ω | Walk.prefixSteps (PlaneForest.size ts.1) Ω = PlaneForest.increments ts.1} := by
    ext Ω
    change (stepWord (Walk.prefixCounts m Ω)).take (PlaneForest.size ts.1) =
      PlaneForest.increments ts.1 ↔ Walk.prefixSteps (PlaneForest.size ts.1) Ω =
        PlaneForest.increments ts.1
    rw [← Walk.prefixSteps_take Ω ts.2.2.1]
    rfl
  rw [hpre, Walk.prefixSteps_mass μ (PlaneForest.length_increments ts.1)
    (fun a ha => by
      obtain ⟨ys, hys, hay⟩ := List.mem_flatten.mp ha
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hys
      exact PlaneTree.neg_one_le_increment t hay),
    walkWeight_forestIncrements]


/-- Exact mass of an indexed excursion event as a sum of forest weights. -/
theorem excursionEvent_mass (μ : PMF ℕ) (m K : ℕ) (P : ℕ → PlaneTree → Prop) :
    (Measure.pi fun _ : Fin m => μ.toMeasure)
      {ω | ExcursionEvent K P (stepWord ω)} =
      ∑' ts : ForestCodes m K P, (ts.1.map (PlaneTree.weight μ)).prod := by
  rw [excursionEvent_set_eq_iUnion,
    measure_iUnion (pairwise_disjoint_forestCylinder m K P)
      (fun _ => (Set.to_countable _).measurableSet)]
  exact tsum_congr (forestCylinder_mass μ)

/-- The ordered tuple of trees in a forest code. -/
def forestCodeTuple {m K : ℕ} {P : ℕ → PlaneTree → Prop}
    (ts : ForestCodes m K P) : Fin K → PlaneTree :=
  fun i => ts.1[finCongr ts.2.1.symm i]

theorem forestCodeTuple_injective {m K : ℕ} {P : ℕ → PlaneTree → Prop} :
    Function.Injective (forestCodeTuple (m := m) (K := K) (P := P)) := by
  intro ts ss h
  apply Subtype.ext
  apply List.ext_getElem (by rw [ts.2.1, ss.2.1])
  intro i hit his
  have hh := congrFun h ⟨i, by omega⟩
  simpa [forestCodeTuple, Fin.cast] using hh

theorem forestCodeTuple_prod {m K : ℕ} {P : ℕ → PlaneTree → Prop}
    (ts : ForestCodes m K P) (f : PlaneTree → ℝ≥0∞) :
    (ts.1.map f).prod = ∏ i, f (forestCodeTuple ts i) := by
  calc
    _ = ∏ i : Fin ts.1.length, f ts.1[i] := (Fin.prod_univ_fun_getElem ts.1 f).symm
    _ = _ := Fintype.prod_equiv (finCongr ts.2.1) _ _ (fun _ => rfl)

/-- Total one-tree offspring weight subject to a predicate. -/
noncomputable def treeMass (μ : PMF ℕ) (P : PlaneTree → Prop) : ℝ≥0∞ := by
  classical
  exact ∑' t : PlaneTree, if P t then t.weight μ else 0

/-- Independent tuple weight, with no length restriction. -/
noncomputable def tupleWeight (μ : PMF ℕ) {K : ℕ} (P : ℕ → PlaneTree → Prop)
    (x : Fin K → PlaneTree) : ℝ≥0∞ := by
  classical
  exact ∏ k : Fin K, if P k (x k) then (x k).weight μ else 0

/-- The full tuple sum factors as a product of one-tree sums. -/
theorem tsum_tupleWeight (μ : PMF ℕ) (K : ℕ) (P : ℕ → PlaneTree → Prop) :
    (∑' x : Fin K → PlaneTree, tupleWeight μ P x) = ∏ k : Fin K, treeMass μ (P k) := by
  classical
  induction K generalizing P with
  | zero => simp [tupleWeight, treeMass]
  | succ K ih =>
    calc
      _ = ∑' p : PlaneTree × (Fin K → PlaneTree),
          tupleWeight μ P (Fin.cons p.1 p.2) :=
        ((Fin.consEquiv (fun _ : Fin (K + 1) => PlaneTree)).tsum_eq
          (tupleWeight μ P)).symm
      _ = ∑' p : PlaneTree × (Fin K → PlaneTree),
          (if P 0 p.1 then p.1.weight μ else 0) *
            tupleWeight μ (fun k t => P k.succ t) p.2 := by
        apply tsum_congr
        intro p
        simp [tupleWeight, Fin.prod_univ_succ]
      _ = ∑' t : PlaneTree, ∑' x : Fin K → PlaneTree,
          (if P 0 t then t.weight μ else 0) *
            tupleWeight μ (fun k u => P k.succ u) x :=
          ENNReal.tsum_prod (f := fun t x =>
            (if P 0 t then t.weight μ else 0) *
              tupleWeight μ (fun k u => P k.succ u) x)
      _ = treeMass μ (P 0) * ∏ k : Fin K, treeMass μ (P k.succ) := by
        simp_rw [ENNReal.tsum_mul_left]
        rw [ih (fun k t => P k.succ t), ENNReal.tsum_mul_right]
        rfl
      _ = _ := by simp [Fin.prod_univ_succ]

/-- The cylinder mass of all completed `K`-tree events is bounded by the
product of the corresponding one-tree sums. -/
theorem excursionEvent_mass_le (μ : PMF ℕ) (m K : ℕ) (P : ℕ → PlaneTree → Prop) :
    (Measure.pi fun _ : Fin m => μ.toMeasure)
      {ω | ExcursionEvent K P (stepWord ω)} ≤ ∏ k : Fin K, treeMass μ (P k) := by
  classical
  rw [excursionEvent_mass, ← tsum_tupleWeight]
  have hinj := forestCodeTuple_injective (m := m) (K := K) (P := P)
  have hterm (ts : ForestCodes m K P) :
      (ts.1.map (PlaneTree.weight μ)).prod = tupleWeight μ P (forestCodeTuple ts) := by
    rw [forestCodeTuple_prod]
    apply Finset.prod_congr rfl
    intro k hk
    have hPk : P k (forestCodeTuple ts k) := ts.2.2.2 k (by rw [ts.2.1]; exact k.isLt)
    simp [hPk]
  simp_rw [hterm]
  exact ENNReal.tsum_comp_le_tsum_of_injective hinj (tupleWeight μ P)


theorem weight_toMeasure (μ : PMF ℕ) (t : PlaneTree) :
    t.weight μ = t.weight (fun d => μ.toMeasure {d}) := by
  simp [PlaneTree.weight, PMF.toMeasure_apply_singleton]

/-- Every predicate-selected tree mass is at most one. -/
theorem treeMass_le_one (μ : PMF ℕ) (P : PlaneTree → Prop) : treeMass μ P ≤ 1 := by
  classical
  calc
    treeMass μ P ≤ ∑' t : PlaneTree, t.weight μ := by
      apply ENNReal.tsum_le_tsum
      intro t
      by_cases h : P t <;> simp [h]
    _ ≤ 1 := by
      simp_rw [weight_toMeasure]
      exact LocallyFinite.tsum_weight_le_one μ.toMeasure

/-- The finite-tree height tail is always bounded by actual survival,
including laws with a positive infinite-tree component. -/
theorem treeMass_height_toReal_le_survival (μ : PMF ℕ) (h : ℕ) :
    (treeMass μ (fun t => h ≤ t.height)).toReal ≤ survival μ h := by
  classical
  let A := (LocallyFinite.extinctBy h)ᶜ
  have hA : MeasurableSet A := (LocallyFinite.measurableSet_extinctBy h).compl
  have hsum := LocallyFinite.bienaymeLaw_restrict_finiteVertices μ.toMeasure
  have hq : treeMass μ (fun t => h ≤ t.height) =
      (LocallyFinite.bienaymeLaw μ.toMeasure).restrict
        {T : LocallyFinite.Tree | LocallyFinite.FiniteVertices T} A := by
    rw [hsum, Measure.sum_apply _ hA]
    apply tsum_congr
    intro t
    rw [Measure.smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul]
    by_cases ht : h ≤ t.height
    · simp [A, Set.indicator, ht, toLocallyFinite_mem_extinctBy_iff,
        PMF.toMeasure_apply_singleton]
    · simp [A, Set.indicator, ht, toLocallyFinite_mem_extinctBy_iff,
        PMF.toMeasure_apply_singleton]
  rw [hq]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_le_self _)

/-- In the non-unary critical case the tall-tree mass is exactly survival. -/
theorem treeMass_height_toReal (μ : PMF ℕ) (hm : Law.IsCritical μ)
    (hne : μ 1 ≠ 1) (h : ℕ) :
    (treeMass μ (fun t => h ≤ t.height)).toReal = survival μ h := by
  classical
  have hwt (t : PlaneTree) : t.weight μ ≠ ∞ := by
    have h := measure_ne_top (LocallyFinite.bienaymeLaw μ.toMeasure) {t.toLocallyFinite}
    rw [LocallyFinite.bienaymeLaw_toLocallyFinite] at h
    simpa [PMF.toMeasure_apply_singleton] using h
  rw [survival_eq_tsum_height_of_critical μ hm hne h, treeMass,
    ENNReal.tsum_toReal_eq (fun t => by split_ifs <;> simp_all)]
  apply tsum_congr
  intro t
  split_ifs <;> rfl

/-- The short-tree and tall-tree weights complement each other. -/
theorem treeMass_short_toReal_le_one_sub_survival (μ : PMF ℕ) (hm : Law.IsCritical μ)
    (h : ℕ) : (treeMass μ (fun t => t.height < h)).toReal ≤ 1 - survival μ h := by
  classical
  by_cases hne : μ 1 = 1
  · have hμ0 : μ 0 = 0 := by
      have hsupport := (μ.apply_eq_one_iff 1).mp hne
      by_contra h0
      have hmem : 0 ∈ μ.support := h0
      rw [hsupport] at hmem
      simp at hmem
    have hw (t : PlaneTree) : t.weight μ = 0 :=
      (PlaneTree.weight_eq_zero_iff μ t).mpr ⟨0, PlaneTree.zero_mem_degrees t, hμ0⟩
    simp [treeMass, hw, survival_le_one μ h]
  · have hmean : ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ.toMeasure ≤ 1 := by
      rw [lintegral_countable']
      simpa [PMF.toMeasure_apply_singleton] using hm.le
    have hne' : μ.toMeasure {1} ≠ 1 := by
      simpa [PMF.toMeasure_apply_singleton] using hne
    have htotal := LocallyFinite.tsum_weight_eq_one μ.toMeasure hmean hne'
    have htotal' : ∑' t : PlaneTree, t.weight μ = 1 := by
      simp_rw [weight_toMeasure]
      exact htotal
    have hadd : treeMass μ (fun t => t.height < h) +
        treeMass μ (fun t => h ≤ t.height) = 1 := by
      rw [← htotal', treeMass, treeMass, ← ENNReal.tsum_add]
      apply tsum_congr
      intro t
      by_cases ht : t.height < h
      · have hnt : ¬ h ≤ t.height := by omega
        simp [ht, hnt]
      · have hle : h ≤ t.height := by omega
        simp [ht, hle]
    have hlowtop : treeMass μ (fun t => t.height < h) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (treeMass_le_one μ _)
    have hightop : treeMass μ (fun t => h ≤ t.height) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (treeMass_le_one μ _)
    have hr := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_add hlowtop hightop, ENNReal.toReal_one,
      treeMass_height_toReal μ hm hne h] at hr
    linarith

/-- Mass bound for a `(k+1)`-tuple whose only restriction is on its last
component. -/
theorem tuple_last_mass_le (μ : PMF ℕ) (k h : ℕ) :
    (∏ j : Fin (k + 1), treeMass μ
      (fun t => if (j : ℕ) = k then h ≤ t.height else True)) ≤
      treeMass μ (fun t => h ≤ t.height) := by
  classical
  rw [Fin.prod_univ_castSucc]
  have hprod : (∏ j : Fin k, treeMass μ
      (fun t => if ((j.castSucc : Fin (k + 1)) : ℕ) = k then h ≤ t.height else True)) ≤ 1 := by
    calc
      _ ≤ ∏ _j : Fin k, (1 : ℝ≥0∞) := by
        apply Finset.prod_le_prod
        intro j hj
        apply treeMass_le_one
      _ = 1 := by simp
  have hlast : (Fin.last k : ℕ) = k := by simp
  simp only [hlast, ↓reduceIte]
  calc
    _ ≤ 1 * treeMass μ (fun t => h ≤ t.height) := by gcongr
    _ = _ := one_mul _

/-- Finite-union form of the event that one of the first `K` excursions is
completed and has height at least `h`. -/
theorem someTall_eq_iUnion (m K h : ℕ) :
    {ω : Fin m → ℕ | ∃ k < K, ∃ t, excursionTree? (stepWord ω) k = some t ∧
      h ≤ t.height} =
    ⋃ k : Fin K, {ω | ExcursionEvent (k.1 + 1)
      (fun j t => if j = k.1 then h ≤ t.height else True) (stepWord ω)} := by
  classical
  ext ω
  constructor
  · rintro ⟨k, hk, t, ht, hh⟩
    have hge : ∀ a ∈ stepWord ω, -1 ≤ a := by
      intro a ha
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      omega
    have hq := firstPassage_succ_le_length_of_excursion hge ht
    have hs : ((stepWord ω).take (firstPassage (stepWord ω) (k + 1))).sum ≤
        -((k + 1 : ℕ) : ℤ) := (sum_take_firstPassage_of_le_length hge hq).le
    obtain ⟨ts, hforest, hlen, hinc⟩ := firstPassageForest_spec_of_prefix hge
      (by omega) hq hs
    have hsplit : PlaneForest.increments ts ++
        (stepWord ω).drop (firstPassage (stepWord ω) (k + 1)) = stepWord ω := by
      rw [hinc, List.take_append_drop]
    have hge' : ∀ a ∈ PlaneForest.increments ts ++
        (stepWord ω).drop (firstPassage (stepWord ω) (k + 1)), -1 ≤ a := by rwa [hsplit]
    apply Set.mem_iUnion.mpr
    refine ⟨⟨k, hk⟩, ?_⟩
    intro j hj
    have hj' : j < ts.length := by rw [hlen]; omega
    have heq := excursionTree_increments_append ts _ hge' hj'
    rw [hsplit] at heq
    refine ⟨ts[j], heq, ?_⟩
    by_cases hjk : j = k
    · subst j
      rw [heq] at ht
      injection ht with ht
      subst t
      simp [hh]
    · simp [hjk]
  · intro hω
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hω
    obtain ⟨t, ht, hP⟩ := hk k.1 (by omega)
    refine ⟨k.1, k.2, t, ht, ?_⟩
    simpa using hP

/-- Upper bound: some of the first `K` excursions (that occur within `m` steps)
has height at least `h`. -/
theorem forest_height_upper (μ : PMF ℕ) (hm : Law.IsCritical μ) (m K h : ℕ) :
    ((Measure.pi fun _ : Fin m => μ.toMeasure)
      {ω | ∃ k < K, ∃ t, excursionTree? (stepWord ω) k = some t ∧ h ≤ t.height}).toReal
      ≤ (K : ℝ) * survival μ h := by
  classical
  have _ := hm
  rw [someTall_eq_iUnion]
  have hu : (Measure.pi fun _ : Fin m => μ.toMeasure) (⋃ k : Fin K,
      {ω | ExcursionEvent (k.1 + 1)
        (fun j t => if j = k.1 then h ≤ t.height else True) (stepWord ω)}) ≤
      ∑' _k : Fin K, treeMass μ (fun t => h ≤ t.height) := by
    apply (measure_iUnion_le _).trans
    apply ENNReal.tsum_le_tsum
    intro k
    exact (excursionEvent_mass_le μ m (k.1 + 1)
      (fun j t => if j = k.1 then h ≤ t.height else True)).trans
      (tuple_last_mass_le μ k.1 h)
  rw [tsum_fintype] at hu
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hu
  have htop : (K : ℝ≥0∞) * treeMass μ (fun t => h ≤ t.height) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top K)
      (ne_top_of_le_ne_top ENNReal.one_ne_top (treeMass_le_one μ _))
  have hr := ENNReal.toReal_mono htop hu
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hr
  exact hr.trans (mul_le_mul_of_nonneg_left
    (treeMass_height_toReal_le_survival μ h) (Nat.cast_nonneg K))


/-- Lower bound: the first `K` excursions all occur within `m` steps and all
have height strictly below `h`. -/
theorem forest_height_lower (μ : PMF ℕ) (hm : Law.IsCritical μ) (m K h : ℕ) :
    ((Measure.pi fun _ : Fin m => μ.toMeasure)
      {ω | ∀ k < K, ∃ t, excursionTree? (stepWord ω) k = some t ∧ t.height < h}).toReal
      ≤ (1 - survival μ h) ^ K := by
  classical
  change ((Measure.pi fun _ : Fin m => μ.toMeasure)
    {ω | ExcursionEvent K (fun _ t => t.height < h) (stepWord ω)}).toReal ≤ _
  have hu := excursionEvent_mass_le μ m K (fun _ t => t.height < h)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hu
  have htop : treeMass μ (fun t => t.height < h) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (treeMass_le_one μ _)
  have hr := ENNReal.toReal_mono (ENNReal.pow_ne_top htop) hu
  rw [ENNReal.toReal_pow] at hr
  exact hr.trans (pow_le_pow_left₀ ENNReal.toReal_nonneg
    (treeMass_short_toReal_le_one_sub_survival μ hm h) K)


/-- Asymptotic forest-height maximum at the two natural height thresholds. -/
theorem forest_height_scaled (μ : PMF ℕ) (hμ : IsLocalCauchy μ) {a a' : ℕ → ℝ}
    (ha : IsStepQuantile μ a) (ha' : IsOffspringQuantile μ a') {c ε : ℝ}
    (hc : 0 < c) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => ((Measure.pi fun _ : Fin (n - 1) => μ.toMeasure)
      {ω | ∃ k < ⌊c * centering μ a n⌋₊, ∃ t, excursionTree? (stepWord ω) k = some t ∧
        (1 + ε) * heightScale μ a' n ≤ t.height}).toReal) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => ((Measure.pi fun _ : Fin (n - 1) => μ.toMeasure)
      {ω | ∀ k < ⌊c * centering μ a n⌋₊, ∃ t, excursionTree? (stepWord ω) k = some t ∧
        (t.height : ℝ) < (1 - ε) * heightScale μ a' n}).toReal) atTop (𝓝 0) := by
  classical
  have hbTop := centering_tendsto_atTop μ hμ ha (ha.tendsto_atTop hμ)
  have hcbTop : Tendsto (fun n => c * centering μ a n) atTop atTop :=
    hbTop.const_mul_atTop hc
  have hq := lem_cvproba μ hμ ha ha' hε
  let K : ℕ → ℕ := fun n => ⌊c * centering μ a n⌋₊
  constructor
  · let q : ℕ → ℝ := fun n =>
      survival μ ⌈(1 + ε) * heightScale μ a' n⌉₊
    have hcq : Tendsto (fun n => c * (centering μ a n * q n)) atTop (𝓝 0) := by
      simpa only [mul_zero, q] using hq.1.const_mul c
    have hKq : Tendsto (fun n => (K n : ℝ) * q n) atTop (𝓝 0) := by
      apply squeeze_zero' (Eventually.of_forall fun n =>
        mul_nonneg (Nat.cast_nonneg _) (survival_nonneg _ _)) ?_ hcq
      filter_upwards [hbTop.eventually_gt_atTop 0] with n hb
      have hk : (K n : ℝ) ≤ c * centering μ a n :=
        Nat.floor_le (mul_nonneg hc.le hb.le)
      calc
        (K n : ℝ) * q n ≤ (c * centering μ a n) * q n :=
          mul_le_mul_of_nonneg_right hk (survival_nonneg _ _)
        _ = c * (centering μ a n * q n) := by ring
    apply squeeze_zero' (Eventually.of_forall fun n => ENNReal.toReal_nonneg) ?_ hKq
    apply Eventually.of_forall
    intro n
    simpa only [Nat.ceil_le, q, K] using
      forest_height_upper μ hμ.1 (n - 1) (K n)
        ⌈(1 + ε) * heightScale μ a' n⌉₊
  · let q : ℕ → ℝ := fun n =>
      survival μ ⌈(1 - ε) * heightScale μ a' n⌉₊
    have hprodTop : Tendsto (fun n => (K n : ℝ) * q n) atTop atTop := by
      have hhalf : Tendsto (fun n => (c / 2) * (centering μ a n * q n)) atTop atTop :=
        hq.2.const_mul_atTop (by positivity : 0 < c / 2)
      apply tendsto_atTop_mono' atTop ?_ hhalf
      filter_upwards [hcbTop.eventually_ge_atTop 2, hbTop.eventually_gt_atTop 0] with n hcb hb
      have hklt : c * centering μ a n < (K n : ℝ) + 1 := Nat.lt_floor_add_one _
      have hk : (c / 2) * centering μ a n ≤ (K n : ℝ) := by nlinarith
      calc
        (c / 2) * (centering μ a n * q n) = ((c / 2) * centering μ a n) * q n := by ring
        _ ≤ (K n : ℝ) * q n :=
          mul_le_mul_of_nonneg_right hk (survival_nonneg _ _)
    have hpow : Tendsto (fun n => (1 - q n) ^ K n) atTop (𝓝 0) :=
      Probability.tendsto_one_sub_pow_of_mul_tendsto_atTop
        (fun n => survival_le_one μ _) hprodTop
    apply squeeze_zero (fun n => ENNReal.toReal_nonneg) ?_ hpow
    intro n
    simpa only [Nat.lt_ceil, q, K] using
      forest_height_lower μ hμ.1 (n - 1) (K n)
        ⌈(1 - ε) * heightScale μ a' n⌉₊

end CriticalTrees.Cauchy
