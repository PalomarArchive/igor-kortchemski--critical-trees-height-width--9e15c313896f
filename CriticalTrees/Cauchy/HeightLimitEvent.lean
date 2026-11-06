module

public import CriticalTrees.Cauchy.HeightLimitDet
public import CriticalTrees.Cauchy.HeightLimitTransfer
public import CriticalTrees.Tree.SideForests

/-! # The height deviation event: reduction to excursion events

For a fixed `n`, the size-law probability of a height deviation is bounded by the
probabilities of five explicit excursion events under the iid offspring vector
(blueprint Lemma 15, with the mirror argument for the left forest).
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace CriticalTrees.Cauchy

theorem height_bad_le (μ : PMF ℕ) {n : ℕ} (hn : 8 ≤ n) {b ε₀ h ε η : ℝ} (hb : 16 ≤ b)
    (hε₀ : 0 < ε₀) (hε8 : ε₀ ≤ 1 / 8) (hh : 0 < h) (hε : 0 < ε)
    (hdtv : ∀ A : Set (List ℤ),
      |(Law.sizeLaw μ n {t : PlaneTree | t.dfsPath ∈ A}).toReal - artificialProb μ n A| ≤ η)
    (hPO : ((Measure.pi fun _ : Fin (n - 1) => μ.toMeasure)
      {ω | ∃ j : ℕ, j ≤ n - 1 ∧ ε₀ * b < |(walkSum ω j : ℝ) + (j : ℝ) / n * b|}).toReal ≤ η)
    (hPd : ((Measure.pi fun _ : Fin (n - 1) => μ.toMeasure)
      {ω | ε * h / 2 <
        ((reversedWeakRecordIndices (stepWord ω)).card : ℝ) + 1}).toReal ≤ η)
    (hPup : ((Measure.pi fun _ : Fin (n - 1) => μ.toMeasure)
      {ω | ∃ k < ⌈2 * b⌉₊, ∃ t, excursionTree? (stepWord ω) k = some t ∧
        ⌈(1 + ε / 2) * h⌉₊ ≤ t.height}).toReal ≤ η)
    (hPlow : ((Measure.pi fun _ : Fin (n - 1) => μ.toMeasure)
      {ω | ∀ k < ⌊b / 4⌋₊, ∃ t, excursionTree? (stepWord ω) k = some t ∧
        t.height < ⌈(1 - ε / 2) * h⌉₊}).toReal ≤ η) :
    (Law.sizeLaw μ n {t : PlaneTree | ε ≤ |(t.height : ℝ) / h - 1|}).toReal ≤ 17 * η := by
  classical
  set P := Measure.pi fun _ : Fin (n - 1) => μ.toMeasure with hP
  set O : Set (Fin (n - 1) → ℕ) :=
    {ω | ∃ j : ℕ, j ≤ n - 1 ∧ ε₀ * b < |(walkSum ω j : ℝ) + (j : ℝ) / n * b|} with hO
  set Ed : Set (Fin (n - 1) → ℕ) := {ω | ε * h / 2 <
        ((reversedWeakRecordIndices (stepWord ω)).card : ℝ) + 1} with hEd
  set Eu : Set (Fin (n - 1) → ℕ) := {ω | ∃ k < ⌈2 * b⌉₊, ∃ t, excursionTree? (stepWord ω) k =
        some t ∧ ⌈(1 + ε / 2) * h⌉₊ ≤ t.height} with hEu
  set El : Set (Fin (n - 1) → ℕ) := {ω | ∀ k < ⌊b / 4⌋₊, ∃ t, excursionTree? (stepWord ω) k =
        some t ∧ t.height < ⌈(1 - ε / 2) * h⌉₊} with hEl
  set Qd : Set PlaneTree := {t | ε * h / 2 < (t.hub.length : ℝ) + 1} with hQd
  set Qc : Set PlaneTree := {t | (1 + ε / 2) * h ≤ (t.childMaxHeight t.hub : ℝ)} with hQc
  set Qr : Set PlaneTree := {t | (1 + ε / 2) * h ≤ (t.rightSideHeight t.hub : ℝ)} with hQr
  set Ql : Set PlaneTree := {t | (1 + ε / 2) * h ≤ (t.leftSideHeight t.hub : ℝ)} with hQl
  set Qn : Set PlaneTree := {t | ¬ t.UniqueMaxDegree} with hQn
  set Qk : Set PlaneTree := {t | (t.childMaxHeight t.hub : ℝ) ≤ (1 - ε) * h} with hQk
  have hgood : ∀ ω : Fin (n - 1) → ℕ, ω ∉ O → ∃ t, PlaneTree.ofIncrements? (artificialWord n ω)
      = some t ∧ t.UniqueMaxDegree ∧ t.hub.length = (reversedWeakRecordIndices (stepWord ω)).card ∧
      (∀ H : ℕ, 1 ≤ H → (H ≤ t.childMaxHeight t.hub ∨ H ≤ t.rightSideHeight t.hub) →
         ∃ k < ⌈2 * b⌉₊, ∃ s, excursionTree? (stepWord ω) k = some s ∧ H ≤ s.height) ∧
      (∀ H : ℕ, t.childMaxHeight t.hub < H →
         ∀ k < ⌊b / 4⌋₊, ∃ s, excursionTree? (stepWord ω) k = some s ∧ s.height < H) :=
    fun ω hω => artificial_height_facts hn ω hb hε₀ hε8
      (fun j hj => not_lt.mp fun hlt => hω ⟨j, hj, hlt⟩)
  have hbd : ∀ (Q : Set PlaneTree) (E : Set (Fin (n - 1) → ℕ)),
      artificialTreeEvent n Q ⊆ O ∪ E → (P E).toReal ≤ η →
      (Law.sizeLaw μ n Q).toReal ≤ 3 * η := by
    intro Q E hs hE
    have h1 := sizeLaw_le_artificial μ n hdtv Q
    have h2 : (P (artificialTreeEvent n Q)).toReal ≤ (P O).toReal + (P E).toReal := by
      calc _ ≤ (P (O ∪ E)).toReal :=
            ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hs)
        _ ≤ _ := by
          rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
          exact ENNReal.toReal_mono
            (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
            (measure_union_le _ _)
    linarith
  have hdq : (Law.sizeLaw μ n Qd).toReal ≤ 3 * η := by
    refine hbd Qd Ed ?_ hPd
    rintro ω ⟨t, htQ, hωt⟩
    by_cases hω : ω ∈ O
    · exact Or.inl hω
    · right
      obtain ⟨t0, ht0, -, hdep, -, -⟩ := hgood ω hω
      have : t = t0 := Option.some.inj (hωt.symm.trans ht0)
      subst this
      show ε * h / 2 < _
      rw [← hdep]
      exact htQ
  have hH1 : 1 ≤ ⌈(1 + ε / 2) * h⌉₊ := Nat.one_le_iff_ne_zero.mpr
    (Nat.ceil_pos.mpr (by positivity)).ne'
  have hcq : (Law.sizeLaw μ n Qc).toReal ≤ 3 * η := by
    refine hbd Qc Eu ?_ hPup
    rintro ω ⟨t, htQ, hωt⟩
    by_cases hω : ω ∈ O
    · exact Or.inl hω
    · right
      obtain ⟨t0, ht0, -, -, hup, -⟩ := hgood ω hω
      have : t = t0 := Option.some.inj (hωt.symm.trans ht0)
      subst this
      exact hup _ hH1 (Or.inl (Nat.ceil_le.mpr htQ))
  have hrq : (Law.sizeLaw μ n Qr).toReal ≤ 3 * η := by
    refine hbd Qr Eu ?_ hPup
    rintro ω ⟨t, htQ, hωt⟩
    by_cases hω : ω ∈ O
    · exact Or.inl hω
    · right
      obtain ⟨t0, ht0, -, -, hup, -⟩ := hgood ω hω
      have : t = t0 := Option.some.inj (hωt.symm.trans ht0)
      subst this
      exact hup _ hH1 (Or.inr (Nat.ceil_le.mpr htQ))
  have hkq : (Law.sizeLaw μ n Qk).toReal ≤ 3 * η := by
    refine hbd Qk El ?_ hPlow
    rintro ω ⟨t, htQ, hωt⟩
    by_cases hω : ω ∈ O
    · exact Or.inl hω
    · right
      obtain ⟨t0, ht0, -, -, -, hlow⟩ := hgood ω hω
      have : t = t0 := Option.some.inj (hωt.symm.trans ht0)
      subst this
      refine hlow _ ?_
      have h1 : (t.childMaxHeight t.hub : ℝ) < ⌈(1 - ε / 2) * h⌉₊ := by
        have := Nat.le_ceil ((1 - ε / 2) * h)
        have htQ' : (t.childMaxHeight t.hub : ℝ) ≤ (1 - ε) * h := htQ
        have := mul_pos hε hh
        nlinarith
      exact_mod_cast h1
  have hnq : (Law.sizeLaw μ n Qn).toReal ≤ 2 * η := by
    have h1 := sizeLaw_le_artificial μ n hdtv Qn
    have h2 : (P (artificialTreeEvent n Qn)).toReal ≤ (P O).toReal := by
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
      rintro ω ⟨t, htQ, hωt⟩
      by_contra hω
      obtain ⟨t0, ht0, huniq, -⟩ := hgood ω hω
      have : t = t0 := Option.some.inj (hωt.symm.trans ht0)
      subst this
      exact htQ huniq
    linarith
  have hlq : (Law.sizeLaw μ n Ql).toReal ≤ 5 * η := by
    have hsub : Ql ⊆ (PlaneTree.mirror ⁻¹' Qr) ∪ Qn := by
      intro t htl
      by_cases hU : t.UniqueMaxDegree
      · left
        show (1 + ε / 2) * h ≤ (t.mirror.rightSideHeight t.mirror.hub : ℝ)
        rw [PlaneTree.rightSideHeight_mirror_hub hU]
        exact htl
      · right
        exact hU
    have h1 := sizeLaw_toReal_mono μ n hsub
    have h2 := sizeLaw_toReal_union_le μ n (PlaneTree.mirror ⁻¹' Qr) Qn
    rw [sizeLaw_mirror_toReal] at h2
    linarith
  -- the deviation event
  have hbad : {t : PlaneTree | ε ≤ |(t.height : ℝ) / h - 1|} ⊆ ((((Qd ∪ Qc) ∪ Ql) ∪ Qr) ∪ Qk) := by
    intro t ht
    have ht' : ε ≤ |(t.height : ℝ) / h - 1| := ht
    have hv := (PlaneTree.hub_spec t).1
    rcases le_abs'.mp ht' with h1 | h1
    · right
      have : (t.height : ℝ) ≤ (1 - ε) * h := by
        have : (t.height : ℝ) / h ≤ 1 - ε := by linarith
        rwa [div_le_iff₀ hh] at this
      have hc : (t.childMaxHeight t.hub : ℝ) ≤ t.height := by
        exact_mod_cast PlaneTree.childMaxHeight_le_height hv
      show (t.childMaxHeight t.hub : ℝ) ≤ (1 - ε) * h
      linarith
    · left
      have hw : (1 + ε) * h ≤ (t.height : ℝ) := by
        have : 1 + ε ≤ (t.height : ℝ) / h := by linarith
        rwa [le_div_iff₀ hh] at this
      have hmark := PlaneTree.height_le_marked hv
      by_contra hno
      simp only [Set.mem_union, not_or] at hno
      obtain ⟨⟨⟨hd, hc⟩, hl⟩, hr⟩ := hno
      have hd' : (t.hub.length : ℝ) + 1 ≤ ε * h / 2 := by
        have : ¬ (ε * h / 2 < (t.hub.length : ℝ) + 1) := hd
        linarith
      have hc' : (t.childMaxHeight t.hub : ℝ) < (1 + ε / 2) * h := by
        have : ¬ ((1 + ε / 2) * h ≤ (t.childMaxHeight t.hub : ℝ)) := hc
        linarith
      have hl' : (t.leftSideHeight t.hub : ℝ) < (1 + ε / 2) * h := by
        have : ¬ ((1 + ε / 2) * h ≤ (t.leftSideHeight t.hub : ℝ)) := hl
        linarith
      have hr' : (t.rightSideHeight t.hub : ℝ) < (1 + ε / 2) * h := by
        have : ¬ ((1 + ε / 2) * h ≤ (t.rightSideHeight t.hub : ℝ)) := hr
        linarith
      have hm : (((max (t.childMaxHeight t.hub) (max (t.leftSideHeight t.hub)
          (t.rightSideHeight t.hub))) : ℕ) : ℝ) < (1 + ε / 2) * h := by
        rw [Nat.cast_max, Nat.cast_max]
        exact max_lt hc' (max_lt hl' hr')
      have hmark' : (t.height : ℝ) ≤ (t.hub.length : ℝ) + 1 + (((max (t.childMaxHeight t.hub)
          (max (t.leftSideHeight t.hub) (t.rightSideHeight t.hub))) : ℕ) : ℝ) := by
        exact_mod_cast hmark
      nlinarith
  calc _ ≤ (Law.sizeLaw μ n ((((Qd ∪ Qc) ∪ Ql) ∪ Qr) ∪ Qk)).toReal :=
        sizeLaw_toReal_mono μ n hbad
    _ ≤ (Law.sizeLaw μ n (((Qd ∪ Qc) ∪ Ql) ∪ Qr)).toReal + (Law.sizeLaw μ n Qk).toReal :=
        sizeLaw_toReal_union_le μ n _ _
    _ ≤ ((Law.sizeLaw μ n ((Qd ∪ Qc) ∪ Ql)).toReal + (Law.sizeLaw μ n Qr).toReal) +
          (Law.sizeLaw μ n Qk).toReal := by
        gcongr
        exact sizeLaw_toReal_union_le μ n _ _
    _ ≤ (((Law.sizeLaw μ n (Qd ∪ Qc)).toReal + (Law.sizeLaw μ n Ql).toReal) +
          (Law.sizeLaw μ n Qr).toReal) + (Law.sizeLaw μ n Qk).toReal := by
        gcongr
        exact sizeLaw_toReal_union_le μ n _ _
    _ ≤ ((((Law.sizeLaw μ n Qd).toReal + (Law.sizeLaw μ n Qc).toReal) +
          (Law.sizeLaw μ n Ql).toReal) + (Law.sizeLaw μ n Qr).toReal) +
          (Law.sizeLaw μ n Qk).toReal := by
        gcongr
        exact sizeLaw_toReal_union_le μ n _ _
    _ ≤ 17 * η := by linarith

end CriticalTrees.Cauchy
