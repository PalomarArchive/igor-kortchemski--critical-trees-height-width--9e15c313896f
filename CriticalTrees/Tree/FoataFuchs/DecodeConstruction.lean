module

public import CriticalTrees.Tree.FoataFuchs.DecodeAttachments

/-! # Constructing the actual parent tree from Foata--Fuchs attachments -/

@[expose] public section

namespace CriticalTrees.FoataFuchs

variable {n : ℕ}

noncomputable def scanParent (d : Fin n → ℕ) (hd : ValidDegree d)
    (w : WordSpace d) (hn : 2 ≤ n) (v : Fin n) : Fin n :=
  if hv : v = w.val ⟨0, by omega⟩ then w.val ⟨0, by omega⟩ else
    w.val ((attachmentEquiv d hd w hn).symm ⟨v, hv⟩)

@[simp] theorem scanParent_root (d : Fin n → ℕ) (hd : ValidDegree d)
    (w : WordSpace d) (hn : 2 ≤ n) :
    scanParent d hd w hn (w.val ⟨0, by omega⟩) = w.val ⟨0, by omega⟩ := by
  simp [scanParent]

theorem scanParent_attachment (d : Fin n → ℕ) (hd : ValidDegree d)
    (w : WordSpace d) (hn : 2 ≤ n) (k : Fin (n - 1)) :
    scanParent d hd w hn (attachment d hd w k) = w.val k := by
  have hne := stepTarget_ne_first d w hn k _ (stepTarget_attachment d hd w k)
  rw [scanParent, dite_eq_right hne]
  have heq : (⟨attachment d hd w k, hne⟩ : {v : Fin n // v ≠ w.val ⟨0, by omega⟩}) =
      attachmentEquiv d hd w hn k := Subtype.ext rfl
  rw [heq, Equiv.symm_apply_apply]

theorem scanParent_of_target (d : Fin n → ℕ) (hd : ValidDegree d)
    (w : WordSpace d) (hn : 2 ≤ n) (k : Fin (n - 1)) (v : Fin n)
    (hv : stepTarget d w.val k = some v) : scanParent d hd w hn v = w.val k := by
  have heq : attachment d hd w k = v :=
    Option.some.inj ((stepTarget_attachment d hd w k).symm.trans hv)
  rw [← heq, scanParent_attachment]

theorem stepTarget_of_next_first (d : Fin n → ℕ) (w : Fin (n - 1) → Fin n)
    (k j : Fin (n - 1)) (hj : j.val = k.val + 1) (hfirst : ¬ IsRepeat w j) :
    stepTarget d w k = some (w j) := by
  have hnext : k.val + 1 < n - 1 := by omega
  have heq : (⟨k.val + 1, hnext⟩ : Fin (n - 1)) = j := Fin.ext hj.symm
  simp only [stepTarget, nextPosition?, dite_eq_left hnext, heq, ite_eq_right hfirst]

/-- Word-label ancestry descends strictly to an earlier word position.
A repeat uses an earlier occurrence; a first occurrence uses its predecessor. -/
theorem scanParent_word_reachesRoot (d : Fin n → ℕ) (hd : ValidDegree d)
    (w : WordSpace d) (hn : 2 ≤ n) (k : Fin (n - 1)) :
    ∃ r : ℕ, (scanParent d hd w hn)^[r] (w.val k) = w.val ⟨0, by omega⟩ := by
  induction k using (measure (fun k : Fin (n - 1) => k.val)).wf.induction with
  | h k ih =>
    by_cases hk : k.val = 0
    · have heq : k = ⟨0, by omega⟩ := Fin.ext hk
      exact ⟨0, by rw [heq]; rfl⟩
    · by_cases hrepeat : IsRepeat w.val k
      · obtain ⟨j, hj, hjval⟩ := hrepeat
        obtain ⟨r, hr⟩ := ih j hj
        exact ⟨r, by rw [← hjval]; exact hr⟩
      · let j : Fin (n - 1) := ⟨k.val - 1, by omega⟩
        have hj : j.val < k.val := by dsimp [j]; omega
        have hsucc : k.val = j.val + 1 := by dsimp [j]; omega
        have hp := scanParent_of_target d hd w hn j (w.val k)
          (stepTarget_of_next_first d w.val j k hsucc hrepeat)
        obtain ⟨r, hr⟩ := ih j hj
        exact ⟨r + 1, by rw [Function.iterate_succ_apply, hp]; exact hr⟩

theorem scanParent_reachesRoot (d : Fin n → ℕ) (hd : ValidDegree d)
    (w : WordSpace d) (hn : 2 ≤ n) (v : Fin n) :
    ∃ r : ℕ, (scanParent d hd w hn)^[r] v = w.val ⟨0, by omega⟩ := by
  by_cases hv : v = w.val ⟨0, by omega⟩
  · exact ⟨0, hv⟩
  · let k := (attachmentEquiv d hd w hn).symm ⟨v, hv⟩
    have heq : attachment d hd w k = v :=
      congrArg Subtype.val ((attachmentEquiv d hd w hn).apply_symm_apply ⟨v, hv⟩)
    obtain ⟨r, hr⟩ := scanParent_word_reachesRoot d hd w hn k
    refine ⟨r + 1, ?_⟩
    rw [Function.iterate_succ_apply, ← heq, scanParent_attachment]
    exact hr

/-- The source scan produces an actual rooted labelled tree, with proved reachability. -/
noncomputable def scanTree (d : Fin n → ℕ) (hd : ValidDegree d)
    (w : WordSpace d) (hn : 2 ≤ n) : LabeledTree n where
  root := w.val ⟨0, by omega⟩
  parent := scanParent d hd w hn
  parent_root := scanParent_root d hd w hn
  reachesRoot := scanParent_reachesRoot d hd w hn

/-- Word occurrences of a label biject its actual distinct children. -/
noncomputable def scanChildEquiv (d : Fin n → ℕ) (hd : ValidDegree d)
    (w : WordSpace d) (hn : 2 ≤ n) (v : Fin n) :
    {k : Fin (n - 1) // w.val k = v} ≃
      {u : Fin n // u ≠ (scanTree d hd w hn).root ∧
        (scanTree d hd w hn).parent u = v} := by
  let f : {k : Fin (n - 1) // w.val k = v} →
      {u : Fin n // u ≠ (scanTree d hd w hn).root ∧
        (scanTree d hd w hn).parent u = v} := fun k =>
    ⟨attachment d hd w k.val,
      stepTarget_ne_first d w hn k.val _ (stepTarget_attachment d hd w k.val),
      (scanParent_attachment d hd w hn k.val).trans k.property⟩
  apply Equiv.ofBijective f
  constructor
  · intro k l h
    apply Subtype.ext
    exact attachment_injective d hd w (congrArg Subtype.val h)
  · intro u
    obtain ⟨k, hk⟩ := (attachmentEquiv d hd w hn).surjective ⟨u.val, u.property.1⟩
    have hval : attachment d hd w k = u.val := congrArg Subtype.val hk
    have hp := scanParent_attachment d hd w hn k
    rw [hval] at hp
    have hword : w.val k = v := hp.symm.trans u.property.2
    exact ⟨⟨k, hword⟩, Subtype.ext hval⟩

theorem scanTree_degree (d : Fin n → ℕ) (hd : ValidDegree d)
    (w : WordSpace d) (hn : 2 ≤ n) : (scanTree d hd w hn).degree = d := by
  classical
  funext v
  have hc := Fintype.card_congr (scanChildEquiv d hd w hn v)
  rw [Fintype.card_subtype, Fintype.card_subtype] at hc
  exact hc.symm.trans (w.property v)

theorem scanTree_decodes (d : Fin n → ℕ) (hd : ValidDegree d)
    (w : WordSpace d) (hn : 2 ≤ n) : Decodes w (scanTree d hd w hn) := by
  refine ⟨?_, fun _ => rfl, ?_⟩
  · intro h
    omega
  · intro k v hv
    exact ⟨stepTarget_ne_first d w hn k v hv, scanParent_of_target d hd w hn k v hv⟩

theorem decodes_eq_scanTree (d : Fin n → ℕ) (hd : ValidDegree d)
    (w : WordSpace d) (hn : 2 ≤ n) (T : LabeledTree n) (hT : Decodes w T) :
    T = scanTree d hd w hn := by
  apply LabeledTree.ext (hT.2.1 hn)
  funext v
  by_cases hv : v = w.val ⟨0, by omega⟩
  · have hvroot : v = T.root := hv.trans (hT.2.1 hn).symm
    rw [hvroot, T.parent_root]
    change T.root = scanParent d hd w hn T.root
    rw [hT.2.1 hn, scanParent_root]
  · obtain ⟨k, hk⟩ := (attachmentEquiv d hd w hn).surjective ⟨v, hv⟩
    have hval : attachment d hd w k = v := congrArg Subtype.val hk
    have htarget : stepTarget d w.val k = some v := by
      rw [stepTarget_attachment d hd w k, hval]
    exact (hT.2.2 k v htarget).2.trans (scanParent_of_target d hd w hn k v htarget).symm

/-- Every valid word has exactly one actual fixed-degree decoded tree.
The empty word uses the unique singleton, with no invented first label. -/
theorem existsUnique_decodes (d : Fin n → ℕ) (hd : ValidDegree d) (w : WordSpace d) :
    ∃! T : Compression.DegreeFiber d, Decodes w T.val := by
  have hnpos := (Compression.positiveCount_bounds d hd).1
  by_cases hn : n = 1
  · subst n
    have hd0 : d = fun _ => 0 := by
      have hm : Compression.positiveCount d = 0 :=
        (Compression.positiveCount_bounds d hd).2.2.1.mpr rfl
      funext v
      exact (Compression.positiveCount_eq_zero_iff d).mp hm v
    have hdegree : LabeledTree.singleton.degree = d := by
      rw [hd0]
      funext v
      exact LabeledTree.degree_one _ v
    refine ⟨⟨LabeledTree.singleton, hdegree⟩, ?_, ?_⟩
    · refine ⟨fun _ => rfl, ?_, ?_⟩
      · intro h
        omega
      · intro k
        exact Fin.elim0 k
    · intro T _
      exact Subtype.ext (Subsingleton.elim _ _)
  · have hn2 : 2 ≤ n := by omega
    refine ⟨⟨scanTree d hd w hn2, scanTree_degree d hd w hn2⟩,
      scanTree_decodes d hd w hn2, ?_⟩
    intro T hT
    exact Subtype.ext (decodes_eq_scanTree d hd w hn2 T.val hT)

/-- The actual decoder is selected only from the proved unique tree existence. -/
noncomputable def decode (d : Fin n → ℕ) (hd : ValidDegree d)
    (w : WordSpace d) : Compression.DegreeFiber d :=
  (existsUnique_decodes d hd w).choose

theorem decode_decodes (d : Fin n → ℕ) (hd : ValidDegree d) (w : WordSpace d) :
    Decodes w (decode d hd w).val :=
  (existsUnique_decodes d hd w).choose_spec.1

theorem decode_unique (d : Fin n → ℕ) (hd : ValidDegree d) (w : WordSpace d)
    (T : Compression.DegreeFiber d) (hT : Decodes w T.val) : T = decode d hd w :=
  (existsUnique_decodes d hd w).choose_spec.2 T hT

end CriticalTrees.FoataFuchs
