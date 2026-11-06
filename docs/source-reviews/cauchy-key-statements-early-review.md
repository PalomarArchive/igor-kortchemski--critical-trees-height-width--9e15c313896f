# Early statement review: Cauchy scale sequences and key statements — 6 November 2026

Reviewer: Claude Sonnet subagent (native, `model: sonnet`), independent of the author
(the Claude Opus coordinator). Read-only; no Lean probes run by the reviewer.
Targets: `CriticalTrees/Cauchy/ScaleSequences.lean`, `KeyScaleStatements.lean`,
`KeyMainStatements.lean` at commit `4497a1f`. Both statement modules elaborated
(`lake build`, 3716 jobs, exit 0, only the registered `sorry` warnings).

**Overall verdict: PASS-with-notes, no FAIL.**

- Definitions: PASS-with-notes. Quantile predicates match source 312 and
  `eq:defanbn` (real, non-strict thresholds, arbitrary sequences); `centering`
  is integrable and has the printed sign; `SeqRegularlyVaryingOne` matches the
  source convention (slightly weaker: no built-in measurability).
- `key_lem_equiv`: PASS-with-notes. Conjunct 1 is the printed statement; the
  mixed-quantile conjuncts are stronger than printed but believed true via the
  quantile bridge $a'_n/a_n\to1$, which providers must prove.
- `key_rk_anbn`: PASS. All conjuncts are printed claims (lines 599, 724–727).
- `key_lem_cvproba`, `key_lem_cvproba_step`: PASS-with-notes. Real threshold
  encoded by `⌈x⌉₊`; the `_step` form is the single-symbol reading.
- `key_scale_orders`: PASS (junk values only at small $n$).
- `key_thm_heightCauchy`, `key_cor_width`, `key_cor_hw`: PASS / PASS-with-notes.
  Faithfulness at all sizes relies on admissibility of large sizes.

Evidence requested by the reviewer, supplied by the coordinator:
`IsLocalCauchy.admissibleAtTop_eq_atTop` (Cauchy/LocalCauchy.lean:48) and
`survival_zero` (Cauchy/SurvivalRecurrence.lean:52) exist and are integrated.
The provider proof of `key_cor_hw` must use the PGF-derived decreasing scale,
not arbitrary slow variation (finding R9).
