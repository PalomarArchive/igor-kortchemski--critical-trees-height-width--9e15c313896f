# Sealing re-audit: `thm:stochastic_order` (AD22 Theorem 9) — 6 November 2026

Reviewer: Claude Sonnet subagent, author of none of the code. **Seal PASS; axioms PASS**
(`docs/source-reviews/stochastic-order-axioms-output.txt`: `propext`, `Classical.choice`,
`Quot.sound`). Diff of `Optimality/KeyStochasticOrder.lean` since `ab95e35`: one import and
`sorry → exact stochastic_order_height ...`; `StochasticOrderDefs.lean` unchanged. No
forbidden tokens; one `set_option linter.unusedVariables false` (the premises `0 < n` and
$\sum d=n-1$ are not needed: the proof holds for all sequences, `degreeHeightCDF` being
totalized). Prover: GPT 6.1 Sol (medium, then high after a coordinator analysis).

Route: AD22 Section 4. Classes keyed by the unordered pair of oriented cut keys
(root, cut-parent map) of the two vertices (Prop 27 `class_count_skew_step`; Prop 28
`class_height_step`, with both ancestor orientations treated directly; Lemma 29 in
`Probability/EggsBasket.lean`); summation over classes with cross-multiplied counts
(`finite_partition_cdf_le`) instead of conditional probabilities. The printed class sizes
are replaced by an explicit multiplicity (`cutClassMultiplicity` ∈ {1, 2}, equal to 2 exactly
when the swap fixes the cut key), which repairs the counting gap noted by the coordinator.
Real thresholds reduced by `Nat.floor`. Issues: LOW only (stale "registered hole" wording).
