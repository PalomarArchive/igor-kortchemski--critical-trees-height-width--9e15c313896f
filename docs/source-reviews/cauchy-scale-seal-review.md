# Sealing re-audit: `lem:equiv`, `rk:anbn`, `lem:cvproba`, `eq:hnbn` — 6 November 2026

Reviewer: Claude Sonnet subagent, author of none of the code. **Seal PASS, axioms PASS.**
Diff `4497a1f..HEAD` of `Cauchy/KeyScaleStatements.lean`: one import and five
`sorry → exact` replacements; provider statements in `Cauchy/ScaleKeyProofs.lean`
identical up to names. No `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`opaque`
or `set_option` in the chain. Axioms: `docs/source-reviews/cauchy-scale-key-axioms-output.txt`
(only `propext`, `Classical.choice`, `Quot.sound`).

Route departures (to record in the formalization report):
- `lem:equiv` (1): no Karamata Abelian theorem; $\ell_\star/T\to1$ proved directly
  (reviewed earlier); integer shift $+2$ handled by real-threshold comparison (R9).
- Both quantile conventions $a$ (for $X$) and $a'$ (for $Y$) are covered; their ratio
  tends to 1 (`quantile_ratio_tendsto_one`).
- `lem:equiv` (2): $V$ slowly varying via $V/W\to1$ and an eventual-positivity transfer.
- `rk:anbn`: $L=o(\ell_\star)$ by Potter-dominated tail comparison (no BGT 1.5.9b);
  regular variation of $a,b$ proved by dilation/level-quantile arguments.
- `lem:cvproba`: corrected R6 bounds and an explicit rapid-variation lemma for the
  actual inverse; no derivative/exponential (Nagaev–Wachtel ODE) argument; $\varepsilon\ge1$ separate.
- `eq:hnbn`: $\log b_n\sim\log n$ by $a_n\le b_n\le n$ and $\log L(x)/\log x\to0$ (no BGT 1.3.6).
