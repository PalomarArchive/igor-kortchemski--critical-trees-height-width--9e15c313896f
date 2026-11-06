# Early statement review: `thm:stochastic_order` — 6 November 2026

Reviewer: Claude Sonnet subagent, independent of the author (Claude Opus coordinator).
Targets: `CriticalTrees/Optimality/StochasticOrderDefs.lean`, `KeyStochasticOrder.lean`.
Lean probe (reviewer): `SkewCover ![2,0,0] ![1,1,0]` proved; `¬ SkewCover ![1,1,0] ![2,0,0]` by `decide`.

**Verdict: PASS** for `SkewStep`, `SkewCover`, `SkewPrecedes`, `degreeHeightCDF`;
**PASS-with-notes** for `key_thm_stochastic_order`.

- Orientation: `d ≺ d'` means `d` is the more skewed sequence; the conclusion
  `degreeHeightCDF d' t ≤ degreeHeightCDF d t` is $H(T_d)\preceq_{st}H(T_{d'})$,
  as in source 1285–1290 and AD22 Theorem 9; consistent with the use at 1295–1305.
- `SkewPrecedes` (transitive closure) is irreflexive (each step raises $\sum d_i^2$).
- `0 < n` is redundant (no step exists for $n\le1$); nonemptiness of $T_d$ is implied
  by $\sum d=n-1$, so the junk value $0/0$ is never reached.
- Low-severity wording note: the source's "higher in the partial ordering"
  means less skewed under the printed cover convention.
