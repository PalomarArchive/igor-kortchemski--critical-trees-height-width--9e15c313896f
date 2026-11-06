# Sealing re-audit: `cor:hw`, `prop:W` — 6 November 2026

Reviewer: Claude Sonnet subagent, author of none of the code. **Seal PASS and axioms PASS**
for `key_cor_hw` and `key_prop_W` (rerun: `propext`, `Classical.choice`, `Quot.sound`). Only
imports and `sorry → exact` lines changed in the key files; provider statements identical;
no forbidden tokens in HeightWidthProduct, FunctionalLimit, FunctionalLimitProof,
MainHeightProof, MainWidthProof, DTVLocProof.

`prop:W`: explicit time change `t ↦ t + c(1 - |t|)` with `c = (n - r)/n ∈ (0, 1/4]`
(`r` the Vervaat first-minimum index), checked to be a time change and to give `ε`-closeness on
all of `[-1, 1]`, including the jump at 0 and `t = 1`. `cor:hw`: deterministic bound
$h_n w_n\le C n\log n$ from `scale_product_le`, then a union bound with $K=4C+1$.

Departures: `prop:W` proved directly from TV closeness to the artificial excursion, the
maximal weak law and an explicit time change (no KR19 Prop. 24 / functional stable limit);
convergence in distribution to a deterministic limit encoded through $J_1$-closeness
probabilities (standard equivalent); breadth-first case by equality of laws; `cor:hw` uses the
proved scale equivalences. Issues: LOW only (stale docstrings, fixed).
Provers: Kimi K3.1 Pro (`prop:W`, `cor:hw`).
