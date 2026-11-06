# Astra Ultra approval review of the 11 key statements — 6 November 2026

Reviewer: GPT 6 Astra, effort `ultra` (root agent; the session log also records three internal
helper sub-agents at `xhigh`), read-only, via `codex_worker.py`; brief
`.orchestration/astra-approval/brief.md`. Verbatim result follows.

Reviewed at commit `5ba0f0d1c0ba7b645fc231c814eab12994de68da`. No files changed; no builds or compilation run. These verdicts concern statement fidelity, not proof certification.

1. **`key_lem_equiv`: APPROVE.** The centering, tail first moment, and two integral scales match the source. The four conjuncts correctly resolve the reused symbol $a_n$: they cover both the increment quantile and an independently chosen offspring quantile. This is a valid strengthening, supported by their asymptotic equivalence. Requiring both quantiles does not weaken the single-quantile assertions: an offspring quantile is available by adding one to any increment quantile. No fix needed.

2. **`key_rk_anbn`: APPROVE.** The statement retains $nL(a_n)\sim a_n$, regular variation of both sequences, divergence of $b_n$, $b_n\sim n\ell_\star(a_n)$, $a_n/b_n\to0$, and $L=o(\ell_\star)$. It quantifies over every qualifying witness $L$, without selecting a favorable one. `SeqRegularlyVaryingOne` correctly uses the source’s floor-extension convention. The printed intermediate equivalent $a_n/b_n\sim L(a_n)/\ell_\star(a_n)$ follows from the stated equivalents. See the measurability note below.

3. **`key_lem_cvproba`: APPROVE.** This preserves both limits for every $\varepsilon>0$, with $b_n$ defined from the increment quantile and $h_n$ from the introduction’s offspring quantile. For integer-valued nonnegative height, `survival μ ⌈x⌉₊` is exactly $\mathbb P(H\ge x)$, including negative thresholds. When $\varepsilon\ge1$, the lower threshold is eventually nonpositive, its survival probability is one, and the conclusion reduces correctly to $b_n\to\infty$. This is the right resolution of R6/R9; no fix needed.

4. **`key_lem_cvproba_step`: APPROVE.** This faithfully covers the alternative, single-symbol reading in which the height scale uses the increment quantile. Quantile equivalence justifies that reading; ceiling and $\varepsilon\ge1$ behavior remain correct. No fix needed.

5. **`key_scale_orders`: APPROVE.** The three conclusions are precisely $b_n=o(n)$, $\log b_n\sim\log n$, and $h_n/\log n\to\infty$. The height scale uses the introduction convention. Eventual positivity and divergence exclude problematic logarithms and zero denominators asymptotically. No fix needed.

6. **`key_thm_heightCauchy`: APPROVE.** Both normalizations match `thm:heightCauchy0`, for every admissible real offspring-quantile sequence. Vanishing absolute-deviation probabilities for every positive $\varepsilon$ express convergence in probability exactly; using deviation $\ge\varepsilon$ is equivalent to the usual $>\varepsilon$ convention. Height counts edges and width counts the largest generation. No fix needed.

7. **`key_cor_width`: APPROVE.** The increment quantile and centering are exactly those of Section 3:
   $b_n=-n\mathbb E[X\mathbf1_{\{|X|\le a_n\}}]$.
   The sign and real truncation threshold are preserved. R1/R12’s missing queue offset affects a supporting finite inequality, not this limit. No fix needed.

8. **`key_cor_hw`: APPROVE.** The order $\forall\delta>0\,\exists K\,\forall^\infty n$ is the correct $O_{\mathbb P}(n\log n)$ assertion. The witness may depend on $\mu,\delta$, but not on $n$. Allowing real $K$ without an explicit positivity premise is harmless: replace it by $\max(K,1)$. The product is nonnegative, so no absolute value is missing. No fix needed.

9. **`key_thm_dTVLoc`: APPROVE.** The decisive quantifier order is “eventually in $n$, for every event $A$,” giving uniform event control and hence total-variation convergence. Integer lists faithfully represent the supported paths in $\mathbb R^{n+1}$. For $n\ge1$, the bridge-membership test defining `artificialWord` is exactly $S_{n-1}\le0$; the appended increment, Vervaat rotation, and fallback path match the intended construction. Both explorations are included. No fix needed.

10. **`key_prop_W`: APPROVE.** The negative-time extension, floor indexing, terminal value, increment normalization, and deterministic limit all match the source. Continuous strictly increasing maps fixing both endpoints are homeomorphisms of $[-1,1]$, so `SkorokhodClose` gives the usual $J_1$ neighborhood criterion. The paths are càdlàg. Concentration in every such neighborhood is equivalent to convergence in distribution to the deterministic limit, even with varying underlying probability spaces. The breadth-first assertion is retained fully; equality of exploration laws resolves R11.

    Precision note: existence of a time change achieving error $\le\varepsilon$ need not equal membership in the closed ball for an infimum-defined metric. Quantification over every $\varepsilon>0$ makes the convergence assertions equivalent nonetheless. No statement change is needed.

11. **`key_thm_stochastic_order`: APPROVE.** The orientation is correct: the more skewed sequence precedes the less skewed one, and its height CDF is larger. Arbitrary distinct indices, permutations, and transitive closure encode the intended order on equivalence classes. The positive-donor condition prevents truncated natural subtraction without excluding any valid source step. Sum preservation supplies validity of $d'$; positive size and sum $n-1$ make both tree sets nonempty. The cardinality ratio is therefore the genuine uniform-law CDF, for every real threshold. No fix needed.

Two shared qualifications matter:

- **Slow variation:** the Lean statements use the standard measurable interpretation already explicit in `IsLocalCauchy`. This is the appropriate reading for the source’s regular-variation arguments. The manuscript’s terse ratio-only definition should explicitly mention measurability; it is not implied by ratio convergence alone.
- **Conditioning and junk values:** local Cauchy implies $\mu_0>0$ and eventually positive $\mu_k$, so every sufficiently large size is admissible. Thus all-size limits preserve the source’s admissible-size convention. Event probabilities are finite, and the scales are eventually positive; zero laws, totalized division, and initial-index conventions do not make these statements vacuous.

The recorded source errors do not require changing these eleven statements.

OVERALL: APPROVE