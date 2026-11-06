# Handover — Claude-coordinated campaign, 6 November 2026

**All 23 named results are proved, sealed and independently re-audited**, plus both
numbered remarks. Full build `lake build`: 4361 jobs, exit 0, no `sorry`
(`verification/build-output-2026-11-06.txt`); all paper-facing exports depend only on
`propext`, `Classical.choice`, `Quot.sound` (`verification/campaign-axioms-output.txt`).
Key statements (exact declarations) are in `CriticalTrees/Cauchy/Key*.lean` and
`CriticalTrees/Optimality/KeyStochasticOrder.lean`; early statement reviews and sealing
re-audits are in `docs/source-reviews/` (`*-early-review.md`, `*-seal-review.md`). **Approved
by the user on 6 November 2026, conditionally on Astra Ultra's review, which approved all 11
(`docs/source-reviews/astra-ultra-key-statements-approval.md`).**

New today: `lem:equiv`, `rk:anbn`, `lem:cvproba`, `thm:stochastic_order` (AD22 Thm 9),
`thm:dTVLoc` (KR19 Thm 21, reproved with a self-contained local one-big-jump estimate),
`prop:W` (both explorations), `cor:width`, `thm:heightCauchy0`, `cor:hw`; plus word
multinomial count/example 60, the a.s. longest-run law, DFS/BFS law equality, Le Gall's
height formula. Route: `docs/references/cauchy-probabilistic-blueprint.md` (Astra research,
Opus audit `cauchy-blueprint-audit.md`). New source findings R11–R13 in the report.

Also closed later the same day (all audited, standard axioms): condensation (max degree ∼ $b_n$,
second degree $o(b_n)$), the scalar Cauchy limit in corrected form (R13), all three explicit
examples (third with formal refutation of the printed equivalents, R7) and their
$\Theta_{\mathbb P}$/$o_{\mathbb P}$ height·width products, the open-questions equivalence claim, the
source's own printed proofs of `thm:critical_short_trees0` (`critical_short_wide_printed`) and of
`lem:1` (derivative route, finding R14). Final evidence: `lake build` 4426 jobs, exit 0, no
`sorry`; 37 exports in `verification/campaign-axioms-output.txt`, standard axioms only.

The current coverage table in FORMALIZATION_REPORT.md distinguishes closed
unnamed results and remaining obligations. In particular the scalar Cauchy limit,
examples, condensation and open-question equivalence are now recorded as closed;
the full exponential hub-depth law, background regimes, some prose claims and
general cited theorems remain outside the proved coverage.

For publication, use the isolated candidate and the current readiness review in
docs/PUBLICATION_READINESS.md. The development and candidate have no Git remote
at this checkpoint. The named proof campaign and the historical notes below
must not be confused with official Palomar verification.

The previous handover (3 November, Codex coordination) follows for history.

---

# Handover — active checkpoint, 3 November 2026

The campaign is active and incomplete. Continue the assigned proof work; do not
restart foundations, reinstall Lean or replace proof work with another roadmap.

## Verified milestone

Both exact main results are proved and independently reviewed:
`CriticalTrees.Universal.critical_height_width` and
`CriticalTrees.Optimality.critical_short_wide`. The latter proves the unchanged
source `thm:critical_short_trees0`: for every $f:\mathbb N\to\mathbb R$ tending
to infinity, one critical offspring law has both strict-event admissible-size
probability limsups equal to one, for height $<f(n)\log n$ and width $>n/f(n)$.
No global positivity, monotonicity or sublinearity assumption was added.
Both limits use the same law and the same strictly increasing admissible
subsequence. The unary boundary in the universal theorem remains explicit.

Coverage is **15 of 23 named results, plus the degrees remark**. This is a count,
not an effort estimate. Cauchy main results and retained substantive/bypassed
source arguments remain open; see FORMALIZATION_REPORT for the inventory.

## Integrated evidence and review

- Full build: **4262 jobs**, exit0, `verification/build-output.txt`, terminal8563.
- Axiom batch: **494 selected closures**, exit0, `verification/axioms-output.txt`,
  terminal83487; root parsed all closures, only `propext`, `Classical.choice`, `Quot.sound`.
- Exact no-hole source examples: `verification/OptimalityEvidence.lean`, with
  actual elaboration in `docs/source-reviews/optimality-completion-types-output.txt`,
  terminal86642, exit0.
- Exact optimality headline and supporting fixed-degree height bound:
  completion PASS in `docs/source-reviews/optimality-completion-review.txt`, raw
  JSON `optimality-completion-claude.json`, terminal45636, exit0. Actual reviewer
  was Claude Sonnet5.5 High, `is_error=false`, no permission denials. The review
  inspected source and saved evidence; it did not rerun the build.

Reuse unchanged earlier reviews: universal-completion, bijection-height,
inverse-coupling, encoder-sampling, labeling-completion, u05-fiber-word,
ratio-llt, llt-completion, local-deviation-completion and large-degree-completion.
O01 and O03 retain their explicitly corrected statements; full unchanged O02
and O04 are proved. Do not silently restore the source's false unguarded
zero-denominator quotient or missing LLT normalization factors.

## Optimality proof correspondence and retained obligations

The checked alternative height proof uses actual parent assignments, root/word
equivalence and a simple avoiding parent path. History-dependent position
permutations remain injective because the image prefix recovers their history;
no independence assumption replaces this argument. Summing root/start choices
gives $n^2$. The exact nonnegative prefix-count recurrence handles empty
histories without negative conditional factors and yields exponential avoidance.
The actual conditional degree mixture and labeling bridges transfer this to
size-conditioned tree height. Ceiling estimates and $g=f/16$ combine with O04
on the same law/subsequence; width is at least maximal degree.

This proves the O07 headline while bypassing O05 (AD22 stochastic order), O06
(one-hub majorization/compositions/stars-and-bars), square-root/sublinear-function
reductions and the stronger printed $o_{\mathbb P}$/$\omega_{\mathbb P}$ arguments.
Those arguments remain explicitly unproved. The simple Foata–Fuchs gap bound
previously considered is not used. Full almost-sure longest-run behavior,
word multinomial count/example 60 and other inventory obligations remain open.

## Current Cauchy C06/C07 helper milestone

The actual critical non-unary survival estimate is proved for every $n\ge0$:
`Cauchy.survival_ratio_bound` and `exists_survival_ratio_bound`, with explicit
constant $2/(1-\mu_0)^2$. Actual tail-series/summability, arbitrary-PMF recurrence
and finite-tree height semantics are also proved. Completion PASS is in
`docs/source-reviews/survival-completion-review.txt` and its raw JSON,
terminal41892 exit0, actual Claude Sonnet5.5 High, `is_error=false`, no denials.
The reviewer used the saved build/axiom outputs rather than rebuilding.
`verification/SurvivalEvidence.lean` and
`docs/source-reviews/survival-completion-types-output.txt` give exact no-hole
examples/types, terminal24039 exit0. Unchanged foundational reviews were reused.

Integrated modules: SurvivalDefinitions, TailCoefficients, PGFSeries,
ResidualSeries, SurvivalRecurrence, ResidualBounds, SurvivalEstimate and
SurvivalHeight. NatTailSum, PowerPrefix and BernoulliDeficit are integrated
generic dependencies. The finite-tree height bridge is complete, including
$n=0$: extinction by $n$ means height $<n$, and actual a.s. finiteness yields
the unconditioned weighted finite-tree height tail. Do not list it as missing.

The printed derivative/integrated exponential route remains unproved; the
checked alternative uses a Bernoulli cross inequality and inverse-square bound.
Final Cauchy main theorems remain open.

The complete actual inverse bridge and corrected critical-law `lem:2`/`lem:3`
helpers now have completion PASS in
`docs/source-reviews/inverse-survival-completion-review.txt`, raw JSON
`inverse-survival-completion-claude.json`, terminal38900 exit0, actual Claude
Sonnet5.5 High, `is_error=false`, no denials. Early review 19795 passed too.
The exact command `lake env lean verification/InverseSurvivalEvidence.lean`
**did run and exited0**, terminal6734; output
`docs/source-reviews/inverse-survival-completion-types-output.txt`. This is the
coordinator's confirmed execution/status, resolving the reviewer's uncertainty;
no new run is claimed. Reviewer used saved evidence and targeted axiom checks;
root checked all 389 closures against the standard permitted set.

New integrated modules: ResidualRegularity, InverseDefinitions, IntegralScale,
InverseScale, InverseContinuity, GenerationIntegral, ScaleDerivative,
InverseIntegral, InverseBounds, InverseLogLimit and SurvivalLimit. Generic
PositiveIntegralScale and AntitoneSumIntegral are integrated too. Range, both
inverse identities, inverse continuity and limit zero are proved for the
actual inverse. Endpoint-safe substitution and strict generation rectangles
supply `inverse_survival_bounds`; the corrected range is $n\ge1$, since the
printed strict zero-index bound is false. The left-endpoint sum correction is
retained/absorbed, and $Q_i\le F(i)$ includes equality at zero.
`inverse_log_div_tendsto_zero` uses an actual integral identity and discrete
Cesàro squeeze. No missing inverse or regularity hypothesis is assumed.

## Scale bridges and current named coverage

Scale-bridge completion PASS: `docs/source-reviews/scale-bridge-completion-review.txt`,
raw JSON `scale-bridge-completion-claude.json`, terminal38051 exit0, actual
Claude Sonnet5.5 High, `is_error=false`, no denials. The exact command
`lake env lean verification/ScaleBridgeEvidence.lean` exited0, terminal60217;
status is recorded in `docs/source-reviews/scale-bridge-check-status.txt` and
output in `scale-bridge-completion-types-output.txt`. The review reused prior
proof reviews and coordinator-confirmed checks rather than rebuilding.

**Named coverage is now 15/23 plus the degrees remark:** exact LocalSurvival
exports prove lem1, corrected lem2 ($n\ge1$) and lem3 from explicit criticality,
ratio slow variation and the local mass formula for integers $n\ge1$.
Non-unarity is derived. Separate reviewed `survival_eq_tsum_height_of_critical`
supplies $Q_n=\mathbb P(\mathsf{Height}\ge n)$; no combined wrapper/height
packaging theorem is claimed. The weak hypotheses suffice for both standard
real-function and canonical-sequence source readings; their converse equivalence
is not needed for these counts.

ScaleDefinitions, ScaleBridges, LocalMass, LocalSurvival, ReciprocalIntegral,
SlowVariationNonzero, MonotoneSublinear, SurvivalScaleLimit and InverseRealLogLimit
are integrated. The PGF identity and actual reciprocal integral bridge are
proved. Slow variation of the defined $\ell_\star$ and $V$ is not assumed or
proved. The 4210/389 and 4219/401 evidence belongs to earlier checkpoints;
the current integrated checkpoint is recorded below.

## Current C01 interface and analytic support

The local-Cauchy interface and generic UCT/Potter closure now have completion
PASS in `docs/source-reviews/local-cauchy-completion-review.txt`, raw JSON
`local-cauchy-completion-claude.json`, terminal80269 exit0, actual Claude
Sonnet5.5 High, `is_error=false`, no denials. The reviewer did not rebuild or
independently confirm source/output freshness; coordinator-confirmed unchanged
inputs and runs are recorded in `local-cauchy-check-status.txt`.
`lake env lean verification/LocalCauchyEvidence.lean` exited0, terminal77603,
with output `local-cauchy-completion-types-output.txt`. Root parsed all 421
axiom closures; the reviewer read the new entries and spot-checked the batch.
That historical checkpoint was 4234/421; the later tail checkpoint was 4241/431; later first-moment evidence was 4254/460; current library evidence is 4262/494.

LocalCauchyDefinitions, LocalCauchy, ScaleLimits and Law/EventualAdmissible are
integrated/reviewed. `IsLocalCauchy` explicitly assumes measurable, eventually
positive real-witness slow variation and the integer mass formula with
`Law.IsCritical`; no desired analytic conclusion is bundled. The one-way
canonical-profile bridge, non-unarity, eventual support and all-large-size
admissibility are proved. `ellStar_tendsto_zero` holds for every critical law;
`scaleIntegral_tendsto_atTop` needs critical non-unarity. No converse
real-witness/floor equivalence or slow variation of $\ell_\star,V$ is claimed.
The duplicate `StableTrees.IsCritical` constant still needs care across APIs.

The formerly missing generic moving-shift, compact uniformity, UCT and
one-sided upper Potter results are **proved, integrated and reviewed**, without
monotonicity of $L$. The moving-shift proof uses convergence in measure,
translated bad-set volumes and a union-bound good point; compactness upgrades
sequential convergence to uniformity. Log coordinates and unit-step growth
then give the upper Potter estimate. No two-sided bound is advertised.
Named coverage stays 15/23 plus degrees; final Cauchy theorems remain open.

## Integer tail Karamata checkpoint (4241 jobs)

Completion PASS: `docs/source-reviews/tail-karamata-completion-review.txt`, raw
JSON `tail-karamata-completion-claude.json`, terminal76367 exit0, actual Claude
Sonnet5.5 High, `is_error=false`, no denials. `local_tail_karamata` and
`tail_probability_ratio_tendsto_one` prove the actual integer probability-tail
assertion $\mathbb P(Y\ge n)\sim L(n)/n$. Named count remains 15/23 plus degrees.
`lake env lean verification/TailKaramataEvidence.lean` exited0, terminal69220;
status in `tail-karamata-check-status.txt`, output in
`tail-karamata-completion-types-output.txt`. Full 4241/431 command/status records
and all-closures parsing are the coordinator's; the reviewer did not rerun or
read every older axiom line.

FloorIntegral, SlowVariationMovingRatio, TailKernelLimit, TailKernelBound,
TailKernelIntegral, TailKernelConvergence and TailKaramata are integrated.
The exact atom step integral and positive dilation identify the actual tail;
UCT supplies the pointwise limit and Potter gives integrable $Ct^{-3/2}$
domination. Real-threshold tails and arbitrary quantiles are still separate.
The printed $Y\ge a_n+2$ replacement is exact only at appropriate integer
thresholds; real $a_n$ requires a proved floor/ceil-corrected event identity.

## First-moment completion checkpoint (4254 jobs)

The actual first-moment properties are proved/integrated: critical real
integrability and expectation one, genuinely Summable truncated atom series,
vanishing tail expectations, antitonicity/measurability, all-real local tail
positivity and coefficient/tail ratio zero, and real-argument slow variation.
`tailFirstMoment_slowlyVarying` takes only `IsLocalCauchy μ`;
`local_coefficient_tailFirstMoment` includes all-real positivity AND the ratio
limit. Criticality, integrability and summability are proved, not extra premises.

Current exact evidence is in `docs/source-reviews/tail-mean-check-status.txt`:
full build 4254 jobs, terminal35597 exit0; all 460 axiom closures, terminal3172
exit0, parsed by root as standard;
`lake env lean verification/TailMeanEvidence.lean`, terminal31094 exit0, with exact no-hole
examples/types in `tail-mean-completion-types-output.txt`. Focused
Basics/Positive34533, Integral21069, Ratio69941 and SlowVariation12058 passed;
subsequent lint cleanup passed the full build. Actual Claude Sonnet5.5 High
completion review1626 now has PASS in `tail-mean-completion-review.txt`, raw JSON
`tail-mean-completion-claude.json`, exit0, `is_error=false`, no denials. Reviewer
read selected axiom entries only and did not rerun checks or establish source/
output freshness; root parsed all 460 and recorded frozen inputs. Named count
stays 15/23.

TailMeanDefinitions, TailMeanBasics, TailMeanPositive, TailMeanIntegral,
TailKernelBand, TailMeanRatio, TailMeanSlowVariation, Law/CriticalRealMean,
Probability/TruncatedIntegral, FloorRealIntegral and MonotoneSlowVariation are
integrated. Earlier pending/unverified statuses are superseded by these checks.

The actual weighted floor integral and fixed-band logarithmic limit give
$T(n)/L(n)\to\infty$, so $L(n)/T(n)\to0$ with a genuine positive denominator.
Exact band differences then give integer dilation ratios, and proved antitone
interpolation gives full real slow variation. The tail mean's monotonicity is
proved; no monotonicity of $L$ is assumed. This direct route bypasses the cited
Abelian theorem but leaves the source's $T\sim\ell_\star$ equivalence unproved.

## Current actual Abelian equivalent and regularity (completion PASS)

The specific source712–718 real equivalent is now proved/integrated:
`ellStar_div_tailFirstMoment_tendsto_one μ hμ`. Source696 actual ellStar slow
variation, global pgf/ell/ellStar measurability, positive/continuous ellStar on
$[1,\infty)$, and genuine V-integrand interval integrability on1..y are proved.
The root entry imports ScaleRegularity. New integrated modules are
ResidualAtomKernel, TailMeanArea, AbelianTailMean, ScaleRegularity and generic
SlowVariationEquivalent, Reciprocal, SmallFactor and Integral helpers.

Current library build8563 exited0 with 4262 jobs; axiom83487 exited0 with 494
closures, all parsed by root as standard permitted. Exact
`lake env lean verification/AbelianTailMeanEvidence.lean`48750 exited0; output
`abelian-completion-types-output.txt`, status `abelian-check-status.txt`.
Completion review78155 has PASS in `abelian-completion-review.txt`, raw JSON
`abelian-completion-claude.json`, actual Claude Sonnet5.5 High, exit0,
`is_error=false`, no denials. Reviewer did not rerun checks or parse all 494;
root parsed every closure and recorded frozen inputs.
Early Target A PASS1626 is reused; Target B V slow variation remains open.
The specific equivalent uses actual residual-kernel expectations, genuine
Fubini and a direct Abelian squeeze. It does not prove the general cited BGT
Abelian theorem. Named coverage stays 15/23 plus degrees.

## Next actual W scale (focused PASS; integration/review pending)

TailScaleDefinitions focused71101 PASS defines the actual
$W(y)=\int_1^y dx/(xT(x))$. TailScaleTarget2047 elaborated exit0; review78155
now gives early PASS to all 4 targets: W-integrability, W slow variation plus
divergence, V/W→1 and TW→∞. New Cauchy/TailScale.lean passed focused gate31688 cleanly (3836 jobs),
with exact source-premise exports `intervalIntegrable_tailScaleIntegrand`,
`tailScaleIntegral_slowlyVarying_and_tendsto` and
`tailFirstMoment_mul_tailScaleIntegral_tendsto_atTop`. It is frozen/unintegrated
with focused evidence14425 exit0: `verification/TailScaleEvidence.lean`
directly imports TailScale and checks three exact no-hole examples/types and
six axiom closures. Output: `docs/source-reviews/tail-scale-focused-evidence-output.txt`;
root read all six, standard permitted axioms only, no errors. This is separate
from the root 494-closure batch. W remains unintegrated and has no completion
review; no integrated paper milestone or count change is claimed. V/W remains open, followed by V slow variation;
V divergence alone already has a reviewed theorem.

Generic LogIntegralBounds80799 passed focused; LogIntegralGrowth and
LogIntegralSlowVariation have clean focused PASS58984 (3525 jobs), including
Growth cleanup. All LogIntegral files and TailScale files are outside 4262/494.
Next root-only command if a refresh is needed:
`lake build CriticalTrees.Cauchy.TailScale` (already focused-passed). Then either
finish V/W first for a coherent batch or integrate W with current default
build, extended selected axioms and exact evidence, followed by scoped
completion review. No build or Claude review is active.

Use H=1/T, whose positivity and monotonicity follow from proved actual T
properties; `Probability.slowlyVarying_inv` supplies H slow variation. Exact
available Probability helpers: `intervalIntegrable_monotone_div_id`,
`monotone_log_integral_tendsto_atTop`,
`slowlyVarying_log_integral_div_tendsto_atTop`,
`slowlyVarying_monotone_log_integral`. They give genuine W, W∞, W slow variation
and TW∞. Do not add these as assumptions.

The remaining V/W comparison needs an actual finite-prefix integral-ratio
lemma and W divergence. To transfer slow variation to V, extend the equivalence
helper to **eventual** positivity; its current global positivity premise cannot
hold for W because W(1)=0 and W<0 below1. Retain the separate source788 target
ellStar(y)*V(y)→∞, obtained later from (ellStar/T)*(TW)*(V/W).

Coordinator clarification: the review's two absence comments are false.
`pgf_eq_ellStar` already exists at Cauchy/ScaleBridges.lean:17 and
`ellStar_tendsto_zero` at Cauchy/ScaleLimits.lean:15; both were integrated and
reviewed earlier. Do not reopen or re-review them.

Operational exception: read-only TailScaleTarget2047 had not yet reported
termination when independent LogIntegralBounds25924 started. Both terminated,
inputs were stable/disjoint, and no result corruption was observed. Subsequent
gates are strictly sequential; no automatic flawless-scheduling claim is made.

Full `lem:equiv`, `rk:anbn`, arbitrary real quantiles and Y/X compatibility,
rapid variation, stable limits, KR19 and final Cauchy theorems remain open.
Real-witness/floor converse, the $\lfloor a_n\rfloor+2$ event correction for
sufficiently large noninteger real thresholds, R6,
derivative/exponential bypass and all other source obligations remain explicit.

Brief retrospective: coordinator reports root + one native Sol Medium proof
worker + one Claude Sonnet High reviewer, with no effort escalation. Common
repairs were explicit beta/function-eta reduction, `simp`/`one_mul` normalization
and missing imports. Focused gates typically took4–6 seconds; full 4262 passed.
The overlap exception above remains explicit. Raw `modelUsage` for two Claude
runs totals 44283 output tokens, including 26775 thinking tokens (not additional),
54 input, 140882 cache creation and 986049 cache read. These are not whole-campaign
totals. Codex worker-token totals are unavailable; quota 28% was not exhaustion.
No automatic quota/scheduling control or model-setting inspection is claimed.

## Coordination and environment

All existing integrated inputs are frozen. Root alone schedules and runs Lean;
one project build at a time. Proof workers announce exact owned files, freeze
inputs before gates and wait for diagnostics before edits. No additional agents,
model processes or builds are authorized by this handover. Current native proof
worker configuration is one Sol Medium; independent review is one Claude
Sonnet High worker. The coordinator's live identity/effort cannot be inspected
or changed through these tools. Reviews are read-only under the existing
project AGENTS.md authorization; that authorization does not cover publication.

Latest supplied quota observations: Codex 28% weekly remaining at 22:08 CET;
Claude 100% session and 97% weekly at 22:03 CET, weekly reset displayed as 10 November
at 7am. The current session reset was not displayed; use the configured maximum
10% session reserve. These are observations, not hard automatic enforcement or
projected reset credit. Coordinator live identity/effort remains uninspectable.

Source SHA-256 remains
`9ffa32693d3336a8b99ec290e7b607ac61529eaa69e1814d05b5cdf944f2eebc`.
Lean/Mathlib remain 4.35.0; Mathlib commit
`56a005855ea17e0b0958f73ec801ae140b0a1679`. Preserve manuscript, toolchain,
lockfile and dependency artifacts. Markdown math uses `$...$` inline and
separate-line `$$` display delimiters for MacDown/QLMarkdown.

No full-paper completion, publication, clean public checkout, Comparator,
Palomar preflight or registry action is claimed. Historical checkpoints remain
in FORMALIZATION_REPORT and ROADMAP with their historical status marked; this
handover and their current summaries supersede earlier local "next" tasks.
