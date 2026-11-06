# Audit of the Cauchy probabilistic blueprint — 6 November 2026

Auditor: Claude Opus subagent (native), independent of the blueprint's author
(GPT 6 Astra) and of the coordinator. Read-only, no Lean.

**Verdict: safe to implement; no mathematical error found.** Per item:
Lemma 1, 2, 4, 5, 9–15 correct; Lemma 3 correct with constants to state
(count both orderings of the symmetrization pair, or use $c=p_-c_0/8$; Potter
threshold $t_0\le1/x_0$, $mL(a_m)/a_m\ge1/2$, $1/a_m\le t_0$); Lemmas 6–8 correct
with the cycle lemma made explicit (Vervaat invariance under rotation) — with
the source's fallback, $Z^{(n)}=\Phi(\text{iid})$ exactly; Lemma 10 needs the
event $S_{n-1}<-1$ stated; normalization finding confirmed
($I(\lambda)=\lambda\log\lambda+(\gamma-1)\lambda$).

Infrastructure to provide: Le Gall's lexicographic height formula, cycle lemma
(exists: Tree/CycleLemma.lean), BFS excursion bijection (exists: `source_GWRW`),
total-progeny identity $F=sG(F)$, finite Kolmogorov inequality, Fourier
inversion (exists: StableTrees/Scalar/WalkCF.lean).

Paper-side findings confirmed: `eq:width` misses $+1$ (≈401, ≈1147; finding R1);
`eq:boundH` misses $+1$ (R3); random-block forest argument invalid (R3); mirror
symmetry of $T'_n$ unproved (R3); "$(S_{n-1}+b_n)/a_n\to1$ in probability" false
(≈778); `eq:cvCauchy` centering shifted by $1-\gamma$; KR19 Prop. 24 for BFS
follows from equality of exploration laws.
