# Cauchy probabilistic route: research blueprint (6 November 2026)

Produced by a GPT 6 Astra research worker (effort high, read-only) from the coordinator brief `.orchestration/research-cauchy/brief.md`. Research evidence, not Lean verification. An independent audit is recorded separately.

**Yes: the height and width limits can be proved without a functional Cauchy limit, without Skorokhod theory, and without the exponential hub-depth law.** The essential new probabilistic work is a local one-big-jump estimate, an elementary maximal weak law, and a first-moment bound for ladder counts.

There is also a particularly useful simplification for width: **DFS and BFS exploration paths have exactly the same marginal law under the conditioned Bienaymé measure.** Consequently, the BFS version of `prop:W` is true, and width can be proved directly from the BFS queue maximum. No separate analysis of generation sizes is necessary.

Below is a mathematical blueprint, with proofs of the principal new estimates. It is research-level proof evidence, not a claim of Lean verification. No files were changed.

**A. Minimal route and exact intermediate statements**

Write

$$
p(k)=\mathbb P(X=k),\qquad
D(x)=\mathbb E[X\mathbf 1_{\{X>x\}}],
\qquad
v(x)=\mathbb E[X^2\mathbf 1_{\{X\le x\}}].
$$

For all sufficiently large $n$, the manuscript’s definition gives $b_n=nD(a_n)$. Throughout, heights count edges, the artificial bridge has endpoint $-1$, and the appended increment is $-1-S_{n-1}$.

The following package suffices.

1. **Drift-scale maximal law:**

   $$
   \frac1{b_n}\max_{0\le j\le n}
   \left|S_j+\frac jn b_n\right|
   \xrightarrow{\mathbb P}0.
   $$

2. **Local bridge probability:**

   $$
   \mathbb P(S_n=-1)\sim n\,p(\lceil b_n\rceil).
   $$

3. **TV approximation:** the cyclically ordered increments remaining after the unique maximum of a bridge are TV-close to $n-1$ iid increments. This implies `thm:dTVLoc`.

4. **A deterministic Vervaat/forest lemma:** identify the artificial-jump vertex, its child forest, its right forest, and its depth through reversed weak records.

5. **A ladder-count expectation bound:**

   $$
   \sum_{j=0}^{n-1}\mathbb P(\zeta>j)
   \le C\frac n{b_n}
   \le \frac{C'}{\ell_\star(b_n)}
   $$

   eventually.

6. The already-proved survival estimates, together with iid excursion decomposition and mirror invariance of the genuine conditioned tree law.

Items 1–3 give width. Items 1, 3–6 give height. The scalar Cauchy limit is unnecessary even for the TV proof: concentration around $-b_n$ on an $o(b_n)$ scale is enough.

The local estimate is the specialized input supplied by Berger’s local large-deviation theorem in the published route. The proof below establishes precisely the needed specialization rather than the full theorem. [Berger, Theorem 2.4](https://arxiv.org/pdf/1706.07924)

**Lemma 1 — Analytic estimates needed by the probabilistic layer.**

There are $x_0$ and finite constants such that, for $x\ge x_0$,

$$
\mathbb P(X>x)\le \frac{2L(x)}x,
\qquad
v(x)\le 4xL(x).
$$

Also,

$$
p(\lceil x\rceil)\sim \frac{L(x)}{x^2}.
$$

Put

$$
R_n=\frac{b_n}{a_n},
\qquad
r_n=\frac{nL(b_n)}{b_n}.
$$

Then

$$
R_n\longrightarrow\infty,\qquad
r_n\longrightarrow0,
\qquad
r_n\le 4R_n^{-1/2}
$$

eventually, and, for every fixed $c>0$,

$$
\frac{nD(cb_n)}{b_n}\longrightarrow1.
\tag{1}
$$

In particular,

$$
b_n\sim n\ell_\star(b_n).
\tag{2}
$$

**Proof.** The tail and truncated-second-moment estimates follow from regular variation. For the second moment, $k^2p(k)\sim L(k)$, so summation gives $v(x)\sim xL(x)$. This requires only UCT on $[\eta x,x]$ and Potter domination on $[x_0,\eta x]$; the bounded initial contribution is negligible.

Eventually $nL(a_n)/a_n\in[1/2,2]$. Potter with exponent $1/2$ gives

$$
r_n
=
\frac{nL(a_n)}{a_n}
\frac{L(b_n)}{L(a_n)}
\frac1{R_n}
\le4R_n^{-1/2}.
$$

For fixed $c>0$, eventually $cb_n>a_n$. Potter and summation of $k^{-1/2}$ give

$$
0\le D(a_n)-D(cb_n)
\le C_cL(a_n)\sqrt{R_n}.
$$

After division by $D(a_n)=b_n/n$, the right side is $O(R_n^{-1/2})$. This proves (1). Combining $D(b_n)\sim\ell_\star(b_n)$ with (1) gives (2). ∎

This argument is preferable to applying slow variation directly to $b_n/a_n\to\infty$: ordinary slow variation alone does **not** justify that substitution.

**Lemma 2 — Maximal weak law.**

Define

$$
E_n=\frac1{b_n}\max_{0\le j\le n}
\left|S_j+\frac jn b_n\right|.
$$

Then $E_n\to0$ in probability.

**Proof.** Set $Z_i=X_i\mathbf 1_{\{X_i\le b_n\}}$. Then

$$
\mathbb E Z_i=-D(b_n),
\qquad
\operatorname{Var}(Z_i)\le v(b_n)\le4b_nL(b_n).
$$

The probability that any truncation changes the sample is at most $2r_n$. Kolmogorov’s maximal inequality gives

$$
\mathbb P\left(
\max_{j\le n}
\left|\sum_{i=1}^j(Z_i-\mathbb EZ_i)\right|
>\varepsilon b_n
\right)
\le \frac{4r_n}{\varepsilon^2}.
$$

The deterministic centering error is bounded by

$$
\max_{j\le n}
\frac{|jD(b_n)-jb_n/n|}{b_n}
\le\left|\frac{nD(b_n)}{b_n}-1\right|,
$$

which tends to zero by Lemma 1.

If needed, Kolmogorov’s inequality itself has a short finite proof: partition according to the first crossing time, expand the square of the final sum, and use independence to eliminate the cross term with the future increments. No optional-stopping theorem is required. ∎

Consequences needed later are

$$
\frac{S_{n-1}}{b_n}\xrightarrow{\mathbb P}-1,
\qquad
\frac{-\min_{j\le n-1}S_j}{b_n}\xrightarrow{\mathbb P}1,
\tag{3}
$$

and

$$
\frac{\max_{i\le n-1}X_i}{b_n}\xrightarrow{\mathbb P}0.
\tag{4}
$$

The last statement also follows directly from a union bound and Potter.

Thus, with probability tending to one, the appended increment is the unique largest increment. Its associated vertex has **degree**

$$
(-1-S_{n-1})+1=-S_{n-1}.
\tag{5}
$$

Keep the artificial-jump vertex and the maximum-degree selector separate until this event has been established.

**B. A complete local estimate without Gnedenko’s theorem**

The proof has three components: lattice concentration, a bound for bridges with no large increment, and an exact count of large increments.

All eventual thresholds below may depend on the fixed distribution, its regular-variation witnesses, and the chosen scale sequence. No uniformity over all slowly varying functions is asserted.

**Lemma 3 — Lattice concentration.**

There exists $C_Q<\infty$ such that, eventually,

$$
\sup_{k\in\mathbb Z}\mathbb P(S_m=k)\le \frac{C_Q}{a_m}.
\tag{6}
$$

**Proof.** Let $\phi(t)=\mathbb E[e^{itX}]$ and let $p_-=p(-1)>0$. The latter follows from criticality and nondegeneracy.

For an independent copy $X'$,

$$
1-|\phi(t)|^2
=\mathbb E[1-\cos(t(X-X'))].
$$

Let $c_0=1-\cos1>0$. For sufficiently small $t>0$, restrict to pairs where one increment is $-1$ and the other satisfies $1\le t(X+1)\le2$. Regular variation gives

$$
\mathbb P(1/t\le X+1\le2/t)
\ge \frac14tL(1/t).
$$

Therefore

$$
1-|\phi(t)|^2
\ge \frac{p_-c_0}{2}\,tL(1/t),
$$

and hence, with $c=p_-c_0/4$,

$$
|\phi(t)|\le \exp[-c|t|L(1/|t|)]
\qquad(0<|t|\le t_0).
\tag{7}
$$

There are two adjacent positive atoms, say $p(q)p(q+1)>0$, because the local hypothesis gives eventual positivity. Restricting the same symmetrization identity to those two atoms yields

$$
|\phi(t)|
\le \exp[-p(q)p(q+1)(1-\cos t)].
$$

Thus, on $t_0\le |t|\le\pi$, $|\phi(t)|\le\rho<1$, where one may take

$$
\rho=\exp[-p(q)p(q+1)(1-\cos t_0)].
$$

Fourier inversion gives, uniformly in $k$,

$$
\mathbb P(S_m=k)
\le\frac1{2\pi}\int_{-\pi}^{\pi}|\phi(t)|^m\,dt.
$$

This inversion formula follows directly by integrating $e^{it(S_m-k)}$: its integral is $2\pi$ when $S_m=k$ and zero otherwise. Fubini is justified by boundedness.

The interval $|t|\le1/a_m$ contributes at most $1/(\pi a_m)$. For $1/a_m\le|t|\le t_0$, Potter gives

$$
m|t|L(1/|t|)
\ge\frac14\sqrt{a_m|t|}
$$

eventually. Consequently, that contribution is at most

$$
\frac1{\pi a_m}
\int_1^\infty e^{-(c/4)\sqrt u}\,du
\le \frac{32}{\pi c^2a_m}.
$$

The remaining contribution is at most $\rho^m$. Since $a_m$ is regularly varying, eventually $\rho^m\le1/a_m$. Thus, for example,

$$
C_Q=1+\frac{1+32/c^2}{\pi}
$$

works for all sufficiently large $m$. ∎

This is a direct Fourier concentration proof. It avoids both Kolmogorov–Rogozin theory and any limit distribution.

**Lemma 4 — A bridge without a large increment is negligible.**

Fix

$$
\delta=\frac1{64},\qquad y_n=\delta b_n,\qquad K=e^{512}.
$$

Then, eventually,

$$
\mathbb P(S_n=-1,\ \max_{i\le n}X_i\le y_n)
\le \frac{8C_QK}{a_n}\,r_n^8.
\tag{8}
$$

In particular, this probability is $o(n p(\lceil b_n\rceil))$.

**Proof.** First consider a block of length $m\in[n/3,2n/3]$. Put $y=y_n$ and $Z=X\mathbf1_{\{X\le y\}}$.

For $z\le y$ and $t>0$,

$$
e^{tz}\le
1+tz+\frac{z^2}{y^2}(e^{ty}-1-ty).
\tag{9}
$$

One proof uses

$$
e^{tz}-1-tz
=t^2z^2\int_0^1(1-u)e^{tzu}\,du
$$

and $z\le y$.

Since $\mathbb EZ=-D(y)$,

$$
\mathbb E e^{tZ}
\le
\exp\left[-tD(y)+\frac{v(y)}{y^2}e^{ty}\right].
$$

On the event that all original increments are at most $y$, their sum equals the truncated sum. Therefore

$$
\mathbb P(S_m\ge-1,\ \max_{i\le m}X_i\le y)
\le
\exp\left[t-mtD(y)+\frac{mv(y)}{y^2}e^{ty}\right].
\tag{10}
$$

Eventually, Lemma 1 and UCT give

$$
nD(y)\ge\frac34b_n,\qquad
v(y)\le4yL(y),\qquad
L(y)\le2L(b_n).
$$

Hence $mD(y)\ge b_n/4$ and

$$
\frac{mv(y)}{y^2}\le\frac{8r_n}{\delta}.
$$

Choose

$$
t=\frac{\log(1/r_n)}{y}.
$$

For $b_n\ge8$, the exponent in (10) is at most

$$
-\frac1{8\delta}\log(1/r_n)+\frac8\delta.
$$

Thus every such block satisfies

$$
\mathbb P(S_m\ge-1,\ \max X_i\le y_n)
\le Kr_n^8.
\tag{11}
$$

Split the $n$ increments into blocks of lengths $\lfloor n/2\rfloor$ and $\lceil n/2\rceil$. If their sums add to $-1$, at least one block sum is at least $-1$.

For each choice of that block, sum over its possible values, use (11) for its total probability, and use the concentration bound for the other block. Regular variation ensures $a_{\lfloor n/2\rfloor},a_{\lceil n/2\rceil}\ge a_n/4$ eventually. This proves (8).

Finally,

$$
np(\lceil b_n\rceil)\ge\frac{r_n}{2b_n}
$$

eventually. The ratio of (8) to this quantity is at most

$$
16C_QK\,R_nr_n^7
\le16C_QK\,4^7R_n^{-5/2}\longrightarrow0.
$$

All constants are fixed before $n$ tends to infinity. ∎

**Lemma 5 — Exact local one-big-jump asymptotic.**

Under the stated local Cauchy hypothesis,

$$
\boxed{\mathbb P(S_n=-1)\sim np(\lceil b_n\rceil).}
\tag{12}
$$

**Proof.** Write $p_n=p(\lceil b_n\rceil)$, $y=\delta b_n$, and

$$
N=\#\{i\le n:X_i>y\}.
$$

Independence gives the exact identity

$$
\mathbb E[N\mathbf1_{\{S_n=-1\}}]
=
n\,\mathbb E\left[
p(-1-S_{n-1})
\mathbf1_{\{-1-S_{n-1}>y\}}
\right].
\tag{13}
$$

Let $K_n=-1-S_{n-1}$. Lemma 2 gives $K_n/b_n\to1$ in probability.

UCT implies $p(K_n)/p_n\to1$ in probability on $K_n>y$. Potter supplies a deterministic bound over the entire permitted range:

$$
\sup_{\substack{k\in\mathbb Z\\k>\delta b_n}}
\frac{p(k)}{p_n}\le C_\delta
$$

eventually; for example, after increasing the threshold, $C_\delta=64\delta^{-5/2}$ suffices.

Therefore the expectation in (13), divided by $p_n$, tends to one.

For a formulation avoiding random-variable dominated convergence, fix $\eta\in(0,1/2)$ and define

$$
\omega_n(\eta)
=
\sup_{|k/b_n-1|\le\eta}
\left|\frac{p(k)}{p_n}-1\right|.
$$

Then

$$
\left|
\mathbb E\left[
\frac{p(K_n)}{p_n}\mathbf1_{\{K_n>y\}}
\right]-1
\right|
\le
\omega_n(\eta)
+(C_\delta+1)\mathbb P(|K_n/b_n-1|>\eta).
$$

UCT bounds the limiting first term by

$$
\max\{(1-\eta)^{-2}-1,\ 1-(1+\eta)^{-2}\},
$$

which tends to zero as $\eta\downarrow0$.

It remains to remove multiple counting. Independence and the same supremum bound give

$$
\begin{aligned}
\mathbb E[N(N-1)\mathbf1_{\{S_n=-1\}}]
&=n(n-1)\mathbb P(S_n=-1,X_1>y,X_2>y)\\
&\le n(n-1)\mathbb P(X>y)\sup_{k>y}p(k).
\end{aligned}
$$

After division by $np_n$, this is at most

$$
C_\delta n\mathbb P(X>y)\longrightarrow0.
$$

Since

$$
0\le
\mathbb E[N\mathbf1_{\{S_n=-1\}}]
-\mathbb P(S_n=-1,N\ge1)
\le
\mathbb E[N(N-1)\mathbf1_{\{S_n=-1\}}],
$$

we obtain

$$
\mathbb P(S_n=-1,N\ge1)\sim np_n.
$$

Lemma 4 treats $N=0$, proving (12). ∎

Thus the answer to B is affirmative. A full Gnedenko theorem is unnecessary.

**Two-sided bounds alone are not an adequate replacement for (12) in the TV argument.** They give useful conditional bounds, but the TV density must approach one. The asymptotic normalization, or an equivalent statement forcing that density to one, is essential.

For Lean, the most economical implementation is:

- use the project’s existing lattice Fourier inversion;
- prove the new small-frequency estimate (7);
- prove the elementary exponential inequality (9);
- work with countable sums and finite product laws.

The existing [`WalkCF.lean`](/Users/igor/LeanFormalization/arXiv-2311.06163v2/CriticalTrees/StableTrees/Scalar/WalkCF.lean:119) has Fourier inversion without an $\alpha>1$ hypothesis. The lattice and off-zero characteristic-function arguments can also be reused. The stable-domain-dependent small-frequency estimates should not be reused by pretending that their hypotheses include $\alpha=1$.

**C. TV approximation through an explicit subprobability density**

The following proof handles both ordinary deletion and cyclic deletion. It makes ties explicit and avoids constructing a coupling.

**Lemma 6 — Deleting the maximum.**

Let $P_n=\mathbb P(S_n=-1)$. Under the iid product law on

$$
y=(y_1,\ldots,y_{n-1}),
$$

define

$$
k(y)=-1-\sum_{i=1}^{n-1}y_i
$$

and

$$
g_n(y)=
\frac{n\,p(k(y))}{P_n}
\mathbf1_{\{k(y)>\max_i y_i,\ k(y)\ge-1\}}.
\tag{14}
$$

The law obtained by deleting the unique maximum of the conditioned bridge, restricted to the event of uniqueness, has density $g_n$ relative to the iid product law.

The same statement holds when the surviving increments are read cyclically starting immediately after the maximum.

**Proof.** For ordinary deletion, each $y$ has exactly $n$ preimages obtained by inserting $k(y)$ in the $n$ possible positions. On the indicated event, it is the unique maximum. Each preimage has conditional probability

$$
\frac{p(k(y))\prod_i p(y_i)}{P_n}.
$$

For cyclic deletion, the preimages are the $n$ cyclic rotations of $(y_1,\ldots,y_{n-1},k(y))$. They are distinct because the maximum is unique, and they have the same product weight. ∎

**Lemma 7 — TV convergence.**

Both deletion laws converge in total variation to the iid product law.

**Proof.** Lemmas 1, 2 and 5 imply

$$
g_n\longrightarrow1
\quad\text{in probability under the iid product law}.
$$

Indeed, $k(y)/b_n\to1$, the maximum of $y$ is $o_{\mathbb P}(b_n)$, local mass ratios converge to one, and $P_n/(np_n)\to1$.

Let $\nu_n$ be the full deletion law, with any specified tie convention. It dominates the subprobability measure with density $g_n$. Consequently, the measure with density $\min(g_n,1)$ is a common submeasure of $\nu_n$ and the iid law. Hence

$$
d_{\rm TV}(\nu_n,\mathrm{iid})
\le1-\mathbb E[\min(g_n,1)]
=\mathbb E[(1-g_n)_+]\longrightarrow0.
\tag{15}
$$

This also proves that the conditioned bridge has a unique maximum with probability tending to one. ∎

Formula (15) is a useful finite-sample Lean interface: it replaces a general Scheffé theorem by a bounded deficit estimate.

**Lemma 8 — Transfer through Vervaat.**

For a cyclically deleted vector $y$, append $k(y)$ and take the Vervaat transform. This produces exactly the Vervaat transform of the original bridge.

Applying this measurable map to Lemma 7 proves the lexicographic version of `thm:dTVLoc`, using the already-proved bridge/excursion identity. On iid inputs with $S_{n-1}>0$, use the manuscript’s fallback path; that exceptional event has probability tending to zero by Lemma 2.

The BFS statement follows immediately from equality of the two conditioned exploration laws.

This implements the bridge-deletion/Vervaat strategy behind KR19, but replaces its stable-scale typical set by the weaker drift-scale typical set and gives an explicit treatment of uniqueness. [KR19, Proposition 20 and Theorem 21](https://arxiv.org/pdf/1804.10183)

**D. BFS, width, and later large generations**

**Lemma 9 — Exact equality of exploration laws.**

For every admissible $n$,

$$
\mathcal L(\mathsf W^{\rm bfs}(T_n))
=
\mathcal L(\mathsf W^{\rm lex}(T_n)).
\tag{16}
$$

**Proof.** Both equal the iid walk conditioned to be an excursion of length $n$, or equivalently the Vervaat transform of the bridge. Alternatively, each exploration bijects trees with excursions and assigns the same weight $\prod_i\mu_{x_i+1}$ to an excursion. ∎

This is equality of **marginal path distributions**, not a pathwise equality for the same tree.

Therefore the BFS version of `prop:W` is true. KR19’s lexicographic proposition transfers through (16); no new branching-process theorem is needed.

However, the manuscript’s displayed `eq:width` is false as written. The correct inequality is

$$
\Delta(t)\le\mathsf{Width}(t)
\le1+\max_{0\le j<|t|}\mathsf W_j^{\rm bfs}(t).
\tag{17}
$$

The queue size is $1+\mathsf W_j^{\rm bfs}$. A root with $d$ leaf children has width $d$ and maximum walk value $d-1$, providing a counterexample to the printed upper bound.

**Lemma 10 — Maximum of the artificial excursion.**

For $Z^{(n)}$,

$$
\frac{\max_j Z_j^{(n)}}{b_n}\xrightarrow{\mathbb P}1,
\qquad
\frac{\max_j\Delta Z_j^{(n)}}{b_n}\xrightarrow{\mathbb P}1.
\tag{18}
$$

**Proof.** Let $s=(S_0,\ldots,S_{n-1},-1)$. For an integer bridge with increments at least $-1$, the Vervaat formulas give

$$
\max\mathcal V(s)\le\max s-\min s.
$$

Lemma 2 implies

$$
\frac{\max s}{b_n}\to0,
\qquad
\frac{\min s}{b_n}\to-1
$$

in probability. Thus the right side is asymptotic to $b_n$.

Conversely, the appended increment is $J_n=-1-S_{n-1}\sim b_n$. Immediately before it, the excursion is nonnegative, so its value immediately after it is at least $J_n$. This proves the first limit.

The appended increment is asymptotic to $b_n$, while every other increment is $o_{\mathbb P}(b_n)$, proving the second. ∎

Apply TV approximation to BFS and combine (17)–(18), noting that maximum degree is one plus maximum increment. This proves

$$
\frac{\mathsf{Width}(T_n)}{b_n}\xrightarrow{\mathbb P}1.
$$

There is no need to show separately that the hub’s descendants and the spine forests have controlled generation sizes.

In particular, rare large degrees in later generations cannot invalidate the conclusion: a generation of size exceeding $(1+\varepsilon)b_n$ forces the BFS queue maximum, including its $+1$ offset, to exceed that level. The probability of this event tends to zero by (18) and TV transfer. This controls the aggregate effect of all degrees, rather than trying to infer width solely from maximum degree.

A martingale proof using generation sizes would need additional work. Doob’s elementary nonnegative-martingale bound alone gives only a constant bound such as $1/(1+\varepsilon)$ for overshoot from $b_n$ initial individuals; it does not give a vanishing probability.

**Optional recovery of `prop:W`.** Lemma 2 also supplies an elementary proof of the functional statement, if eventually required. Let $r$ be the first minimum time of the artificial bridge. On $E_n\le\eta$ and $S_{n-1}<-1$,

$$
\frac rn\ge1-2\eta-\frac1n.
$$

The appended jump therefore occurs in the Vervaat path at time

$$
q_n=\frac{n-r}{n}\le2\eta+\frac1n.
$$

Before that jump the rescaled path is uniformly small; afterward it is uniformly close to a line of slope $-1$. A piecewise-linear time change fixing $-1,1$ and sending $0$ to $q_n$ proves $J_1$ convergence to $(1-t)\mathbf1_{\{t\ge0\}}$. This needs Skorokhod infrastructure, but no functional stable limit or ladder-time limit.

**E. Hub depth and a correct forest argument**

The shortest hub-depth route I found uses the generating function of total progeny. It avoids the local estimate entirely at this stage.

**Lemma 11 — Hub depth is a reversed weak-record count.**

Put $m=n-1$. On $S_m<-1$, let $r$ be the first minimum time of $(S_0,\ldots,S_m)$ and let $u_n$ be the artificial-jump vertex.

Define the reversed walk

$$
R_j=S_m-S_{m-j},\qquad0\le j\le m.
$$

Then

$$
\operatorname{depth}(u_n)
=
\#\{1\le j\le m:
R_j=\max_{0\le i\le j}R_i\}.
\tag{19}
$$

**Proof.** Before the appended jump, the Vervaat path reads the segment $S_r,\ldots,S_m$, shifted by $-S_r$. The standard lexicographic height formula says that the depth at its endpoint counts indices $i\in[r,m)$ satisfying

$$
S_i=\min_{i\le k\le m}S_k.
$$

Under $j=m-i$, these are precisely the weak records in (19) with $j\le m-r$.

There are no additional records with $j>m-r$: because $r$ is the **first** minimum, $S_{m-j}>S_r$ for those indices, whereas the reversed walk has already attained $S_m-S_r$. ∎

This gives a focused deterministic task: prove the ancestor/minimum formula from the existing DFS encoding, then apply the explicit rotation.

**Lemma 12 — Expected record count.**

For iid increments,

$$
\mathbb E\#\{1\le j\le m:
S_j=\max_{0\le i\le j}S_i\}
=
\sum_{j=1}^m\mathbb P(\zeta>j).
\tag{20}
$$

**Proof.** Time $j$ is a weak record exactly when

$$
S_j-S_{j-i}\ge0\qquad(0\le i\le j).
$$

The reversed increment vector has the same law as the original vector. Thus this event has probability $\mathbb P(\zeta>j)$. Sum its indicators. ∎

**Lemma 13 — An elementary truncated-progeny bound.**

Eventually,

$$
\sum_{j=0}^{n-1}\mathbb P(\zeta>j)
\le8e\,\frac n{b_n}.
\tag{21}
$$

**Proof.** Let

$$
F(s)=\mathbb E[s^\zeta],\qquad0<s<1.
$$

The branching decomposition of total progeny gives

$$
F(s)=sG_\mu(F(s)).
$$

Put $q=1-F(s)$. Using the already-established generating-function identity,

$$
G_\mu(1-q)=1-q+q\ell_\star(1/q),
$$

we obtain

$$
q\ell_\star(1/q)=\frac{1-s}{s}(1-q).
\tag{22}
$$

Take $s=e^{-1/n}$. The right side is at most $e^{1/n}-1\le2/n$.

The function $q\mapsto q\ell_\star(1/q)$ is nondecreasing: it equals $G_\mu(1-q)-(1-q)$, whose derivative is $1-G_\mu'(1-q)\ge0$ by criticality. Equivalently, use the already-proved monotonicity of the generating-function residual.

By (2) and slow variation,

$$
n\frac4{b_n}\ell_\star(b_n/4)\longrightarrow4.
$$

Consequently, for large $n$, substituting $q_0=4/b_n$ into the left side of (22) gives at least $3/n$. Monotonicity forces $q<4/b_n$.

Finally, the elementary tail generating-function identity is

$$
\sum_{j\ge0}s^j\mathbb P(\zeta>j)=\frac{1-F(s)}{1-s}.
$$

Since $s^j\ge e^{-1}$ for $j<n$ and $1-e^{-1/n}\ge1/(2n)$,

$$
\sum_{j=0}^{n-1}\mathbb P(\zeta>j)
\le e\,\frac q{1-s}
\le8e\,\frac n{b_n}.
$$

No Tauberian theorem is used. ∎

Combining Lemmas 11–13 and Markov’s inequality gives

$$
\mathbb P\bigl(
\operatorname{depth}(u_n)>\varepsilon h_n,\ S_{n-1}<-1
\bigr)
\le
\frac{8e\,n}{\varepsilon b_nh_n}\longrightarrow0,
$$

because $b_n\sim n\ell_\star(b_n)$ and $h_n\ell_\star(b_n)\to\infty$.

On the event of a unique dominant artificial jump, $u_n=v'_n$. Therefore

$$
\boxed{\|v'_n\|/h_n\xrightarrow{\mathbb P}0.}
\tag{23}
$$

This replaces Darling, Rogozin, Wiener–Hopf factorization and the exponential limit for the downstream purpose.

The proposed alternative using

$$
\mathbb P(\zeta=k)=\frac{\mathbb P(S_k=-1)}k
$$

is valid, but less economical. Lemma 5 gives a regularly varying mass of index $-2$, hence a tail bound by summation. One must then bound the **whole integrated tail**, not merely $n\mathbb P(\zeta>n)$:

$$
\mathbb E[\zeta\wedge n]
=
\sum_{k\le n}k\mathbb P(\zeta=k)
+n\mathbb P(\zeta>n).
$$

The first term requires a further regular-variation integration argument. Lemma 13 proves exactly the required bound more directly.

**Lemma 14 — Forest maxima at deterministic and random indices.**

For iid unconditioned trees $(\tau_i)$ and every fixed $c>0$,

$$
\frac{\max_{i\le\lfloor cb_n\rfloor}H(\tau_i)}{h_n}
\xrightarrow{\mathbb P}1.
\tag{24}
$$

**Proof.** The upper tail is bounded by $\lfloor cb_n\rfloor Q_r$. The lower tail is bounded by

$$
(1-Q_r)^{\lfloor cb_n\rfloor}
\le e^{-\lfloor cb_n\rfloor Q_r}.
$$

Apply the proved survival estimates. Use ceilings/floors and an $\varepsilon/2$ margin to avoid integer-threshold equalities.

If a possibly dependent integer $D_n$ satisfies $D_n/b_n\to1$, the same conclusion holds with $D_n$ in place of $\lfloor cb_n\rfloor$, by deterministic containment between the first $\lfloor b_n/2\rfloor$ and first $\lceil2b_n\rceil$ trees. Independence between $D_n$ and the trees is unnecessary. ∎

**Lemma 15 — Correct deterministic forest decomposition.**

On the good event identifying the hub, put

$$
D_n=-S_{n-1},
\qquad
M_n=-\min_{j\le n-1}S_j.
$$

Then:

- the hub’s child subtrees are $\tau_1,\ldots,\tau_{D_n}$;
- the right forest is $\tau_{D_n+1},\ldots,\tau_{M_n}$;
- writing $d_n=\operatorname{depth}(u_n)$,

  $$
  H(T'_n)
  \le
  d_n+1+
  \max\left\{
  \max_{i\le D_n}H(\tau_i),\
  H(\mathcal F_L^n),\
  H(\mathcal F_R^n)
  \right\}.
  \tag{25}
  $$

Also $H(T'_n)\ge\max_{i\le D_n}H(\tau_i)$.

The $+1$ in (25) is necessary. A root-star has depth-zero hub and height-zero child trees but total height one.

For the right forest, use the pathwise inequality

$$
\begin{aligned}
\mathbb P(H(\mathcal F_R^n)>r)
\le{}&
\mathbb P\left(\max_{i\le\lceil2b_n\rceil}H(\tau_i)>r\right)\\
&+\mathbb P(M_n>\lceil2b_n\rceil)
+\mathbb P(\text{good event fails}).
\end{aligned}
\tag{26}
$$

The second term tends to zero by Lemma 2; the first tends to zero at $r=(1+\varepsilon)h_n$ by Lemma 14.

This repairs R3 without asserting anything about the law of a randomly selected block. Knowing a block’s length does not make it an iid initial block: for example, selecting the first member of an iid sequence whose height exceeds a threshold gives a one-element block that exceeds that threshold with probability one.

For the left forest, use genuine-tree symmetry:

1. Conditioned Bienaymé tree law is invariant under reversing every sibling order.
2. On unique-maximum trees, this swaps the left and right forests of the maximum-degree vertex.
3. Transfer between $T_n$ and $T'_n$ through TV.

More explicitly, define left and right forest heights to be zero on nonunique-maximum trees. If $\eta_n=d_{\rm TV}(T_n,T'_n)$, then

$$
\mathbb P(H_L(T'_n)>r)
\le
\mathbb P(H_R(T'_n)>r)+2\eta_n.
\tag{27}
$$

This avoids an unproved assertion of exact mirror symmetry for the artificial-tree law.

Equations (23)–(27), together with (25), prove $H(T'_n)/h_n\to1$. TV gives the same result for $T_n$.

Finally, $b_n\sim nT(a_n)$ converts the width normalization to that of `thm:heightCauchy0`. The already-reduced deterministic bound for $h_nb_n/(n\log n)$ and the two convergence-in-probability statements give `cor:hw`; independence of height and width is not required.

**Supporting scalar tightness and a normalization finding**

The weaker supporting statement

$$
(S_n+b_n)/a_n=O_{\mathbb P}(1)
$$

also has an elementary proof.

Truncate at $Ka_n$. Potter gives, uniformly for $K\ge1$ and sufficiently large $n$,

$$
n\mathbb P(X>Ka_n)\le CK^{-1/2},
$$

$$
n\,v(Ka_n)\le Ca_n^2K^{3/2},
$$

and

$$
n\bigl(D(a_n)-D(Ka_n)\bigr)\le Ca_n\sqrt K.
$$

For sufficiently large $K$, the last quantity is at most $Ka_n/2$. Chebyshev and the truncation union bound then give

$$
\mathbb P(|S_n+b_n|>Ka_n)\le C'K^{-1/2}.
$$

Thus even stable-scale tightness requires no stable-limit theorem.

There is, however, a separate issue with the exact distribution claimed in `eq:cvCauchy`. With the **exact truncated-mean centering printed in the manuscript**, the limiting log-Laplace exponent is

$$
\begin{aligned}
I(\lambda)
&=\int_0^\infty
\frac{e^{-\lambda x}-1+\lambda x\mathbf1_{\{x\le1\}}}{x^2}\,dx\\
&=\lambda\log\lambda+(\gamma-1)\lambda,
\end{aligned}
\tag{28}
$$

where $\gamma$ is Euler’s constant.

Here is the check. For $Z_n=(S_n+b_n)/a_n$,

$$
\log\mathbb E[e^{-\lambda Z_n}]
=
n\log\mathbb E[e^{-\lambda X/a_n}]
-\lambda b_n/a_n.
$$

The logarithm can be replaced by its linear term with error $o(1)$: finite $\mathbb E|X|$, the lower bound $X\ge-1$, and $n/a_n^2\to0$ suffice. The remaining expression is

$$
n\mathbb E\left[
e^{-\lambda X/a_n}-1+
\frac{\lambda X}{a_n}\mathbf1_{\{|X|\le a_n\}}
\right].
$$

The positive rescaled masses converge to $x^{-2}\,dx$. Potter dominates the integrand near zero and infinity; the negative atom contributes $O(n/a_n^2)$. This gives the integral in (28).

To evaluate it, differentiate:

$$
I'(\lambda)
=
\int_0^\infty
\frac{\mathbf1_{\{x\le1\}}-e^{-\lambda x}}x\,dx
=
\log\lambda+\gamma.
$$

Integration, with $I(0+)=0$, gives (28).

Consequently, if $\mathcal C_1$ is normalized by

$$
\mathbb E[e^{-\lambda\mathcal C_1}]
=e^{\lambda\log\lambda},
$$

the truncated-mean normalization corresponds to $\mathcal C_1+1-\gamma$. Equivalently, replace $b_n$ by

$$
\widetilde b_n=b_n+(\gamma-1)a_n
$$

to obtain that particular $\mathcal C_1$ normalization.

This discrepancy is immaterial for every drift-scale result above, since $a_n=o(b_n)$, but it should receive a separate statement audit before formalizing the exact scalar limit. The manuscript’s later claim that $(S_{n-1}+b_n)/a_n\to1$ in probability is also incorrect; tightness is the needed replacement.

**F. Dependency graph, difficulty, size, and order**

The main-result graph is:

```text
Existing tails, Potter, UCT, scales
    ├── Lemma 1: truncation and scale compatibility
    │      ├── Lemma 2: maximal weak law
    │      └── Lemma 3: Fourier concentration
    │               └── Lemma 4: no-large-jump local bound
    │
    ├── Lemmas 2 + 4 + local regular variation
    │      └── Lemma 5: local bridge asymptotic
    │               └── Lemmas 6–8: deletion TV and Vervaat TV
    │
    └── Existing generating-function residual
           └── Lemma 13: truncated total progeny

Existing DFS combinatorics
    └── Lemmas 11–12: hub depth / weak records
           + Lemma 13
           └── negligible hub depth

TV + maximal weak law + BFS law identity + corrected queue bound
    └── cor:width

TV + maximal weak law + negligible hub depth
    + iid forest decomposition + existing survival estimates
    + genuine-tree mirror symmetry
    └── height convergence

Height + width + existing scale comparisons
    ├── thm:heightCauchy0
    └── cor:hw
```

The following are rough estimates of **new Lean lines**, assuming reuse of the existing probability and tree APIs. They are planning ranges, not measured implementation costs.

| Node | Difficulty | Estimated size |
|---|---|---:|
| Truncated moments and scale compatibility | Routine | 200–500 |
| Finite maximal inequality and maximal weak law | Routine | 300–700 |
| Fourier concentration at index one | Hard | 500–1,100 |
| Truncated exponential and local no-large-jump bound | Hard | 350–800 |
| One-big-jump counting and local asymptotic | Hard | 350–750 |
| Deletion subprobability formula and TV convergence | Hard | 450–1,000 |
| Vervaat TV transport and BFS equality | Routine | 150–400 |
| Vervaat maximum and width conclusion | Routine | 150–350 |
| Ancestor/minimum formula and reversed records | Hard | 400–1,000 |
| Total-progeny PGF and truncated expectation | Routine, if branching API exists | 300–750 |
| Excursion forests and precise marked decomposition | Hard | 600–1,500 |
| Mirror symmetry, forest bounds, height assembly | Routine | 300–700 |
| Scale conversion and `cor:hw` | Routine | 100–250 |

A reasonable core estimate is **4,000–10,000 additional lines**, with forest combinatorics and probability-law transport the largest uncertainties.

Optional obligations should remain separate:

| Optional obligation | Difficulty | Comment |
|---|---|---|
| Stable-scale tightness | Routine | About 150–350 lines after truncation APIs |
| `prop:W` in $J_1$ | Hard infrastructure | Short mathematical proof; cost depends on available Skorokhod definitions |
| Exact scalar Cauchy convergence | Hard | Audit centering first; unnecessary for main results |
| Full exponential hub-depth law | Hard | Not supplied by this blueprint and unnecessary downstream |

I recommend this order:

1. **Prove scale compatibility and the maximal weak law.** These immediately settle all drift-scale claims and clarify the Vervaat interfaces.
2. **Prove the total-progeny bound and reversed-record depth lemma.** This removes the heaviest cited ladder-process machinery from the main route.
3. **Implement concentration, the truncated exponential bound, and the local asymptotic.** This is the principal probabilistic bottleneck.
4. **Implement the explicit deletion density and TV transport.**
5. **Finish width immediately through BFS.**
6. **Finish the marked forest decomposition and height**, retaining the attachment-edge correction and using TV-mediated mirror symmetry.
7. **Close scale conversions and `cor:hw`.**
8. Address functional limits and the precisely normalized scalar limit only as separate coverage obligations.

Before substantial implementation, the new source-facing interfaces should receive the project’s independent statement review, especially the artificial-jump marking, forest decomposition, and scalar centering. The main height and width statements themselves need no weakening.