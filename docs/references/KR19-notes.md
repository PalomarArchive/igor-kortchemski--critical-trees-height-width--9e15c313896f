# KR19 dependency notes (for `thm:dTVLoc`, `prop:W`, `eq:exp`)

Kortchemski–Richier, *Condensation in critical Cauchy Bienaymé–Galton–Watson
trees*, Ann. Appl. Probab. 2019, arXiv:1804.10183v3. Notes collected on
6 November 2026 from the arXiv HTML rendering by a web-reading subagent and
condensed by the coordinator. Paraphrase only; check formulas against the TeX
source before encoding any statement.

## Conventions

- Walk increments $X$ with $\mathbb P(X=i)=\mu(i+1)$, $i\ge-1$; $W_n=X_1+\dots+X_n$.
- $a_n>0$ with $n\mathbb P(X\ge a_n)\to1$; KR19's $b_n=n\mathbb E[X\mathbf 1_{|X|\le a_n}]$
  is **negative** (our source uses $-b_n$, as it says at line 631).
- $\ell^*(n)=\sum_{k\ge n}L(k)/k$; $b_n\sim-n\ell^*(a_n)\sim-n\ell^*(|b_n|)$
  (KR19 eq. (7), citing Berger 2017 Lemmas 7.3 and 4.3).
- Functional limit (8): $(W_{\lfloor nt\rfloor}-b_nt)/a_n\to\mathcal C_t$ in $D(\mathbb R_+)$,
  citing Kallenberg (2002) Thm 16.14.

## Theorem 21 (our `thm:dTVLoc`, lexicographic order only)

Under local Cauchy: $d_{TV}(W^{(n)},Z^{(n)})\to0$, with $Z^{(n)}$ the Vervaat
transform of $(W_0,\dots,W_{n-1},-1)$.

1. Prop. 20 (≈2 pages): bridge $W$ given $W_n=-1$; removing the first maximal
   increment leaves increments TV-close to iid. Inputs:
   - **(14) $\mathbb P(W_n=-1)\sim n\,\mathbb P(X=|b_n|)$**: Berger 2017,
     Thm 2.4(i) (arXiv:1706.07924). This is the only local-limit input.
   - Regular variation of $\mathbb P(X=\cdot)$ uniformly on $|k-|b_n||\le Ka_n$.
   - Tightness of $(W_{n-1}+|b_n|)/a_n$ (from the scalar Cauchy limit).
   - $(n-1)\mathbb P(X\ge|b_n|-1-Ka_n)\sim L(|b_n|)/\ell^*(|b_n|)\to0$.
   Inspired by Armendáriz–Loulakis 2011, Thm 1.
2. Cyclic shift at the maximal increment; the Vervaat transform is invariant
   under cyclic shifts; Vervaat of the bridge has the law of the conditioned
   excursion (Pitman 2006, Sec. 5; our `prop:GWRW` already proves the needed
   Vervaat facts). TV contracts under measurable maps.

## Proposition 24 / Theorem 23 (our `prop:W`)

Proved only for the Łukasiewicz (lexicographic) path, via Thm 21, Cor. 22
(structure on the event that the maximal jump comes first), Prop. 15(ii)
($I_n/n\to0$ for the last weak ladder time) and the functional limit (8).
**KR19 does not treat the breadth-first exploration.** Our source cites
Prop. 24 for both $\ast\in\{\mathsf{lex},\mathsf{bfs}\}$, and `cor:width`
uses the breadth-first case (finding R11 in FORMALIZATION_REPORT).

## Theorem 2 and Remark 18 (our `eq:exp`)

$H^*_n/\Lambda(n)\to\mathrm{Exp}(1)$ for the height of the first maximal-degree
vertex, with $\Lambda(n)=1/\ell^*(|b_n|)$ under the local hypothesis. Proof uses
Le Gall's height formula, Thm 21, Cor. 22, ladder-time counts with Darling
(1952) Thm 4.1, Prop. 12 (Wiener–Hopf, Rogozin 1971, Berger 2017 Lemma 7.3,
several BGT theorems) and Lemma 17 (Kemperman's formula). This is the heaviest
external chain.

## Downstream use in our source

- `thm:heightCauchy0` height part: Thm 21, Prop. 24 (lex) for
  $(S_{n-1}-\underline S_{n-1})/b_n\to0$, `eq:exp` for $\|v'_n\|/h_n\to0$, and
  `lem:cvproba`.
- Width part / `cor:width`: Prop. 24 for the **bfs** exploration (gap R11).

## Flags raised by the reader (unverified)

- Possible sign slip in KR19 Thm 1 ($(\Delta-|b_n|)/a_n\to-C_1$ expected).
- Possible constant slip in KR19 Example 19 ($\Lambda(n)\sim\ln n/c$ expected).
These do not affect our source's statements, which avoid explicit constants.
