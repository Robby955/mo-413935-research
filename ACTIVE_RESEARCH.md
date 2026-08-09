# Active research program

This file states the deliberately narrowed program. The complete proof-search
history remains in `RESEARCH_LEDGER.md`, `RESEARCH_CONTINUATION.md`, and
`paper/second_attempt.tex`. The tag `research-frontier-2026-08-05` freezes the
broad exploration frontier.

## Objective

The original question remains the primary objective:

```math
\text{Does }\lim_{n\to\infty}\frac{F(n)}{n^{3/2}}\text{ exist?}
```

No result in this repository proves existence or nonexistence. New work should
be judged by whether it supplies a cross-order inequality at the
$n^{3/2}$ scale. Additional scalar relaxations, isolated finite constructions,
or exact values without a structural consequence are not separate programs.

## Primary route: optimizer-sensitive composition

Set

```math
H(n)=F(n)^{2/3}.
```

A uniform power-saving estimate

```math
H(n+k)\le H(n)+H(k)+O\!\left((n+k)^{1-\delta}\right)
\qquad(\delta>0)
```

would force convergence. Separate bounds on the two internal blocks and the
rectangular cross block cannot prove this: the two contributions can cancel on
the same spin assignment, and separating them loses the full leading order.

The exact state that survives this obstruction is the labelled
relative-switching fiber. If $b_s(g)$ counts subthreshold product states in
gauge fiber $g$, then

```math
b_s(g)=0
```

is exactly the assertion that gauge $g$ achieves the desired composition gain.
The repository contains the exact max-plus convolution, its Fourier
factorization, the mixed four-cycle term, and finite calibrations showing that
unlabelled scalar profiles miss most of the gain.

The sharp wall is now:

> Prove an empty fiber, or enough good fibers, at the deficit required for the
> power-saving inequality above.

The next useful theorem must do at least one of the following:

1. Bound the number of subthreshold labelled composition triples below the
   relative-gauge fiber count at a power-saving threshold.
2. Prove directly, by character sums or another labelled argument, that some
   relative-gauge fiber is empty.
3. Derive a variational or finite-temperature composition theorem with an
   explicit summable defect while retaining the conditional alignment state.
4. Produce another cross-order mechanism that implies convergence without
   first proving the displayed near-subadditivity estimate.

An exact reformulation without a new estimate does not advance this wall.

## Secondary route: a strict upper constant

The spectral experiments in `SPECTRAL_NUMERICS.md` motivate the substantial
but weaker target

```math
\limsup_{n\to\infty}\frac{F(n)}{n^{3/2}}<\frac12.
```

This would improve the best universal upper constant, but it would not answer
the existence question. An explicit infinite family alone is insufficient for
a limsup statement: its orders must be multiplicatively dense, or it must come
with an asymptotically lossless transfer theorem to all sufficiently large
orders.

The spectral mechanism would require signings on such orders with both

```math
\lVert A_n\rVert_{\mathrm{op}}\le(1+o(1))\sqrt n
\quad\text{and}\quad
\frac{M(A_n)}{n\lVert A_n\rVert_{\mathrm{op}}/2}\le1-\delta
```

for a fixed $\delta>0$. Conference matrices satisfy the first condition, but
the proved Paley alignment theorem approaches the spectral ceiling along a
multiplicatively dense selected prime sequence. Haar-flat real matrices show
the second behavior in a random real model, but they are not sign matrices.
Constructing near-flat sign matrices with a uniform Boolean alignment gap is
the precise spectral wall.

Acceptable progress on this secondary route is therefore:

1. a multiplicatively dense explicit signing family with a proved fixed
   alignment gap and near-minimal operator norm;
2. an infinite family together with a proved lossless size-transfer theorem;
3. a rounding theorem converting Haar-flat or another real flat model to sign
   matrices while preserving both norm and Boolean maximum at leading order;
4. a different all-order construction proving a strict upper constant.

Local-search maxima are lower bounds on the true maximum and cannot certify
any of these upper bounds.

## Closed or supporting routes

The following remain banked as proved results, finite models, or audited
obstructions, but are not independent programs:

- scalar cube, elliptope, graphon, cumulant, and low-moment relaxations;
- the weighted Hamming-ball union-bound certificate;
- scalar negative-replica transport and graph-plus-rectangular transport;
- unlabelled microcanonical profiles;
- isolated Hadamard lifts without an iterable framed state;
- Paley alignment without a minimax lower bound;
- growing the exact-value table without a new structural invariant.

The reported $F(15)=27$ computation is undergoing a fail-closed replay. Until
its receipt is committed, the audited exact table stops at order 14 and the
order-16 statement is only the unconditional upper bound $F(16)\le30$.

## Publication split

- `paper/finite_results.tex` contains the audited finite results, computational
  trust boundaries, Bellman state, non-heredity, and framed order-16 theorem.
- `paper/composition_framework.tex` contains the exact relative-gauge
  composition law, its scalar and labelled refinements, the proved
  obstructions, and the sufficient settling lemma.
- `SPECTRAL_NUMERICS.md` is an explicitly exploratory companion note, not a
  theorem about sign matrices.
- `paper/second_attempt.tex` remains the complete research archive.
