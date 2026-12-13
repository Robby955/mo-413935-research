# Quadratic sign discrepancy

[Question on MathOverflow](https://mathoverflow.net/questions/413935/min-max-of-a-quadratic-form-of-plus-minus-ones) ·
[Submit a bound or check](https://github.com/Robby955/mo-413935-research/issues/new?template=bound.yml) ·
[Open submissions](https://github.com/Robby955/mo-413935-research/issues) ·
[Citation data](CITATION.bib)

**Does the sequence converge?** The question remains open. This page tracks
bounds on two numbers that exist regardless of convergence.

```math
a_n=\frac{1}{n^{3/2}}\min_{a_{ij}\in\{-1,1\}}\max_{x\in\{-1,1\}^n}
\left\lvert\sum_{1\le i\lt j\le n} a_{ij}x_i x_j\right\rvert,
\qquad C_-=\liminf_{n\to\infty}a_n,\quad C_+=\limsup_{n\to\infty}a_n.
```

Each edge counts once. With a symmetric matrix and a zero diagonal, the
quadratic form `xᵀAx` counts each edge twice. Divide that score by two.

## Bounds recorded here

```math
\begin{array}{lcc}
\text{Manuscript} & \text{Lower bound} & \text{Upper bound} \\
\text{25 Jul 2026} & C_- \ge 1/\pi & C_+ \le 1/2 \\
\text{12 Dec 2026} & C_- > 0.45515 & C_+ \le 1/2-2^{-25}
\end{array}
```

[Lean proves the strict inequality](verification/StrictUpper.lean)
`C₊ < 1/2` with a fixed positive gap for all sufficiently large orders.
The lower endpoint comes from
[A terminal sign change](paper/mo-413935-terminal-flip.pdf).
The upper bound comes from
[Paired coordinates and a four-slope test](paper/mo-413935-paired-rows.pdf).
The upper endpoint is 0.4999999701976776123046875. Both numerical
bounds are manuscript results awaiting independent review.

### Upper bounds on the limsup

- **25 Jul 2026** · [July note, Section 4][july]. Restrict a conference
  matrix of slightly larger order to get the bound 1/2. A separate
  [Lean proof](verification/UpperBound.lean) now gives the same bound
  using symmetric Hadamard matrices.
- **12 Dec 2026** · [December draft, Sections 6–7 and Appendix C][dec].
  A symmetric construction separates both eigenspaces from sign vectors.
  Appendix C gives the earlier explicit gap `2^(-2^291)`.
- **12 Dec 2026** · [Strict upper bound in Lean](verification/StrictUpper.lean).
  The [discrete proof, Section 3](paper/mo-413935-discrete-separation.pdf)
  explains how to choose a single permutation per level. This supplies the
  finite-alphabet separation needed in Section 7. The
  [replay](verification/README.md#lean-upper-bound) covers the construction,
  the passage to every sufficiently large order and the strict limsup.
- **12 Dec 2026** · [Counting close matches](paper/mo-413935-close-matches.pdf).
  Theorem 1 improves the gap to `2^(-56)`. Theorem 2 gives a linear bound
  on the exponential rate of close matches, up to a decoding error.
  [Lean and exact arithmetic](verification/README.md#counting-close-matches)
  check the frame grids, the column estimate and the numerical margins.
  The entropy argument awaits independent review.
- **12 Dec 2026** · [Paired coordinates, Sections 1–2][paired].
  An average over variance thresholds bounds the count of lattice words.
  One congruence per pair of sites suffices. The gap is `2^(-25)`.
  [Checks and scope](verification/README.md#paired-coordinates-and-the-four-slope-test).

### Lower bounds on the liminf

- **25 Jul 2026** · [July note, Section 3][july]. Gaussian signs give 1/π.
- **12 Dec 2026** · [December draft, Sections 1–5][dec]. Repeated vertex
  tests use both signs of the score. [Rational interval arithmetic][checks]
  on 4,096 intervals gives a lower bound of 0.4550648768 on the test score.
- **12 Dec 2026** · [Four-slope Gaussian test, Section 3][paired].
  A [rational calculation](verification/verify_profile.py) gives the lower
  endpoint 0.455104621988 for this test, above 0.4551046.
- **12 Dec 2026** · [A terminal sign change](paper/mo-413935-terminal-flip.pdf).
  A second Gaussian coordinate determines where to reverse the last sign.
  The [rational check](verification/verify_flip.py) gives a lower
  endpoint of 0.4551509127458. [Lean checks](verification/README.md#terminal-sign-change)
  the expansion and final implication. The analytic proof awaits review.

The December drafts credit Rob Sneiderman with Astra 6.3.
Dates refer to manuscripts. The history covers the sources linked here
and makes no claim of priority.

## Which quantity does a construction bound?

An upper bound along an infinite sequence of orders bounds C₋. To bound
C₊ by the same number, one sufficient condition is that consecutive
orders in that sequence have ratio tending to one.

Indeed, suppose a design at order `N` has normalized score at most `u`.
At any smaller order `n`, keep `n` vertices and fill the other spins with
independent fair signs. The expected full score is the score on the kept
vertices. Taking absolute values and maximizing gives

```math
a_n\le u\,(N/n)^{3/2}.
```

Choose the next available order above each `n`. If the ratios tend to
one, the extra factor tends to one too. If `N(n)/n` tends to `R` and the
designs have normalized scores at most `u + o(1)`, then `C₊ ≤ u R^(3/2)`.
[The Lean transfer theorem](verification/Upper/Transfer.lean) proves
this statement. A finite example alone determines neither limit.

## Work on convergence

- [Gaussian widths and changes of order](paper/mo-413935-gaussian-widths.pdf)
  gives a linear estimate in the fraction of vertices added at fixed
  positive noise. The constant grows as the noise tends to zero.
  Theorem 5 reduces the error in rounding the continuous relaxation at
  zero noise from order `n^(-1/6)` to `n^(-1/4)`. Theorem 7 improves the
  greedy lower estimate for a growing block of vanishing relative size.
  These written results await review and leave both endpoints unchanged.
  [Lean checks](verification/README.md#gaussian-widths-and-changes-of-order).
- [A single split][split] reduces equality of the two limits to convergence
  of one signed series comparing orders `n`, `2n` and `3n`. Its convergence
  remains unproved.
- [Random cross edges at the two-to-one split](paper/mo-413935-random-cross.pdf)
  shows why choosing the edges between two groups uniformly at random
  is unlikely to work. At sizes `2l` and `l` the chance of success is at
  most `exp(−c l²)` even with a small fixed fraction of edits and free
  choice of all internal signs. Structured choices remain possible.
  The probability estimate is a written proof awaiting review.
- [Changing the order of a quadratic sign design](paper/mo-413935-changing-order.pdf)
  treats random restrictions of vanishing density and enlargement by
  local functions. It leaves room for exceptional restrictions and for
  estimates that compare maxima directly. Both arguments await review.
- [Noise and near-optimal signings](paper/mo-413935-perturbations.pdf)
  compares the original problem with a continuous optimization problem
  with independent Gaussian noise. Section 4 bounds the cost of adding
  vertices. The bounds are too far apart to prove convergence.

## Contributing

[Open a submission](https://github.com/Robby955/mo-413935-research/issues/new?template=bound.yml)
with a proof or a reproducible example. Give the exact inequality, its
range of orders, the source and how to credit the result. For computations,
include the input, command, precision and error control. If a proof or a
check is missing, say which part remains open.

Numerical leads can be discussed in issues. A table row needs a source
with a checkable argument. Corrections and independent checks should link
to the exact version reviewed. Keep older results visible when improving
a bound and identify any withdrawn claim.

[july]: https://github.com/Robby955/mo-413935-research/blob/61ac2268b6f9234c3ea268e7a7072ac72141f36b/paper/mo-413935-ai-attempt.pdf
[dec]: https://github.com/Robby955/mo-413935-research/blob/f67692ecd8ff441cd98453bc5b0e680009cfe39b/paper/mo-413935-strict-bounds.pdf
[checks]: https://github.com/Robby955/mo-413935-research/blob/f67692ecd8ff441cd98453bc5b0e680009cfe39b/verification/README.md#strict-asymptotic-bounds
[split]: https://github.com/Robby955/mo-413935-research/blob/bb751c335bc77e429dc6c9213b5d35adc9bfc0a2/paper/mo-413935-one-split.pdf
[paired]: https://github.com/Robby955/mo-413935-research/blob/paired-rows-v1/paper/mo-413935-paired-rows.pdf
