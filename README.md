# MathOverflow 413935: Min-max quadratic forms of signs

Research notes, exact computations, and reproducible verification for Paata
Ivanisvili's [MathOverflow question](https://mathoverflow.net/questions/413935/min-max-of-a-quadratic-form-of-plus-minus-ones).

For a symmetric zero-diagonal sign matrix `A`, define

```math
Q_A(x)=\sum_{1\le i\lt j\le n}a_{ij}x_ix_j,
\qquad
M(A)=\max_{x\in\{-1,1\}^n}|Q_A(x)|,
\qquad
F(n)=\min_A M(A).
```

**Does the normalized score converge?** This remains open. Our December
2026 manuscripts give a narrower interval for every subsequential limit.

```math
0.45515
< \liminf_{n\to\infty}\frac{F(n)}{n^{3/2}}
\le \limsup_{n\to\infty}\frac{F(n)}{n^{3/2}}
\le \frac12-2^{-25}.
```

[Bounds and their history](BOUNDS.md) ·
[Submit a bound or check](https://github.com/Robby955/mo-413935-research/issues/new?template=bound.yml) ·
[Original bounds paper](paper/mo-413935-strict-bounds.pdf) ·
[Upper bound](paper/mo-413935-paired-rows.pdf) ·
[Lower bound](paper/mo-413935-terminal-flip.pdf) ·
[Gaussian comparison across orders](paper/mo-413935-gaussian-widths.pdf) ·
[Three-page convergence note](paper/mo-413935-one-split.pdf) ·
[Lower bound source](paper/terminal_flip.tex) ·
[Lean proof of the strict bound](verification/StrictUpper.lean) ·
[Discrete separation proof](paper/mo-413935-discrete-separation.pdf) ·
[Verification](verification/README.md#lean-upper-bound) ·
[BibTeX](CITATION.bib)

## What changed since July

The [earlier work](https://github.com/Robby955/mo-413935-research/tree/61ac2268b6f9234c3ea268e7a7072ac72141f36b)
gave the interval from 1/π to 1/2. We obtain the lower bound from
repeated random tests at each vertex. Averaging the two signs of the
quadratic form cancels a term that a one-sided test leaves behind.

Our construction rules out 1/2 even along a subsequence. A score near
that value in our construction would force a sign vector close to an
eigenspace. A 32-by-32 matrix turns that event into an impossible match
between two finite sets of coordinate values. A
[second argument](paper/mo-413935-close-matches.pdf) counts the near
matches that survive a random permutation. One row of the matrix suffices
to detect a conflict, giving a gap of `2^(-56)`.

The [paired coordinates paper](paper/mo-413935-paired-rows.pdf) starts with a parity observation.
Two signs have even sum and even difference. One equation per
pair of coordinates is enough to constrain their residues. Counting
the possible words on a lattice gives a gap of `2^(-25)`. This puts the
upper endpoint at 0.4999999701976776123046875. Section 3 uses a
piecewise linear function with four slopes in the Gaussian test,
raising the lower bound from 0.4550648 to 0.4551046.

[A terminal sign change](paper/mo-413935-terminal-flip.pdf) raises it to
**0.45515**. A second Gaussian coordinate flags a small set of cases
where changing the final decision improves the test. This changes the
sign on about 0.022% of outcomes. The
[rational calculation](verification/verify_flip.py) gives a lower
endpoint of 0.4551509127458 for the modified test.

![The symmetric construction uses 288 copies of a transform, 288 of its transpose and 448 of a symmetric transform. Signs are omitted.](figures/sign_frame.svg)

We still need to control the total change across many sizes. A construction that
beats a fixed constant can still fall short of the best normalized score
at a smaller size. Appendices A and B show why counting or sampling block
signs is difficult. Appendix D proves that a sequence attaining the lower
limit must have exponentially many well-separated near-maximizers.

**What Lean proves**

[Theorem `SignGap.eventual_signings`](verification/StrictUpper.lean) gives
one positive ε such that for every sufficiently large n, some edge signing
keeps the absolute score below `(1/2 − ε) n √n` for every vertex signing.
[`SignGap.strict_upper`](verification/StrictUpper.lean) gives the strict
limsup inequality. Both proofs include the construction of the separating
transforms. Neither assumes convergence.

**Review status**

Rob Sneiderman with Astra 6.3, 12 December 2026. The
[replay instructions](verification/README.md#lean-upper-bound) cover the
qualitative strict upper bound and parts of the
[upper](verification/README.md#paired-coordinates-and-the-four-slope-test)
and [lower](verification/README.md#terminal-sign-change) arguments.
The full proofs of the specific gap `2^(-25)` and of the lower bound are
written arguments. Exact arithmetic checks both numerical certificates.
Independent review is pending.

## Film

[![Watch the MO 413935 film](figures/mo-413935-research-film-poster.png)](https://cdn.jsdelivr.net/gh/Robby955/mo-413935-research@6ef37905d92908b7c091e947ea8ce00d933cd60e/media/mo-413935-research-film.mp4)

A 1 minute 50 second visual introduction to the signed-graph game, the exact
frontier through `F(15) = 27`, and the still-undecided case
`F(16) ∈ {28, 30}`.

[Watch the full film (1080p)](https://cdn.jsdelivr.net/gh/Robby955/mo-413935-research@6ef37905d92908b7c091e947ea8ce00d933cd60e/media/mo-413935-research-film.mp4) ·
[Watch the 7-second visual loop](https://cdn.jsdelivr.net/gh/Robby955/mo-413935-research@f88019e7f8561f51d14e6b9450b0bb08c1f9cf92/media/mo-413935-hero-loop.mp4)

## The game

A designer labels each edge of the complete graph on `n` vertices with
`+1` or `-1`. A player sees the labels and assigns a sign to each vertex.
Each edge scores the product of its label and its two endpoint signs.
The player wants the total as far from zero as possible, in either
direction. The designer wants it close to zero. `M(A)` is the player's
best score against one design and `F(n)` is the score under best play.

For any large design, a player can force at least the lower bound. The
upper bound gives designs that hold every player strictly below the old
asymptotic ceiling.

## Focused outputs

- [A terminal sign change for quadratic sign discrepancy](paper/mo-413935-terminal-flip.pdf)
  raises the lower bound to 0.45515. See the
  [source](paper/terminal_flip.tex), [certificate](verification/verify_flip.py)
  and [Lean algebra](verification/Terminal.lean).
- [Gaussian widths and changes of order for quadratic signs](paper/mo-413935-gaussian-widths.pdf)
  compares the noisy optima at orders `m` and `m+k`. At fixed positive
  noise the difference is at most a constant times `k/(m+k)` for
  `1 ≤ k ≤ m`. At zero noise the continuous relaxation approximates
  the original score with error of order `n^(-1/4)`. See the
  [source](paper/gaussian_widths.tex) and
  [scope of the Lean checks](verification/README.md#gaussian-widths-and-changes-of-order).
- [Paired coordinates and a four-slope test for quadratic signs](paper/mo-413935-paired-rows.pdf)
  gives the current upper bound and the earlier lower bound. See the
  [upper checks](verification/verify_paired.py),
  [lower checks](verification/verify_profile.py) and
  [Lean estimates](verification/Paired.lean).
- [Counting close matches in quadratic sign discrepancy](paper/mo-413935-close-matches.pdf)
  proves the improved explicit gap by bounding the number of inputs near
  a product set. [Source](paper/close_matches.tex) and
  [numerical checks](verification/verify_matches.py).
- [Strict asymptotic bounds for quadratic sign discrepancy](paper/mo-413935-strict-bounds.pdf)
  gives the original strict bounds, results for the square Gale–Berlekamp switching
  game and constraints on possible proofs of convergence.
- [A discrete proof of finite-alphabet separation](paper/mo-413935-discrete-separation.pdf)
  gives another proof of Section 6 using finite entropies, permutations
  and a cosine estimate. Section 3 explains how the
  [Lean construction](verification/Separation/Construction.lean) uses one
  permutation per level and proves the strict bound for every large order.
  [Source](paper/discrete_separation.tex).
- [Noise and near-optimal signings](paper/mo-413935-perturbations.pdf)
  gives a continuous optimization problem with error of order `n^(-1/6)`
  and a bound on how much the optimum changes with the noise.
  Section 4 compares two orders and explains the remaining gap.
  [Source](paper/perturbations.tex).
- [A single split for the quadratic sign limit](paper/mo-413935-one-split.pdf)
  reduces convergence to a signed series and gives two sufficient tests.
- [Random cross edges at the two-to-one split](paper/mo-413935-random-cross.pdf)
  shows why choosing the edges between two groups uniformly at random
  is unlikely to work. At sizes `2l` and `l` the chance of success is at
  most `exp(−c l²)` even with a small fixed fraction of edits and free
  choice of all internal signs. Structured choices remain possible.
  [Source](paper/random_cross.tex) and
  [scope of Lean checks](verification/README.md#random-cross-edges).
- [Changing the order of a quadratic sign design](paper/mo-413935-changing-order.pdf)
  proves a Gaussian limit for small random restrictions and rules out
  uniform score approximation by one class of local enlargement rules.
  The [source](paper/changing_order.tex) includes both tail estimates.
- [Finite structure in a min-max quadratic sign problem](paper/mo-413935-finite-results.pdf)
  covers the exact values through order 15, computational certificate
  boundaries, optimizer non-heredity, the weighted Bellman identity, and the
  pinned framed-Hadamard theorem proving `F(16) <= 30`.
- [Relative-gauge composition for quadratic sign discrepancy](paper/mo-413935-composition-framework.pdf)
  gives the exact labeled block-composition law, its finite-temperature
  alignment form, the audited scalar obstructions, and the precise sufficient
  cross-order theorem that remains open.

The [earlier research note](paper/mo-413935-second-attempt.pdf) and its
[source](paper/second_attempt.tex) remain the broad archive. The tag
`research-frontier-2026-08-05` freezes the exploration frontier before this
publication split. Failed approaches have not been deleted.

The active research scope is in [ACTIVE_RESEARCH.md](ACTIVE_RESEARCH.md). A
self-contained prompt for a public frontier model is in
[COMPOSITION_FRONTIER_PROMPT.md](COMPOSITION_FRONTIER_PROMPT.md). The earlier
[broad prompt](FRONTIER_MODEL_PROMPT.md) is retained for provenance.

## First cases

For `n = 1` there are no edges at all, so every score is zero and
`F(1) = 0`.

For `n = 2` there is a single edge. Whatever its label, its score is `+1`
or `-1`, so every assignment has absolute score exactly 1 and `F(2) = 1`.

For `n = 3` the player defeats the designer completely: whatever the three
labels, the player can make all three edges score the same sign. The reason
is the identity

```math
(x_1x_2)(x_1x_3)(x_2x_3)=1,
```

which says the three products induced by any vertex assignment always have
product `+1`. Given labels `(a_12, a_13, a_23)`, either the labels have
product `+1`, and the player matches all three edges for a score of `+3`,
or their negation does, and the player anti-matches all three for `-3`.
Either way `F(3) = 3`, the maximum possible.

![The two triangle classes](figures/first_cases.svg)

At `n = 4` this stops: the best design holds the worst case to `F(4) = 4`,
below the maximum possible score of 6. The designer gains ground for the
first time, and the rest of the table measures exactly how much ground the
designer can keep gaining as `n` grows.

## Finite results

The exact finite sequence is

| `n` | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `F(n)` | 0 | 1 | 3 | 4 | 4 | 5 | 9 | 10 | 12 | 13 | 17 | 18 | 20 | 21 | 27 |
| `F(n)/n^1.5` | 0.000 | 0.354 | 0.577 | 0.500 | 0.358 | 0.340 | 0.486 | 0.442 | 0.444 | 0.411 | 0.466 | 0.433 | 0.427 | 0.401 | 0.465 |

The normalized row is rounded to three decimals; whether it converges
is the open question. The lower certificates at orders 11, 13, and 15 are computer-assisted. Their
completeness trusts nauty's isomorph-free graph generation and canonical
deduplication; all stream counts, digests, producer exits, surviving records,
and explicit witnesses are checked separately. The order-15 value comes from a
threshold tower: no order-15 signing has maximum at most 25, and extending the
order-14 Paley conference matrix by its best sign row gives 27 exactly. The
final tower level is replayed in full from a committed, digest-pinned
catalogue of all 1,313,164 order-14 signings with maximum at most 25. The
order-16 result is only

```math
F(16)\le 30.
```

One rung higher, the order-18 Paley conference matrix has maximum 33, so
puncturing and even order-17 parity give `F(17) <= 32` unconditionally.

Monotonicity from `F(15) = 27` and even order-16 parity leave only
`F(16) = 28` or `F(16) = 30`. Neither value is claimed here. An exact
reduction narrows the first case: any order-16 signing with maximum at most
28 has all 120 of its order-14 pair-deletions at maximum exactly 27. This
follows from an exhaustive completion search over the committed order-14
catalogue: exactly 163 of its 1,313,164 signings admit extension rows of
order-15 maximum 27 (316 rows in all), and no completion of any such pair
reaches maximum 28; the completion minimum is 30, independently matching
the framed-Hadamard ceiling. The 316 extensions collapse to exactly 30
rooted canonical classes of order-15 minimizers, the complete list of
minimizers having a deletion of maximum at most 25
(`verification/order15_minimizers_rooted.g6`). Deciding `F(16)` is thereby
reduced to order-15 minimizers all of whose deletions have maximum 27; none
is currently known. Replay with
`python3 verification/research_order16_reduction.py --jobs 4`.

Other banked results include:

- `F(n) <= F(n+1) <= F(n)+n` and the parity-refined puncturing bound;
- the exact augmented cut-code identity
  `F(n) = choose(n,2) - 2 rho(D_n)`;
- the Gaussian lower bound `F(n) >= n sqrt(n-1) / pi`;
- an exact fixed-density cut-discrepancy equivalence up to `O(n)`;
- an exact energy-weighted covering-radius formula for one-vertex extension;
- finite optimizer non-heredity, including the complete `2+8` obstruction;
- the exact relative-gauge max-plus convolution for arbitrary two-block
  composition;
- an exact finite-temperature conditional-alignment chain whose
  zero-temperature slope is the optimizer-compatible composition gain;
- the framed order-16 construction and matching lower bound 30 inside its
  pinned oriented-Hadamard family.

The broad archive also records the cube and elliptope relaxations, linear cut
code and signed MacWilliams identity, graphon and spectral losses, negative
replica transport obstruction, scalar microcanonical profile, labeled Fourier
occupancy hierarchy, Paley alignment, Hadamard lifts, and all failed
amplification attempts.

## What would prove convergence

Set

```math
H(n)=F(n)^{2/3}.
```

The [single-split note](paper/one_split.tex) proves that the limit exists
if and only if this series converges.

```math
\sum_{n\ge1}\frac{H(3n)-H(2n)-H(n)}{n^2}
```

Its partial sums are bounded. Convergence of the series remains open.
Corollary 2 shows that a one-sided bound at square indices alone would
suffice. For example, it would be enough to have the following inequality
for every sufficiently large integer `m` and some fixed `C`.

```math
H(3m^2)\le H(2m^2)+H(m^2)+\frac{C m^2}{(\log m)^2}.
```

The older approach asks for a uniform estimate

```math
H(n+k)\le H(n)+H(k)+O\!\left((n+k)^{1-\delta}\right)
```

for some `delta > 0`. Bounding the internal blocks and the rectangular
cross block separately loses the leading scale because those contributions
can cancel on the same spin assignment.

The surviving exact state is the labeled relative-switching fiber. For a
deficit threshold `s`, let `b_s(g)` count subthreshold product states in gauge
fiber `g`. Then

```math
b_s(g)=0
```

is exactly the assertion that gauge `g` achieves the desired composition
gain. Existence of a good gauge for suitable blocks at every split would
suffice. For proportional splits, Appendix B of the new paper shows that
the fraction of good gauges is exponentially small, uniformly over the
three fixed blocks. An exponentially small upper bound on this fraction
allows both many successes and none.

A proof based on forcing the value 1/2 along any sequence would contradict
the strict upper bound. The earlier alignment results still describe
those particular designs.

## Repository map

- [Citation metadata](CITATION.cff)
- [Active research program](ACTIVE_RESEARCH.md)
- [Composition-only frontier prompt](COMPOSITION_FRONTIER_PROMPT.md)
- [Finite-results source](paper/finite_results.tex)
- [Composition-framework source](paper/composition_framework.tex)
- [Broad research note](paper/mo-413935-second-attempt.pdf)
- [Independent audit](AUDIT.md)
- [Literature and concept map](LITERATURE.md)
- [Continued proof search](RESEARCH_CONTINUATION.md)
- [Proof-search ledger](RESEARCH_LEDGER.md)
- [Original ledger](STATUS.md)
- [Verification guide](verification/README.md)

## Reproduce the focused checks

The [upper-bound project](verification/README.md#lean-upper-bound) uses
Lean and mathlib 4.36.0. Run `./verification/replay.sh` from the repository
root after installing the dependencies described there.

The following smaller checks use Python 3.10 or later and Lean 4.28.0.
Each runs with its language's standard library.

```bash
(cd verification && python3 verify_profile.py && python3 verify_flip.py && python3 verify_paired.py)
python3 verification/verify_constant.py
python3 verification/verify_frame.py --compare-lean
lean +leanprover/lean4:v4.28.0 -j1 verification/Frame.lean
```

The following checks cover the earlier manuscripts.

```bash
python3 verification/verify_attempt.py
python3 verification/research_exact_small_n.py --max-n 10
python3 verification/research_order11_certify.py
python3 verification/research_order13_certify.py
python3 verification/research_order15_certify.py
python3 verification/research_cross_block_composition.py
python3 verification/verify_nonlinear_bellman.py
python3 verification/verify_relative_profile_composition.py
python3 verification/verify_labeled_shell_parseval.py
python3 verification/verify_negative_replica_alignment.py
python3 verification/verify_framed_hadamard_lift_30.py
```

Some exhaustive checks require nauty, NetworkX, NumPy, or `z3-solver`; the
order-13 full-stream scan is expensive. The order-15 certificate replays its
deciding tower level in full with
`python3 verification/research_order15_certify.py --full --jobs 4`; the
lower tower levels can be re-derived from the committed driver in
`verification/order15_tower/` in about a day of machine time. The
verification guide gives exact dependencies, expected output, deterministic
seeds, stream digests, corruption controls, and trust boundaries.

The framed order-16 construction also has an independent strict-C verifier:

```bash
cc -std=c11 -O3 -Wall -Wextra -Wpedantic -Wconversion -Wshadow -Werror \
  verification/verify_framed_hadamard_lift_30.c \
  -o /tmp/verify_framed_hadamard_lift_30
/tmp/verify_framed_hadamard_lift_30
```

Build the focused manuscripts with the following commands.

```bash
latexmk -pdf -interaction=nonstopmode -halt-on-error \
  -jobname=mo-413935-terminal-flip \
  -output-directory=paper paper/terminal_flip.tex
latexmk -pdf -interaction=nonstopmode -halt-on-error \
  -jobname=mo-413935-gaussian-widths \
  -output-directory=paper paper/gaussian_widths.tex
latexmk -pdf -interaction=nonstopmode -halt-on-error \
  -jobname=mo-413935-paired-rows \
  -output-directory=paper paper/paired_rows.tex
latexmk -pdf -interaction=nonstopmode -halt-on-error \
  -jobname=mo-413935-changing-order \
  -output-directory=paper paper/changing_order.tex
latexmk -pdf -interaction=nonstopmode -halt-on-error \
  -jobname=mo-413935-one-split \
  -output-directory=paper paper/one_split.tex
latexmk -pdf -interaction=nonstopmode -halt-on-error \
  -jobname=mo-413935-strict-bounds \
  -output-directory=paper paper/strict_bounds.tex
latexmk -pdf -interaction=nonstopmode -halt-on-error \
  -jobname=mo-413935-finite-results \
  -output-directory=paper paper/finite_results.tex
latexmk -pdf -interaction=nonstopmode -halt-on-error \
  -jobname=mo-413935-composition-framework \
  -output-directory=paper paper/composition_framework.tex
```

## Provenance

Rob Sneiderman selected the problem, directed the research and maintains
the repository. The December arguments, code and internal reviews were
generated in Codex using multiple agents including Astra 6.3. The
model credit in [the suggested citation](CITATION.cff) identifies its role
in that work. Earlier manuscripts and their audits remain available with
their original scope.
