# Active research program

This file records the deliberately narrowed research program after the broad
exploration phase. The complete proof-search history remains in
`RESEARCH_LEDGER.md`, `RESEARCH_CONTINUATION.md`, and
`paper/second_attempt.tex`. The tag `research-frontier-2026-08-05` freezes that
broad frontier.

## Objective

Prove that

```text
F(n) / n^(3/2)
```

converges, or isolate a comparably decisive obstruction. The limit is not
currently known to exist.

The [single-split note](paper/mo-413935-one-split.pdf) reduces the problem
to convergence of the signed series with terms
`(H(3n) - H(2n) - H(n)) / n^2`, where `H(n) = F(n)^(2/3)`.
A concrete sufficient target, still unproved, is

```text
H(3m^2) <= H(2m^2) + H(m^2) + C m^2 / (log m)^2
```

for all sufficiently large integers `m` and a fixed constant `C`.
A bound on the reverse difference would also suffice. The proof uses
monotonicity to absorb the gaps between consecutive squares. An alternative
criterion on page 3 permits the worse normalized score of the two pieces,
averaged over balanced splits.

The earlier all-pairs convergence target is

```text
H(n + m) <= H(n) + H(m) + O((n + m)^(1 - delta)),
H(n) = F(n)^(2/3),
```

for some fixed `delta > 0`. This power-saving near-subadditivity would force
the convergence of `H(n) / n`, and hence of `F(n) / n^(3/2)`.

## December 2026 research draft

[Strict asymptotic bounds](paper/mo-413935-strict-bounds.pdf) gives

```text
0.4550648 < liminf F(n)/n^(3/2) <= limsup F(n)/n^(3/2) < 1/2.
```

The proof excludes a limit of one half. It leaves open whether any two
subsequences can approach different values inside this interval. The
finite order-32 certificate and arithmetic have separate checks. The
analytic arguments await independent review.

One sufficient next step would be to start with arbitrarily large
near-minimizers along a sequence attaining the lower limit, then construct
designs of all sufficiently large orders with normalized loss tending to
zero as the starting order grows. Section 7 beats the spectral ceiling, but
has no such dependence on the smaller optimum. Appendix D gives a necessary
condition on the starting designs through random vertex deletion.

## Relative-gauge composition

A second sufficient route uses the exact labeled relative-gauge composition law.

For fixed internal signings `A`, `B`, and rectangular cross signing `C`, the
product of their local state spaces maps onto a relative-switching group with
equal fibers. The maximum of the full signing in each gauge is exactly the
maximum local energy in the corresponding fiber. Equivalently, its gain below
the independent ceiling is the minimum total local deficit in that fiber.

At a proposed target deficit `s`, let `b_s(g)` count subthreshold product
triples in the gauge fiber `g`. The exact task is to prove that a suitable
choice of near-optimal blocks and cross seed has

```text
min_g b_s(g) = 0
```

at the deficit needed for the power-saving inequality above. A stronger and
more stable theorem would prove that exponentially many fibers are empty or
good.

Appendix B proves a uniform exponential upper bound on the fraction of
successful choices for proportional splits. This rules out a positive
density. It allows a large absolute number of successes. The proof still
needs to distinguish one success from zero.

Three ways forward are

1. A direct character-sum or Fourier argument proving an empty relative-gauge
   fiber at the required threshold.
2. A quantitative abundance theorem for good fibers, strong enough to survive
   repeated proportional composition with a summable error.
3. A closed variational limit for the full relative-switching distribution
   that implies the same power-saving composition inequality.

The first mixed four-cycle Hamiltonian and the complete labeled-shell Fourier
factorization are concrete starting states. They are useful only if they lead
to a cross-order estimate.

## Acceptance test for new work

A new result belongs in the active program only if it does at least one of the
following:

- proves or quantitatively advances the displayed near-subadditivity bound;
- proves a nontrivial uniform bound on the labeled fiber minimum or on the
  abundance of good gauges;
- supplies an iterable invariant with a proved composition rule and
  `o(N^(3/2))` loss;
- proves nonconvergence by matching infinite-family upper and lower bounds.

Finite computation remains useful when it distinguishes candidate labeled
states or tests a proposed theorem. Growing the exact-value table by itself is
not an active asymptotic objective.

## Order-16 program (next finite target)

The banked results leave `F(16) = 28` or `F(16) = 30`. The two outcomes cost
very differently, so the program is ordered:

1. Witness hunt first. `F(16) = 28` is settled by one explicit order-16
   signing with maximum 28. Seeds worth exhausting before any tower run:
   the pinned framed-Hadamard family (`verification/verify_framed_hadamard_lift_30.py`),
   two-row extensions of the order-14 Paley conference matrix, and one-row
   extensions of order-15 signings with maximum 27. All evaluations are
   exact integer scans of the projective spin cube.
2. Sizing probe second. Measured 2026-08-22: a complete geng pass gives
   exactly `|T_12(26)| = 339,627,212` (all 1,018,997,864 residual graphs
   processed, 33.3% kept). Sampled keep-rates: 218.0 raw extensions per
   source at level 12->13 (threshold 26, 20,000 sources) and 1.83 at level
   13->14 (threshold 27, 4,000 children), projecting roughly 5.7 billion
   order-13 classes and 750 million order-14 classes, with about a
   terabyte of raw intermediate stream. Feasible as a one-to-two-week
   engineered run once the pruning stage is ported to GPU batching;
   validate the port by replaying the threshold-25 tower first.
   Original step text follows. Proving `F(16) = 30` needs the threshold tower with
   parity-forced levels 26 / 26 / 27 / 27 at orders 12 / 13 / 14 / 15: its
   final level is exactly the set of order-15 minimizers. The unknown is
   `|T_12(26)|` (between 82,502,142 and the 1,018,997,864 total) and the
   level-13 blowup. Measure both the way `order15_tower/F15_chain.txt`
   sized the threshold-25 tower: a complete geng count at threshold 26 plus
   sampled per-source extension keep-rates. No tower run before a sizing
   estimate exists.
3. The tower itself only if the sizing is sane. The energy-pruning stage
   ports to GPU batching; canonical labeling, deduplication sorts, and disk
   are the expected bottlenecks.

Order 17 is out of scope: it would need order-16 catalogues at deeper
thresholds as an intermediate level and is strictly harder than the
undecided order-16 computation.

## Banked, not active

The following are retained as proved results, finite models, or closed routes,
but are not independent research programs in this phase:

- exact values through order 15 (F(15) = 27 by the completed threshold-25
  tower) and the order-16 upper bound `F(16) <= 30`;
- the weighted Bellman identities and finite optimizer non-heredity;
- scalar cube, elliptope, graphon, spectral, cumulant, and moment relaxations;
- scalar negative-replica transport and graph-plus-rectangular transport;
- the weighted Hamming-ball union-bound composition certificate;
- isolated Hadamard lifts without an iterable framed state;
- Paley alignment as a route to a limit of one half, excluded by the new bound.

These results are documented in the archive and in the focused finite-results
manuscript. They should not be reproved unless a materially different mechanism
feeds the active cross-order target.

## Publication split

- `paper/one_split.tex` contains the signed series equivalence, the
  restriction to square indices and the balanced average criterion.
- `paper/strict_bounds.tex` contains both strict asymptotic bounds, two
  composition obstructions, an explicit gap and a deletion theorem.
- `paper/finite_results.tex` contains the exact finite results, certificate
  boundaries, Bellman state, non-heredity, and framed order-16 theorem.
- `paper/composition_framework.tex` contains the exact relative-gauge
  composition law, its scalar and labeled refinements, the proved
  obstructions, and the settling lemma.
- `paper/second_attempt.tex` remains the complete research archive. It is not
  being shortened or overwritten.

No manuscript claims that the MathOverflow limit problem is solved.
