# Why the upper bound 1/2 is hard to improve

This file records the measurements behind the secondary upper-bound route. It is
evidence and orientation, not proof: nothing here changes the audited bounds

```math
\frac1\pi\le \liminf_{n\to\infty}\frac{F(n)}{n^{3/2}}
\le \limsup_{n\to\infty}\frac{F(n)}{n^{3/2}}\le\frac12.
```

## The ceiling, and the one quantity that controls it

For any signing $A$, Cauchy--Schwarz gives
$M(A)\le n\lVert A\rVert_{\mathrm{op}}/2$, while
$\lVert A\rVert_{\mathrm{op}}\ge\sqrt{n-1}$ by the Frobenius norm. Equality
holds exactly when $A^2=(n-1)I$, namely for a symmetric conference matrix.
Thus a conference matrix, when one exists, has the smallest possible spectral
ceiling

```math
M(A)\le\frac{n\sqrt{n-1}}2.
```

Principal submatrices of conference matrices at nearby orders are what give
the audited all-order asymptotic upper bound $\limsup\le1/2$; the display is
not an all-order finite bound without such an existence or transfer input.

Write the alignment fraction

```math
m(A)=\frac{M(A)}{n\lVert A\rVert_{\mathrm{op}}/2},
```

the share of the ceiling that sign vectors actually reach. Universally,
$0\le m(A)\le1$. The Gaussian lower bound from the main note gives only

```math
m(A)\ge \frac{2\sqrt{n-1}}{\pi\lVert A\rVert_{\mathrm{op}}}.
```

For conference matrices this specializes to $m(A)\ge2/\pi$. Nesterov's
$\pi/2$ comparison does not directly establish the same floor for arbitrary
indefinite sign matrices with the two-sided objective used here.

## A first-moment cap for flat spectra

Suppose $A$ has a flat spectrum, all eigenvalues $\pm\sqrt n$, with $P_+$ the
projection onto the top eigenspace of dimension $n/2$. Then

```math
x^{\mathsf T}Ax=\sqrt n\bigl(2\lVert P_+x\rVert_2^2-n\bigr),
```

so the question is only how well a sign vector aligns with `P+`. For a Haar
random subspace and fixed `x` with `|x|^2 = n`, the quantity `|P+x|^2/n` is
Beta(n/4, n/4), whose large-deviation rate at `t` is
`(1/4)*log(1/(4t(1-t)))` per coordinate. Setting `t = (1+m)/2` gives
`4t(1-t) = 1-m^2`, and balancing against the `2^n` sign vectors,

```math
\frac14\log\frac1{1-m^2}=\log2
\quad\Longrightarrow\quad
m=\frac{\sqrt{15}}4=0.9682\ldots.
```

More precisely, for every fixed $\varepsilon>0$, the union bound implies that
a Haar-random balanced flat-spectrum matrix has maximum alignment at most
$\sqrt{15}/4+\varepsilon$ with probability tending to one. This would give a
constant near $0.484$, below $1/2$.

This is a first-moment count for Haar-random flat matrices. It is not a
theorem about `+-1` matrices, and the next section shows it is false for
Paley.

## Measurements

Haar-random balanced flat-spectrum real matrices, with the diagonal removed,
and maxima found by multi-start local search
(`verification/generic_flat.py`):

```text
n      64      128     256     512     1024
m      0.9554  0.9423  0.9344  0.9277  0.9250
```

These entries are lower bounds on the normalized Boolean maximum found by the
search, not certified maxima. Because the parent matrix has trace zero,
removing its diagonal does not change $x^{\mathsf T}Ax$ for a sign vector:
$x^{\mathsf T}\operatorname{diag}(A)x=\operatorname{tr}A=0$. It does destroy
exact spectral flatness, so the displayed normalization refers to the flat
parent model rather than to the operator norm of the zeroed matrix.

Paley conference matrices, exact for `n <= 26` and search lower bounds beyond
(`verification/paley_scan.py`):

```text
n           6      14      18      30      38      42      54      74     102     114
M/ceiling   0.745  0.832   0.889   0.929   0.943   0.959   0.962   0.940  0.978   0.949
M/n^(3/2)   0.340  0.401   0.432   0.456   0.465   0.474   0.476   0.467  0.486   0.472
```

At `n = 102` the Paley alignment is at least `0.978`, above the `0.9682` cap
that Haar-random flat matrices obey. Since these are lower bounds on `M`, that
comparison is safe in the direction it is used.

## The obstruction, stated plainly

A symmetric zero-diagonal sign matrix with a perfectly flat spectrum **is** a
conference matrix. The Paley family tested here is arithmetic and exceeds the
generic cap rather than obeying it, in agreement with the least-nonresidue
alignment theorem recorded in `RESEARCH_CONTINUATION.md`. Thus the quasirandom
heuristic does not apply to Paley, and Paley by itself cannot improve the upper
bound.

Improving `limsup` therefore needs a `+-1` family that provably behaves like a
generic flat matrix, or a different mechanism altogether.

## The optimizers are not the flattest matrices

Writing `rho = ||A||/sqrt(n-1)`, so `rho = 1` means conference
(`verification/opt_spectrum.py`):

```text
optimum        M     M/n^(3/2)   rho      m
n = 10         13    0.411       1.311    0.661
n = 13         20    0.427       1.041    0.853
n = 14         21    0.401       1.000    0.832
```

Order 10 is the informative one. Its optimum inflates the spectral norm by 31
percent, reduces alignment to `0.661`, and beats the conference matrix 13 to
15 by refusing to be flat. The general Gaussian lower bound gives only
$2/(\pi\rho)=0.486\ldots$ for this matrix, so the value `0.661` is not evidence
of a universal $2/\pi$ floor. At orders 13 and 14 the optimum is flat again,
and at 14 the conference matrix is optimal. The extremal object changes
character with $n$, which is one reason the small table does not extrapolate.

## Scope

Every large-$n$ maximum above is a local-search value and therefore a lower
bound on the true maximum, not an exact one. The $\sqrt{15}/4$ cap is an
asymptotic first-moment statement for a random real model, stated here to
explain what the measurements are being compared against. Zeroing the diagonal
moves the operator norm by at most the largest diagonal entry, typically
$O(\sqrt{\log n})$ in this model, which is $o(\sqrt n)$ but not uniformly
$O(1)$. The matrices remain dense real matrices, not signings. None of this
bounds $F(n)$ for any finite $n$.
