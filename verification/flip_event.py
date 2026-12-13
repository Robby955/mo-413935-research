"""Rational bounds for a Gaussian flip event and its conditional loss.

The negative branch E has -1.238 <= G <= 0, -4.2 <= W <= -3.1 and
U < p(G) for independent standard normals G,W and independent uniform
U on [-1,1]. P includes the reflected branch. Conditional averages use
only E. The imported U and V arrays denote the profile knots.
"""

from fractions import Fraction as Q
from functools import cache
from math import factorial

from verify_profile import U, V, alternating, c0, c1, require, slopes

W_LO, W_HI = Q("3.1"), Q("4.2")


@cache
def normal(x, density=False):
    """Enclose phi(x) or Phi(x)-1/2 for a nonnegative rational x."""
    x = Q(x)
    require(0 <= x <= W_HI)
    r = x*x/2
    # Alternating tail with term ratio at most r/73 after index 72.
    # Integration from 0 to x supplies the extra factor x/(2i+1).
    lo, hi = alternating(
        lambda i: r**i / (factorial(i) * (1 if density else 2*i+1)), n=72
    )
    require(0 < lo <= hi)
    scale = Q(1, 2) if density else x/2
    return c0*scale*lo, c1*scale*hi


def moments(a, b):
    """Enclose integrals of x^j phi(x) for j = 0, 1, 2 on [a,b]."""
    require(0 <= a < b)
    u, v = normal(a), normal(b)
    p, q = normal(a, True), normal(b, True)
    mass = v[0]-u[1], v[1]-u[0]
    first = p[0]-q[1], p[1]-q[0]
    second = mass[0]+a*p[0]-b*q[1], mass[1]+a*p[1]-b*q[0]
    return mass, first, second


def profile_intervals():
    """Yield left endpoint, mass and first moment of (1-p(x)) phi(x)."""
    start = Q(0)
    require(U[-1] == Q("1.238"))
    for u, v, h in zip(U, V, slopes, strict=True):
        # On this segment 1-p(x) = c-h*x. Split at the knot u exactly.
        c = 1-v+h*u
        require(c > 0 and h > 0)
        while start < u:
            end = min(start+Q(".01"), u)
            s = moments(start, end)
            bounds = [(c*s[j][0]-h*s[j+1][1], c*s[j][1]-h*s[j+1][0])
                      for j in (0, 1)]
            require(all(0 < lo <= hi for lo, hi in bounds))
            yield start, bounds[0], bounds[1]
            start = end


def payoff_upper(x, w):
    # Increasing the mean increases the payoff. Increasing variance amounts
    # to adding independent centered noise, which can only increase it too.
    mean = max(Q(".265")*w-x, Q(0))
    sigma = Q(".78")*Q(".55")
    gap = Q("1.035")-Q(".78")*mean
    require(gap > 0)
    z = gap/sigma
    # E[(sigma Z-gap)_+] = sigma phi(z) - gap (1-Phi(z)).
    return sigma*normal(z, True)[1] - gap*(Q(1, 2)-normal(z)[1])


def event_bounds():
    """Return three endpoint pairs P, g, u, then one upper bound on total loss."""
    w, first, _ = moments(W_LO, W_HI)
    require(0 < w[0] <= w[1] and 0 < first[0] <= first[1])
    u = first[0]/w[1], first[1]/w[0]
    require(W_LO <= u[0] <= u[1] <= W_HI)
    # The positive-part expectation is convex and nondecreasing in w.
    # Its endpoint chord therefore suffices, at the upper mean of -W.
    weight = (u[1]-W_LO)/(W_HI-W_LO)
    mass = [Q(0), Q(0)]
    moment = [Q(0), Q(0)]
    cost = Q(0)
    for x, m, f in profile_intervals():
        for j in (0, 1):
            mass[j] += m[j]
            moment[j] += f[j]
        # Conditional on E, -W and -G are independent. Use each left
        # endpoint x because the loss bound decreases with -G.
        chord = (1-weight)*payoff_upper(x, W_LO) + weight*payoff_upper(x, W_HI)
        require(chord >= 0)
        cost += m[1]*chord
    # At G=-x the probability of U<p(G) is (1-p(x))/2. Reflection removes 1/2.
    probability = mass[0]*w[0], mass[1]*w[1]
    g = moment[0]/mass[1], moment[1]/mass[0]
    return probability, g, u, Q(".035")+cost/mass[0]


def verify():
    probability, g, u, loss = event_bounds()
    scale = 10**12
    for name, (a, b), n in (
        ("P", probability, 220308953),
        ("g", g, 390333812576),
        ("u", u, 3361646210569),
    ):
        require(n <= a*scale <= b*scale <= n+1)
        print(f"{n} <= 10^12 {name} <= {n+1}")
    require(loss <= Q(".056325049406") < Q(".057"))
    print("Total loss <= 0.056325049406 < 0.057")
    return probability, g, u, loss


if __name__ == "__main__":
    verify()
