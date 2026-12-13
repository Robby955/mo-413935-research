"""Rational certificate for the four-slope centered Bernoulli test.

All inequalities below use fractions and integer arithmetic. The accompanying
proof derives the two kernel derivatives and the uniform Simpson error bounds.
"""

from fractions import Fraction as Q
from math import factorial, isqrt


def require(ok):
    if not ok:
        raise ArithmeticError("failed certificate check")


S = 10**18
eps = Q(1, S)


def down(x):
    return Q((x * S) // 1, S)


def root(x):
    return Q(isqrt((x * S * S) // 1), S)


def exponential(x):
    # Absolute error <= 2000/S, see the Horner argument in the note.
    require(x >= 0)
    if x >= 64:
        return Q(0)
    y = (x * S) // 64
    z = S
    for k in range(20, 0, -1):
        z = S - (z * y) // (k * S)
    for _ in range(6):
        z = z * z // S
    return Q(z, S)


def alternating(term, n=20):
    require(n % 2 == 0)
    upper = sum((-1) ** i * term(i) for i in range(n + 1))
    return down(upper - term(n + 1)), down(upper) + eps


def atan_inv(a):
    return alternating(lambda i: Q(1, (2 * i + 1) * a ** (2 * i + 1)))


a, b = atan_inv(5)
c, d = atan_inv(239)
pi0, pi1 = 16 * a - 4 * d, 16 * b - 4 * c
require(3 < pi0 < pi1 < 4 and pi1 - pi0 <= 50 * eps)
require(factorial(21) > S and 2**64 > S)

U = list(map(Q, [".727", "1.012", "1.168", "1.238"]))
V = list(map(Q, [".543", ".765", ".905", "1"]))
z0 = Q(".403")
require(0 < z0 < Q(".41") and V[-1] == 1)
require(all(u > p and v > w for u, p, v, w in zip(U, [0] + U, V, [0] + V)))
slopes = [(v - w) / (u - p) for u, p, v, w in zip(U, [0] + U, V, [0] + V)]
g = [a - b for a, b in zip(slopes, slopes[1:] + [0])]
require(sum(map(abs, g)) <= 2 and U[-1] <= Q("1.25"))
require(sum(a * u for a, u in zip(g, U)) == 1)
pairs = []
for i, u in enumerate(U):
    for j, v in enumerate(U[: i + 1]):
        a = ((u + v) / 2) ** 2
        b = ((u - v) / 2) ** 2
        require(a >= Q(".001") and (b == 0 or b >= Q(".001")))
        pairs.append((a, b, g[i] * g[j] * (1 if i == j else 2)))

# Enclose the Gaussian interval mass P(u) and density doubled d(u).
c0, c1 = root(2 / pi1), root(2 / pi0) + eps
P = [(Q(0), Q(0))]
D = [(c0, c1)]
for u in U:
    r = u * u / 2
    require(0 < r < 1)
    lo, hi = alternating(lambda i: r**i / (factorial(i) * (2 * i + 1)))
    P.append((c0 * u * lo, c1 * u * hi))
    lo, hi = alternating(lambda i: r**i / factorial(i))
    D.append((c0 * lo, c1 * hi))


def term(a, r):
    return a * r[0 if a >= 0 else 1]


def initial(s):
    # s = 1 for a lower endpoint, -1 for an upper endpoint.
    a = 0
    q = k = G = 0
    for i, (u, v, h) in enumerate(zip(U, V, slopes), start=1):
        b = v - h * u
        q += term(s * g[i - 1], P[i])
        G += term(s * h * h, P[i]) + term(-s * h * h, P[i - 1])
        k += term(s * (1 - h * h - b * b), P[i]) + term(
            -s * (1 - h * h - b * b), P[i - 1]
        )
        k += term(s * (h * h * u + 2 * b * h), D[i]) + term(
            -s * (h * h * a + 2 * b * h), D[i - 1]
        )
        a = u
    return s * q, s * k, s * G


q0, k0, G0 = initial(1)
q1, k1, G1 = initial(-1)
require(0 < q0 <= q1 < 1 and 0 < G0 <= G1 < 1)
H0 = q0 / (root(pi1) + eps)
H1 = q1 / root(pi0)
require(H1 - H0 < 10**4 * eps and G1 - G0 < 10**4 * eps)


def deriv(t):
    z = z0 * t * t
    y = 2 - z * z
    s = root(y)
    a = sum(c * u * exponential(u * u / y) for c, u in zip(g, U))
    H = 4 * z0 * z0 * t**3 * a / (pi0 * y * s)

    def kernel(p, q):
        return exponential(p / y + q / (z * z))

    if t == 0:
        return Q(0), Q(0)
    b = sum(c * (kernel(p, q) - kernel(q, p)) for p, q, c in pairs)
    G = -4 * z0 * t * b / (pi0 * s)
    return down(H), down(G)


def verify(n):
    require(n > 0 and n % 2 == 0)
    H = down(H0)
    G = down(G0)
    # Inner Simpson rules on intervals of length 1/n. Both H and G.
    error = (10001 + 10**5 + n) * eps + Q(60000000, 2880 * n**4)
    He, Ge = deriv(Q(0))
    first_integral = tail_integral = 0
    for i in range(n + 1):
        t = Q(i, n)
        if i:
            Hm, Gm = deriv(Q(2 * i - 1, 2 * n))
            Hn, Gn = deriv(t)
            H += down((He + 4 * Hm + Hn) / (6 * n))
            G += down((Ge + 4 * Gm + Gn) / (6 * n))
            He, Ge = Hn, Gn
        lo = H - error - z0 * t * t * (G + error)
        hi = H + error - z0 * t * t * (G - error)
        require(lo - 8 * Q(1, n) > Q(".1") and hi + 8 * Q(1, n) < 4)
        weight = 1 if i in (0, n) else (4 if i % 2 else 2)
        first_integral += weight * t * hi
        tail_integral += weight * t * t * root(lo)
    # Outer Simpson rules on intervals of length 2/n.
    first_integral = first_integral / (3 * n) + Q(300000, 180 * n**4)
    tail_integral = tail_integral / (3 * n) - Q(40000000, 180 * n**4)
    c = 1 - z0**2
    K = k0 - 4 * z0 * first_integral
    tail = 4 * z0 * root(z0) * tail_integral
    margin = K - c * hi / z0
    require(margin > 0 and K > 0 and tail_integral > 0)
    score = q0 * (root(c * K) + tail)
    for name, value in [
        ("q", q0),
        ("K(1)", k0),
        ("K(c)", K),
        ("margin", margin),
        ("tail", tail),
        ("score", score),
    ]:
        require(0 < value < 1)
        print(f"{name} >= 0.{(10**12 * value) // 1:012d}")
    return score


if __name__ == "__main__":
    require(verify(4096) > Q(".4551046"))
