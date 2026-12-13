"""Exact frame tests and rate bounds for the paired-coordinate argument."""

from fractions import Fraction as Q
from math import gcd

from verify_frame import check, construct, multiply
from verify_matches import exp_lower


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def functional(*indices):
    return [int(i in indices) - int(-i in indices and i != 0) for i in range(32)]


def directions(rectangles):
    supports = [(2, 6), (11, 29), (21, 26), (0, 5, 10, 15), (22, 25),
                (3, 12), (7, 8, 17, 30), (4, 18), (5, 10)]
    anchors = [3, 0, 1, 3, 1, 1, 0, 0, 1]
    result = []
    for support, j in zip(supports, anchors, strict=True):
        u = [row[j] if i in support else 0 for i, row in enumerate(rectangles)]
        v = [dot(col, u)//len(support) for col in zip(*rectangles)]
        check(dot(u, u) == len(support) and dot(v, v)*len(support) == 32,
              'wrong support size')
        result.extend([u, v])
    for i in range(32):
        for j in range(32):
            check(sum(u[i]*v[j] for u, v in zip(result[::2], result[1::2]))
                  == rectangles[i][j], 'rectangle decomposition')
    for i, u in enumerate(result):
        check(all(dot(u, v) == 0 for v in result[:i]), 'orthogonality')
    return result


def grid(f, frame):
    p = multiply([f], frame)[0]
    q = multiply([p], frame)[0]
    b, c = gcd(*p), gcd(*q)
    check(b == 1 and c >= 2, 'projection spacing')
    k, width = sum(map(abs, p))//b, sum(map(abs, q))//c
    return (Q(512*(2*k+1)**2, c*c), Q(16*(2*width+1)**2, b*b), Q(dot(p, p), 32))


def verify_projections():
    frame, rectangles = construct()
    vectors = directions(rectangles)
    covered = set()
    for indices in [(2,), (4,), (5,), (11,), (17, 21), (3, 9, 22, 28), (0, -5)]:
        f = functional(*indices)
        a2, b2, norm2 = grid(f, frame)
        check(norm2 <= 1, 'projection norm')
        if indices == (17, 21):
            check(dot(f, multiply([f], frame)[0]) == 0, 'Bessel orthogonality')
            check((a2, b2, norm2) == (6498, 1296, 1), 'Bessel weights')
        else:
            check((a2+b2)*norm2 < 82**2, 'single projection')
        covered.update(i for i, u in enumerate(vectors) if abs(dot(f, u)) == 1)
    check(set(range(18)) - covered == {1, 7}, 'directions left for averaging')
    f = functional(-2, 1, 5, -7, 9)
    f[0] = -1
    p = multiply([f], frame)[0]
    a2, _, norm2 = grid(f, frame)
    check(norm2 == Q(6, 32) and a2*norm2 == 4056, 'exceptional test')
    for j, r, b in [(1, Q(0), 4700), (7, Q(2, 3), 3000)]:
        support = [i for i, x in enumerate(vectors[j]) if x]
        check(abs(dot(f, vectors[j])) == 1, 'exceptional dot')
        check(sum(p[i]**2 for i in support) == r*dot(p, p), 'overlap')
        rows = [grid(functional(i), frame) for i in support]
        check(all(row[2] <= 1 for row in rows), 'row norm')
        check(sum(1/row[1] for row in rows) > Q(1, b), 'reciprocal square sum')
        check(4056*(r/(82**2-b) + (1-r)/82**2) < 1, 'weighted Cauchy')
    print('All 18 directions covered in both orientations.')


def upper_log(x: Q) -> Q:
    """Upper bound on log(x) for x >= 1 by a Taylor lower bound on exp."""
    check(x >= 1 and exp_lower(Q(32)) > x, 'logarithm range')
    lo, hi = Q(0), Q(32)
    for _ in range(26):
        mid = (lo + hi)/2
        if exp_lower(mid) > x:
            hi = mid
        else:
            lo = mid
    return hi


def psi(x: Q) -> Q:
    # pi < 22/7, and the negative exponential uses a lower bound on e^2.
    log_tail = upper_log(max(Q(1), 2/(exp_lower(Q(2))*x)))
    return (2*x*upper_log(1+1/(4*x)) + upper_log(1+4*x)/2
            + x*(Q(22, 7)**2/6 + log_tail**2/2))


def verify_rates():
    rho2 = Q(1, 2**18)
    check(rho2*3**2 < Q(1, 100)**2, 'energy transfer')
    check(Q(89, 800) > Q(1, 10) and Q(101, 200) < Q(9, 10), 'partner')
    check(Q(9, 10)**18 > Q(1, 10), 'zero column')
    check(psi(82**2*rho2)/2 < Q(143, 1000), 'paired projection')
    check(9*psi(50*rho2/18) < Q(8, 1000), 'nine pairs')
    # log Theta(lambda) <= 2/(exp(lambda)-1), using j^2 >= j.
    decode = (8*128*rho2 + 2/(exp_lower(Q(8))-1)
              + 13*rho2/2 + 18/(exp_lower(Q(13))-1))
    check(decode < Q(6, 1000), 'decoding')
    check(Q(143+8+6, 1000) < Q(16, 100), 'total')
    check(rho2/128 == Q(1, 2**25), 'gap')
    print('Rates below 0.143, 0.008 and 0.006. Sum below 0.16. Gap 2^(-25).')


if __name__ == '__main__':
    verify_projections()
    verify_rates()
