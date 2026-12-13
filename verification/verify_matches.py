"""Finite checks for Counting close matches in quadratic sign discrepancy.

All comparisons use integers or rational numbers. This checks the grids and
numerical margins. The entropy and probability arguments are in the paper.
"""
from fractions import Fraction as Q

from verify_frame import check, construct, multiply


def exp_lower(x: Q, terms: int = 50) -> Q:
    """Lower bound on exp(x) for x >= 0 by the positive Taylor terms."""
    check(x >= 0, 'negative Taylor argument')
    total = term = Q(1)
    for j in range(1, terms + 1):
        term *= x / j
        total += term
    return total


def coding_cost(p: Q, alphabet: int, log_cap: int) -> Q:
    """Use h(p) + p log(alphabet) <= p (1 + log(alphabet / p))."""
    check(0 < p < Q(1, 2), 'invalid error probability')
    check(alphabet / p < exp_lower(Q(log_cap)), 'log bound too small')
    return p * (1 + log_cap)


def verify() -> None:
    frame, _ = construct()
    for row in frame:
        check(sum(map(abs, row)) <= 22 and sum(row) % 2 == 0, 'P grid')
    for row in multiply(frame, frame):
        check(sum(map(abs, row)) <= 80 and sum(row) % 4 == 0
              and all(x % 2 == 0 for x in row), 'P squared grid')
    print('Grid bounds verified for all 32 rows of P and its square.')

    # The Gaussian tail estimate uses sqrt(2 pi) > 5/2.
    tail = Q(6, 10**7)
    check(2 / (5 * Q(5, 2) * exp_lower(Q(25, 2))) < tail, 'Gaussian tail')
    check(coding_cost(tail, 10**5, 30) < Q(2, 10**5), 'input decoding')
    rho = Q(43, 10**9)
    m = 64
    slope = 902000
    w_count, z_count = 40 * m + 1, 22 * m + 1
    check((z_count * 80)**2 * m < slope**2, 'forward slope')
    check((w_count * 10)**2 * 8 * m < slope**2, 'reverse slope')
    check(4 * 64**2 * rho**2 < Q(1, 10**9), 'Walsh rounding')
    check(coding_cost(Q(1, 10**9), w_count, 30) < Q(1, 10000), 'Walsh decoding')
    check(Q(1, 10000) + 100*rho + coding_cost(4*rho**2, 5, 40)
          < Q(1, 5000), 'paired words')
    print('Gaussian, alphabet, and rounding estimates passed.')

    # If all zero masses exceed 9/10, all-zero columns have mass > 1/10.
    check(Q(9, 10)**18 > Q(1, 10), 'zero column')
    check(Q(89, 100) / 8 > Q(1, 10) and Q(101, 100) / 2 < Q(9, 10),
          'partner energies')
    check(exp_lower(Q(59, 1000) * m) > 41, 'diagonal encoding')
    rate = Q(59, 1000) + Q(1, 1000) + slope * (rho + Q(1, 10**9)) + Q(9, 5000)
    # -log(1-x) > x+x^2/2 for 0 < x < 1.
    check(rate < Q(103, 1000) < Q(1, 10) + Q(1, 200), 'union bound')
    check(rho**2 / 128 > Q(1, 2**56), 'asymptotic gap')
    print(f'Rate < {rate} < 103/1000 < -log(9/10).')
    print(f'Gap certificate {rho**2 / 128} > 1/2^56.')


if __name__ == '__main__':
    verify()
