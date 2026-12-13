"""Rational bounds for the bridge coordinate in the terminal-flip paper.

The existing profile certificate supplies the quadrature and kernel estimates.
The only new integral uses monotone lower and upper sums in r.
"""
from fractions import Fraction as Q

from flip_event import payoff_upper, verify as verify_event
from verify_profile import (
    G0, H0, U, V, deriv, down, eps, k0, k1, q0, q1, require, root, z0,
)


def bridge(n=4096):
    require(n == 4096)
    error = (10001 + 10**5 + n) * eps + Q(60000000, 2880 * n**4)
    H, G = down(H0), down(G0)
    dH, dG = deriv(Q(0))
    first_lo = first_hi = tail_lo = tail_hi = Q(0)
    inv_lo = inv_hi = prev_z = prev_w = Q(0)
    for i in range(n + 1):
        t = Q(i, n)
        z = z0 * t**2
        if i:
            hm, gm = deriv(Q(2*i - 1, 2*n))
            hn, gn = deriv(t)
            H += down((dH + 4*hm + hn) / (6*n))
            G += down((dG + 4*gm + gn) / (6*n))
            dH, dG = hn, gn
        lo = H - error - z * (G + error)
        hi = H + error - z * (G - error)
        require(lo - Q(8, n) > Q(".1") and hi + Q(8, n) < 4)
        factor = 1 if i in (0, n) else (4 if i % 2 else 2)
        first_lo += factor * t * lo
        first_hi += factor * t * hi
        tail_lo += factor * t**2 * root(lo)
        tail_hi += factor * t**2 * (root(hi) + eps)
        # r decreases, so w=1/sqrt(K'(r)) increases with t.
        step = z**2 - prev_z**2
        inv_lo += step * prev_w
        inv_hi += step * (root(z / lo) + eps)
        prev_z, prev_w = z, root(z / hi)

    first_err = Q(300000, 180*n**4)
    tail_err = Q(40000000, 180*n**4)
    c = 1 - z0**2
    kc_lo = k0 - 4*z0 * (first_hi/(3*n) + first_err)
    kc_hi = k1 - 4*z0 * (first_lo/(3*n) - first_err)
    require(kc_lo > c * hi / z0 and lo/z0 > Q(".676")**2)
    b_lo = root(c*kc_lo) + 4*z0 * root(z0) * (tail_lo/(3*n) - tail_err)
    b_hi = root(c*kc_hi) + eps + 4*z0 * (root(z0)+eps) * (tail_hi/(3*n) + tail_err)
    require(Q(".7368") < b_lo <= b_hi < Q(".737"))
    require(Q(".232")**2 < k0-b_hi**2 <= k1-b_lo**2 < Q(".233")**2)
    require(Q(".61765") < q0 <= q1 < Q(".61766"))
    require(q0*b_lo > Q(".455104621988"))
    w_lo, w_hi = root(c/kc_hi), root(c/kc_lo)+eps
    jump_hi = root(z0/lo) + eps - w_lo
    require(0 < w_lo <= w_hi < Q("1.474") and 0 < jump_hi < Q(".0043"))
    require(kc_hi < c * b_lo**2)
    inv_lo += c*w_lo
    inv_hi += c*w_hi
    require(Q("1.408") < inv_lo <= inv_hi < Q("1.410"))
    print("Bridge integral, b, conditional variance, jump and base score passed")
    for name, lower, upper in [
        ("I", inv_lo, inv_hi), ("b", b_lo, b_hi),
        ("sigma", root(k0-b_hi**2), root(k1-b_lo**2)+eps),
    ]:
        scale = 10**9
        print(f"{(lower*scale)//1} <= 10^9 {name} <= {-((-upper*scale)//1)}")


    require(Q(".736829") < b_lo <= b_hi < Q(".73683"))
    require(Q(".23222")**2 < k0-b_hi**2 <= k1-b_lo**2 < Q(".23223")**2)
    require(Q("1.40847") < inv_lo <= inv_hi < Q("1.40856"))
    require(root(z0/lo) + eps < Q("1.4777"))
    require(Q(".61765") < q0 <= q1 < Q(".617653"))
    require(root(kc_hi/c)+eps < Q(".679"))
    require(Q("1.238") == U[-1] and Q(".78")*U[-1] <= 1)
    require(all(abs(v-Q(".78")*x) <= Q(".035") for x,v in zip(U,V,strict=True)))
    require((Q(".73683")-Q(".676"))/Q(".23222") < Q(".265"))
    require(1-c**2 < Q(".55")**2)


def final_bounds():
    # Use rounded endpoints to expose the arithmetic in the manuscript.
    (p0, p1), (g0, g1), (u0, u1), loss = verify_event()
    require(Q(".0002203") <= p0 <= p1 <= Q(".00022031"))
    require(Q(".390333") < g0 <= g1 < Q(".39034"))
    require(Q("3.36164") < u0 <= u1 < Q("3.36165"))
    require(payoff_upper(Q(0), Q(0)) < Q(".0012"))
    require(loss-Q(".035") < Q(".022"))
    g, u = Q(".39034"), Q("3.36164")
    # The conditional mean at the jump is nonnegative.
    require((Q(".736829")-Q(".679"))*u > g*Q(".23223"))
    z_upper = (Q(".73683")*Q("1.40856")-1)/Q(".23222") + Q(".0043")*Q(".265")
    require(z_upper < Q(".1643"))
    linear = (Q(".736829")*Q("1.40847")-1)*u/Q(".23223") - Q("1.40856")*g
    D = (Q("1.0362")*Q("1.4777") + Q(".022")*Q(".1643")/Q(".265")
         + Q(".0043")/2 - Q(".78")*linear)
    require(D < Q("1.550"))
    h = Q(".736829")*Q(".390333") + Q(".23222")*u
    require(h >= Q("1.0682"))
    slope = g-Q(".736829")*u/Q(".23223")
    require(slope < 0)
    require(Q(".617653")+2*Q(".0002203")*slope < Q(".61314"))
    require(Q(".61765")-2*Q(".00022031")*Q(".73683")*Q("3.36165")/Q(".23222") > 0)
    require(4*Q(".00022031")*Q("3.36165")/Q(".23222") < Q(".01277"))
    result = Q(".455104621988") + 2*Q(".0002203")*(
        Q("1.0682") - Q(".61314")*Q("1.550") - Q(".01277"))
    require(result == Q(".4551509127458") > Q(".45515"))
    print("D < 1.550, coefficient in (0, 0.61314), penalty < 0.01277")
    print("Terminal score lower endpoint 0.4551509127458")


if __name__ == "__main__":
    bridge()
    final_bounds()
