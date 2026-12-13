"""Exact rational certificate for the centered Bernoulli construction.

Use P(x) = 2 Phi(x) - 1, d(x) = 2 phi(x), m(x) = clip(x/u,-1,1).
Here F, U, G and r0 correspond to K, V, G_0 and c in the note.
Let F be the residual covariance and G(z) the probability of both |X|,|Y|
being at most u for a standard normal pair of correlation 1-z^2. Then
    U(z) = z F'(1-z^2) = H(z) - z G(z)/u^2,
    H(z) = P(u sqrt(2/(2-z^2))) / (u sqrt(pi)).
This script bounds the analytic formula, without approximating a finite matrix.
All decisions use fractions. The last printout uses decimal truncation.
"""

from fractions import Fraction as Q
from math import comb, factorial, isqrt


def require(ok):
    if not ok:
        raise ArithmeticError("certificate inequality failed")


scale = 10**14
eps = Q(1, scale)


def down(x):
    return Q((scale*x)//1, scale)


def root(x):
    return Q(isqrt((scale**2*x)//1), scale)


def alternating(term, n=12):
    # Decreasing positive terms. End on + at even index n.
    upper = sum((-1)**k * term(k) for k in range(n+1))
    return down(upper-term(n+1)), down(upper)+eps


def atan_inv(b):
    return alternating(lambda k: Q(1, (2*k+1)*b**(2*k+1)))


def exponential(x):
    require(0 <= x <= 1)
    return alternating(lambda k: x**k/factorial(k))


# Machin's identity and the integrated exponential series.
a0, a1 = atan_inv(5)
b0, b1 = atan_inv(239)
pi0, pi1 = 16*a0-4*b1, 16*a1-4*b0
u, zmax = Q('1.313'), Q('.40163')
v = u*u
x = v/2
c0, c1 = root(2/pi1), root(2/pi0)+eps
require(3 < pi0 < pi1 < 4 and x < 1)
w0, w1 = alternating(lambda k: x**k/((2*k+1)*factorial(k)))
p0, p1 = c0*u*w0, c1*u*w1
variance = (1-1/v)*p0 + c0*exponential(x)[0]/u  # lower bound on F(1)


def density_bounds(z):
    # A(z) = 2 exp(-v/(2-z^2))/(pi sqrt(2-z^2)).
    y = 2-z*z
    e0, e1 = exponential(v/y)
    return down(2*e0/(pi1*(root(y)+eps))), down(2*e1/(pi0*root(y)))+eps


# Differentiation gives H' = z A/(2-z^2), G' = -A + R, with
# R = 2 exp(-v/z^2)/(pi sqrt(2-z^2)) in [0, tiny] (R(0)=0).
tiny = Q('.00002')
exp_lower = sum((v/zmax**2)**k/factorial(k) for k in range(26))
require(2/(pi0*root(2-zmax**2)*exp_lower) < tiny)
# A decreases since 2v>2. Consequently G >= p0 - zmax A(0).
# U' <= zmax A(0) (1/(2-zmax^2)+1/v) - (p0-zmax A(0))/v < 0.
Aleft = density_bounds(0)[1]
require(zmax*Aleft*(1/(2-zmax**2)+1/v) < (p0-zmax*Aleft)/v)

g0, g1 = p0, p1
h0, h1 = p0/(u*(root(pi1)+eps)), p1/(u*root(pi0))
U_upper = h1
n = 4096
step = zmax/n
tail = Q(0)
F_lower = variance
for j in range(n):
    l, r = j*step, (j+1)*step
    # Subtract upper rectangles for 2 integral U, using U at l.
    F_lower -= 2*step*U_upper
    Aright, next_upper = density_bounds(r)
    g0 -= step*Aleft
    g1 += step*(tiny-Aright)
    h0 += down((r*r-l*l)*Aright/(2*(2-l*l)))
    h1 += down((r*r-l*l)*Aleft/(2*(2-r*r)))+eps
    Aleft = next_upper
    U_lower, U_upper = h0-r*g1/v, h1-r*g0/v
    # Integrate 2 sqrt(z U(z)) using U >= U_lower on [l,r].
    weight = r*root(r) - l*(root(l)+eps)
    require(weight > 0 and U_lower > 0)
    tail += Q(4, 3)*weight*root(U_lower)

r0 = 1-zmax**2
# F is convex. The tangent at r0 has positive intercept,
# so F(r)/r > F(r0)/r0 for 0 < r < r0.
require(F_lower > r0*U_upper/zmax)
b = root(r0*F_lower) + tail
score = p0*b/u
require(score > Q('.4550648'))
print(f'Fprime(r0) <= 0.{(U_upper/zmax * 10**10)//1 + 1:010d}')
for label, bound in [('F(r0)', F_lower),
                     ('tail', tail), ('b', b), ('score', score)]:
    print(f'{label} >= 0.{(bound * 10**10)//1:010d}')

# Upper bound for the entire centered Gaussian test class.
w = Q(6, 5)
t = w*w/2
P_upper = c1*w*alternating(lambda k: t**k / ((2*k+1)*factorial(k)))[1]
d_upper = c1*exponential(t)[1]
require(((w+1/w)*P_upper+d_upper-w)/2 < Q('.377'))
require((Q('.977')*2/3)**3 < w*Q('.480')**2)
print('Centered Gaussian test ceiling < 0.480')


# Arithmetic in Appendix A. Compare entropy powers after clearing
# denominators, so no logarithms or floating-point values are needed.
def entropy_power(p):
    d = 1000
    j = int(d*p)
    require(0 < j < d and j == d*p)
    return Q(d**d, j**j * (d-j)**(d-j))


require(2/pi1 > Q('.7978')**2)
require(entropy_power(Q('.002')) > 2**20)
require(Q('.996')*Q('.7978') > Q('.790'))
require(((root(Q('1.2')**3)+eps)-1)/Q('.4') < Q('.787'))
for lo, hi, p, q in [(Q('.2'), Q('.5'), Q('.06'), Q('.18')),
                     (Q('.5'), Q(1), Q('.09'), Q('.135'))]:
    require(entropy_power(p)*entropy_power(q) > 2**1007)
    coeff = Q('.7978')*(1-2*q)
    require(Q(3, 2)*(1-root(Q(1, 2))) < coeff)
    for t in lo, hi:
        gap = ((1-2*p)**2 + root(t**3) - root((1+t)**3)-eps)/2 + coeff*root(t)
        require(gap > Q('.004')*t)
print('Appendix A entropy and energy inequalities passed')


# Appendix B. All eight series terms for arcsin are positive.
c = Q('.64')
x = 1/(1+c*c)
angle = sum(Q(comb(2*i, i), 4**i*(2*i+1))*x**(2*i+1) for i in range(8))
b = root(2*x/pi1)
rho = root(2*angle/pi1)
require(b > Q('.672') and b*c*rho > Q('.3047'))
require((root(Q('1.26')**3)+eps-1)/Q('.52') < Q('.7978')-Q('.0005'))
require(Q(3, 2)*(1-root(Q(1, 2))) < Q('.672'))
for t in Q('.26'), Q(1):
    lhs = Q('.4550648')*root(t**3) + Q('.672')*root(t) + Q('.3047')
    rhs = (root((1+t)**3)+eps)/2 + Q('.0005')*t
    require(lhs > rhs)
print('Appendix B orientation and endpoint inequalities passed')
