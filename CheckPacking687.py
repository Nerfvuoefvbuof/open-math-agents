"""Rational checks for the decimal inequalities of Inverse687.md.

Run with Python 3.9 or later. No packages required. These checks do not
supply effective thresholds for the asymptotic estimates in the paper.
"""
from fractions import Fraction as F
from math import factorial, isqrt


def check(statement):
    if not statement:
        raise ArithmeticError("Inequality failed")


def log_bounds(x, m=60):
    # arctanh series. Bound all remaining denominators below by 2m+1.
    check(x >= 1 and isinstance(x, F))
    z = (x - 1) / (x + 1)
    lower = sum(2 * z ** (2*k+1) / (2*k+1) for k in range(m))
    return lower, lower + 2*z**(2*m+1) / ((2*m+1)*(1-z*z))


def sqrt_bounds(x):
    scale = 10**16
    j = isqrt(x.numerator * scale**2 // x.denominator)
    lower = F(j, scale)
    return lower, lower if lower**2 == x else F(j+1, scale)


def main():
    beta, half = F(8, 25), F(1, 2)
    e_lo = sum(F(1, factorial(k)) for k in range(21))
    e_hi = e_lo + F(22, 21*factorial(21))
    a_lo, a_hi = F(".36787"), F(".36788")
    check(a_lo < 1/e_hi <= 1/e_lo < a_hi)
    # The logarithm's argument increases in a since beta < 1/2.
    ratio = (1-a_hi-beta) / (2*beta*(half-a_hi))
    check(log_bounds(ratio)[1] < F("1.3061"))
    print("Total limiting agreement weight < 1.3061")

    low, high = log_bounds((1-beta)/beta)
    check(F("1.5075") < 2*low < 2*high < F("1.5076"))
    g, v = F(".4568"), F("1.507")
    check(1-beta-half*log_bounds(1/(2*beta))[1] > g)
    check(2*g*v > 1 and v-g*v*v < F(".4696") < F(".47"))
    print("1.5075 < sigma_* < 1.5076, G_beta > 0.4568")
    print("v - 0.4568 v^2 < 0.4696 for v >= 1.507")

    def moments(left, right):
        # Bounds for integral of sqrt(1/2-u) and weighted centroid.
        r, s = half-left, half-right
        r_lo, r_hi = sqrt_bounds(r)
        s_lo, s_hi = sqrt_bounds(s)
        m_lo, m_hi = r*r_lo-s*s_hi, r*r_hi-s*s_lo
        n_lo, n_hi = r**2*r_lo-s**2*s_hi, r**2*r_hi-s**2*s_lo
        check(m_lo > 0 and n_lo > 0)
        return (2*m_lo/3, 2*m_hi/3, half-F(3,5)*n_hi/m_lo,
                half-F(3,5)*n_lo/m_hi)

    def j_lower_squared(lo, hi):
        # f increases in both a and u. Bound the two summands separately.
        check(0 < lo <= hi < 1-a_lo)
        f = (1-a_lo)/(1-a_lo-lo)
        return f*(F(".492")/hi + 2/(1-lo))**2

    cut = F(".41")
    mass1, _, c_lo, c_hi = moments(beta, cut)
    lo, hi = F(".36246"), F(".36247")
    check(mass1 > F(".0329") and lo < c_lo <= c_hi < hi)
    check(j_lower_squared(lo, hi) > F("6.88")**2)
    m_lo, m_hi, c_lo, c_hi = moments(cut, half)
    check(m_lo == m_hi == F(".018") and c_lo == c_hi == F(".446"))
    check(j_lower_squared(c_lo, c_hi) > F("8.68")**2)
    jensen = F(".0329")*F("6.88")+F(".018")*F("8.68")
    check(jensen == F(".382592") > F(".381"))
    print("Jensen lower bound I > 0.382592")
    check(F(".381")**2/F(".47") > F(".3088") > F(".307")+F(2, 10000))
    print("Lower bound > 0.3088 exceeds 0.307 + 2/10000")



def check_bins():
    # The second cutoff is N^(1/4). All arithmetic uses rational bounds.
    beta, half = F(1,4), F(1,2)
    low, high = log_bounds((1-beta)/beta)
    s_lo, s_hi = F("2.197"), F("2.198")
    check(s_lo < 2*low < 2*high < s_hi)
    g = F(".4034")
    check(1-beta-half*log_bounds(1/(2*beta))[1] > g)
    check(2*g*s_lo > 1 and s_lo - g*s_lo*s_lo < F(".250"))
    check(sum(F(1, factorial(k)) for k in range(21)) * F(".368") > 1)
    print("2.197 < new sigma_* < 2.198, new G_beta > 0.4034")

    # Lower Riemann sums from u to 1/2, built in reverse order.
    # At each step use the lower endpoint for increasing factors and
    # the upper endpoint for decreasing factors. Round integrals down.
    k, scale = 10000, 10**15
    partial = {k//2: (F(0), F(0))}
    acc_j = acc_r = 0
    for i in range(k//2-1, k//4-1, -1):
        a, b = F(i,k), F(i+1,k)
        f_a = (1-beta)/(1-beta-a)
        h_a, h_b = 2/(1-a)-s_hi, 2/(1-b)-s_hi
        check(h_b >= h_a > 0)
        check((half-a)*h_b*h_b/f_a < F(".065"))
        dj = sqrt_bounds((half-b)*f_a)[0] * h_a / b / k
        dr = (half-b) * h_a*h_a / b / k
        acc_j += int(dj*scale)
        acc_r += int(dr*scale)
        if i % 10 == 0:
            partial[i] = F(acc_j, scale), F(acc_r, scale)
    for j in range(250, 368):
        left = F(j,1000)
        lower_j, lower_r = partial[10*(j+1)]
        d = log_bounds(1/left)[1]-1
        check(d > 0)
        check(lower_j**2/d + lower_r - F(".065")*d > F(".260"))
    print("All 118 bins passed. Combined limiting lower bound > 0.260")


if __name__ == "__main__":
    main()
    check_bins()
