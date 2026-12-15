"""Certified examples of the odd-length test in PrimeWalk.Exact.exact_value.

Run with Python 3.9 or newer. All rounding is outward, using integer arithmetic.
The script evaluates the periodic walk, not the slower pattern expansion.
"""

from fractions import Fraction as F
from math import factorial, gcd, isqrt, prod

UNIT = 1 << 64


def atan_sum(q, terms):
    """Alternating series for atan(1/q), stopped after the specified terms."""
    return sum(F((-1)**j, (2*j + 1) * q**(2*j + 1)) for j in range(terms))


# Machin's identity. Even term counts underestimate atan, odd counts overestimate.
PI_LO = 16 * atan_sum(5, 12) - 4 * atan_sum(239, 5)
PI_HI = 16 * atan_sum(5, 13) - 4 * atan_sum(239, 6)


def cos_sum(z, terms):
    return sum((-1)**j * z**(2*j) / factorial(2*j) for j in range(terms))


def cosine_bounds(m):
    """Integer bounds for UNIT * cos(pi/(m+1)), valid for m >= 3."""
    # On [0, 1] cosine decreases and the alternating Taylor terms decrease.
    lo = UNIT * cos_sum(PI_HI / (m + 1), 10)
    hi = UNIT * cos_sum(PI_LO / (m + 1), 11)
    return lo.numerator // lo.denominator, -(-hi.numerator // hi.denominator)


def ratio_bound(x, m, upper):
    """Enclose signal/threshold on the requested side at the prescribed time."""
    if x < 2 or m < 3 or m % 2 == 0:
        raise ValueError("The test requires x >= 2 and odd m >= 3.")
    period = prod(p for p in range(2, x + 1)
                  if all(p % d for d in range(2, isqrt(p) + 1)))
    steps = (m + 1)**3 * (4*x + 4)
    q_lo, q_hi = cosine_bounds(m)
    q = q_lo if upper else q_hi

    # Shift the Lean index a to the physical site a+t modulo the period.
    # Entries bound UNIT * survival(t, site) / cos(pi/(m+1))**t.
    # Each update has positive coefficients, so dividing by q_lo and rounding
    # up preserves an upper bound. The opposite choices preserve a lower bound.
    # Reflection i -> -i permits storage of just the sites 0 through period/2.
    divisors = [q * (8 if gcd(i, period) == 1 else 2)
                for i in range(period // 2 + 1)]
    adjustments = [d - 1 if upper else 0 for d in divisors]
    v = [UNIT] * len(divisors)
    for _ in range(steps):
        padded = [v[1]] + v + [v[-2]]
        v = [((a + b) * UNIT + adj) // d
             for a, b, adj, d in zip(padded, padded[2:], adjustments, divisors)]
    return F(2 * sum(v) - v[0] - v[-1], UNIT)


def certify(x, candidate):
    lower = ratio_bound(x, candidate, upper=False)
    upper = ratio_bound(x, candidate + 2, upper=True)
    if not lower > F(3, 4) >= upper:
        raise ArithmeticError("The enclosures did not certify this candidate.")
    # Both denominators are powers of two, so bit lengths give exact bounds.
    lo = lower.numerator.bit_length() - lower.denominator.bit_length()
    hi = upper.numerator.bit_length() - upper.denominator.bit_length() + 1
    print(f"Y({x}) = {candidate} certified")
    print(f"  m={candidate:2}: signal/threshold >= 2^({lo})" if lo >= 0
          else f"  m={candidate:2}: signal/threshold >= {lower}")
    print(f"  m={candidate + 2:2}: signal/threshold < 2^({hi})" if hi < 0
          else f"  m={candidate + 2:2}: signal/threshold <= {upper}")


if __name__ == "__main__":
    for example in [(3, 3), (5, 5), (7, 9)]:
        certify(*example)
