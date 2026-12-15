"""Exact bounds in the proof of equation (11) in Admissible687.md. Python 3.9+, no packages."""
from fractions import Fraction as F


def require(test):
    if not test:
        raise ArithmeticError("An endpoint check failed")


def bounds(x):
    require(x >= 1)
    z = (x-1)/(x+1)
    lo = 2*sum(z**(2*i+1)/(2*i+1) for i in range(20))
    return lo, lo + 2*z**41/(41*(1-z*z))


a, r, h = F(53,250), F(237,500), F(19,159)
T = (1-a)/a
require(T == 3+6*h)
c_lo = bounds((1-a)*(1-r)/(a*r))[0] - bounds(r/a)[1]/(2*r) - 1/r + 2
require(c_lo > F(".45854"))
print("C0 > 0.45854")

limits = [F(val) for val in
          (".00104", ".00458", ".01141", ".02249", ".03910", ".06305")]
w_hi = F(0)
for j, bound in enumerate(limits, 1):
    t = 3+j*h
    mid = t-h/2
    w_hi += h * 2 * bounds(mid-2)[1]/(mid-1)
    K = (a/(1-a*t) - 1/t)/2
    require(0 < K*w_hi < bound)
    print(f"Endpoint {j} passed")
integral = h*(sum(limits)-limits[-1]/2)
require(integral < F(".01317"))
require(c_lo-integral > F(".4453"))
require(bounds(F(1000,641))[1] < F(".44473") < F(".4453"))
print("Integral < 0.01317. The lower bound in (11) exceeds 0.4453.")
print("Conditional exponent 1 + exp(-0.4453) < 1.641.")
