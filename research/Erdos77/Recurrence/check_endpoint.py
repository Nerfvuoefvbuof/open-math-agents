"""Endpoint proof, scalar checks only."""
assert __debug__

from fractions import Fraction as f
from math import factorial
assert 22**800 * 11**400 * 210**37 < 21**800 * 10**400 * 2**398
assert f(23,250)*f(185,184)==f(37,400)
assert 2**10>352
assert f(500,523)+f(1,256)+f(1,2**16)<f(24,25)
print("Endpoint inequalities passed.")
