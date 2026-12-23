"""Exact checks for Extensions.md and PairBarrier.md. Python 3.9+."""
from fractions import Fraction
from itertools import combinations
from math import comb, prod
from pathlib import Path
import re


def cost(r, v, u):
    z = v - u
    w = [(z+i)//r for i in range(r)]
    if not 1 <= min(w) <= max(w) <= 3:
        return None
    assert sum(w) == z and prod(w) <= 3**7
    fixed = sum((v-j)*comb(j, 2) for j in w)
    fixed += comb(u, 3) + (z-max(w))*comb(u, 2)
    def mean(k):
        return Fraction(sum(prod(x) for x in combinations(w,k)), comb(r,k))
    return fixed, mean(3), mean(2)


def best(r, d):
    result = []
    for v, limit in [(22,440), (23,512)]:
        for u in range(2,6):
            terms = cost(r, v, u)
            if terms is None:
                continue
            fixed, a, b = terms
            cap = (limit-fixed-u*b*d)/a
            top = (cap.numerator-1)//cap.denominator
            assert fixed+a*top+u*b*d < limit <= fixed+a*(top+1)+u*b*d
            result.append((top,v,u))
    return max(result, key=lambda x:x[0])


base = Path(__file__).resolve().parent
lean = (base/'Erdos161Extension.lean').read_text(encoding='utf-8-sig')
table = (base/'Extensions.md').read_text(encoding='utf-8-sig')
rows = [tuple(map(int,m)) for m in re.findall(
    r'\((\d+), (\d+), (\d+), (\d+), (\d+)\)',lean)]
expected = []
for r in range(6,22):
    cells = []
    for d in (0,1,2,4):
        b,v,u = best(r,d)
        cells.append(str(b) if b>=0 else '—')
        if b>=0:
            expected.append((r,d,b,v,u))
    line = '| '+str(r)+' | '+' | '.join(cells)+' |'
    assert line in table.splitlines(),line
assert rows == expected and len(rows)==61
assert best(18,21)[0] >= 249
assert 6*19*3 + 4 + 18*6 - 5*3 == 439
assert 6*19*3 + 4 + 18*6 - 8*3 == 430
assert 6*(19*3+1) + 18*6 + 1 + 54 - 6*3*4 == 439
print('All 61 profile certificates match Lean and the written table.')
for v,blue in [(22,441),(23,511)]:
    assert sum(comb(j,2)-j*j//3 for j in range(v)) == blue
assert 2*8*7+7*7 == 161
assert 2+Fraction(20,70) == Fraction(160,70)
assert (3+Fraction(1,70))/(1+Fraction(1,70)) == Fraction(211,71)
print('Special copying counts, Turan sums, and thinning powers checked.')
