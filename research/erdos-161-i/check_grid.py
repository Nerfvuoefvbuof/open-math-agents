"""Integer certificate for the six-coordinate grid. Run with python check_grid.py.

For lexicographically ordered x < y < z write f(x,y) for the first
different coordinate. The triple is red if f(x,z) < j = f(x,y) and
x and z agree at j.

R[d,v,q] bounds red triples inside a common prefix with d coordinates
left and v selected words, plus red triples with two of those words
and one of q later words outside that prefix. Only v+q <= 28 is needed.
"""

from math import comb


LIMIT = 28


def extend(previous):
    """Maximize over ordered positive compositions by peeling the first part.

    A child of size a with b words in later children contributes at most
    previous[a,q+b]. A pair between children can only be red with an
    outside word matching its earlier child. Each outside word matches
    at most one child, giving q times the largest product a*b.
    """
    result = {}
    for q in range(LIMIT + 1):
        # plain ignores the outside match bonus. bonus allows it once.
        plain, bonus = [0], [0]
        result[0, q] = 0
        for v in range(1, LIMIT - q + 1):
            options = [
                (a, v-a, previous[a, q+v-a])
                for a in range(1, v+1) if (a, q+v-a) in previous
            ]
            plain.append(max(child + plain[b] for a, b, child in options))
            bonus.append(max(child + max(bonus[b], q*a*b + plain[b])
                             for a, b, child in options))
            result[v, q] = bonus[v]
    return result


def verify(previous, result):
    """Independently track the exact largest a*b for each composition.

    For each possible largest product, retain the largest sum of child
    bounds before adding any bonus. This enumerates all possible first
    parts and all attainable maxima of the tail.
    """
    for q in range(LIMIT + 1):
        profiles = [{0: 0}]
        assert result[0, q] == 0
        for v in range(1, LIMIT - q + 1):
            table = {}
            for b in range(v):
                a = v-b
                if (a, q+b) not in previous:
                    continue
                for old, score in profiles[b].items():
                    key = max(old, a*b)
                    total = score + previous[a, q+b]
                    table[key] = max(table.get(key, -1), total)
            profiles.append(table)
            assert result[v, q] == max(score + q*key for key, score in table.items())
            assert 0 <= result[v, q] <= comb(v, 3) + q*comb(v, 2)


def test():
    # At depth zero only zero or one distinct word is possible.
    previous = {(v, q): 0 for v in (0, 1) for q in range(LIMIT + 1 - v)}
    for d in range(1, 8):
        current = extend(previous)
        verify(previous, current)
        if d == 6:
            print("v  red upper  blue lower  required  margin")
            margins = []
            for v in range(15, LIMIT + 1):
                red = current[v, 0]
                blue = comb(v, 3) - red
                required = max(39*v - 582, 78*v - 1456)
                margins.append(blue - required)
                print(f"{v:2d} {red:10d} {blue:11d} {required:9d} {margins[-1]:7d}")
            assert current[26, 0] == 1992
            assert min(margins) == 34
        previous = current
    # This is only an upper bound on red. A larger bound gives no witness.
    assert previous[26, 0] == 2133
    print("At d=7 the bound gives only", comb(26, 3) - previous[26, 0],
          "blue triples on 26 vertices. The test is inconclusive.")


if __name__ == "__main__":
    test()
