"""Exact integer certificate for the two one-target inequalities in OneTarget.md."""

from math import comb


def lower_bounds(u, limit):
    """Bounds for loads v = 0, ..., limit with u entries in the successor."""
    cost = [0]
    for v in range(1, limit + 1):
        cost.append(min(
            3 * comb(r, 3) // 10
            + u * comb(r, 2)
            + r * comb(v - r, 2)
            + cost[v - r]
            for r in range(1, v + 1)
        ))
    return cost


def certify(D, B, U, cutoff, expected_cost, expected_gaps):
    def potential(v):
        x = min(v, B)
        return D * x - comb(x, 3)

    if potential(B) != U or not comb(B - 1, 2) <= D < comb(B, 2):
        raise ValueError("Invalid maximum of the potential")
    limit_u = B - int(comb(B - 1, 2) == D)
    cost = lower_bounds(0, cutoff)[cutoff]
    if cost != expected_cost or 3 * cost <= D * cutoff:
        raise ValueError("The degree cutoff was not certified")

    minima = []
    for u in range(limit_u + 1):
        F = lower_bounds(u, cutoff - 1)
        if U - potential(u) < 0 or (potential(u) == U) != (u == limit_u):
            raise ValueError(f"Empty group check failed for {D=}, {u=}")
        margins = []
        for v in range(1, cutoff):
            if v <= B and u >= B - 1:
                # Repeated tags incur at least u - v + 2 extra errors per pair.
                if u - v + 2 <= 0 or potential(v) != D * v - comb(v, 3):
                    raise ValueError(f"Rectangle check failed for {D=}, {u=}, {v=}")
                continue
            margin = U + potential(v) - potential(u) - D * v + F[v]
            if margin <= 0:
                raise ValueError(f"Nonpositive margin for {D=}, {u=}, {v=}")
            margins.append(margin)
        minima.append(min(margins))

    if minima != expected_gaps:
        raise ValueError(f"Unexpected minimum margins for {D=}, {minima=}")
    print(f"D={D}  F_0({cutoff})={cost}  minimum margins {minima}")


if __name__ == "__main__":
    certify(78, 14, 728, 28, 751,
            [19, 161, 239, 273, 274, 256, 224, 184, 143, 101, 64, 34, 12, 13])
    certify(39, 10, 270, 21, 298,
            [15, 80, 106, 107, 94, 74, 52, 31, 14, 9, 6])
