"""Integer certificate for Tournament.md. No external libraries are needed."""

from math import comb


LIMITS = (3, 39, 75, 111, 147, 183, 226, 296, 368, 440, 512)
MARGINS = {
    78: (0, 98, 182, 192, 196, 202, 197, 173, 138, 100, 64, 34, 12, 13),
    39: (0, 19, 58, 95, 104, 92, 73, 52, 35, 30, 27),
}


def check(condition, *details):
    if not condition:
        raise ValueError(details)


def inside(r):
    if r < 13:
        return 0
    if r <= 23:
        return LIMITS[r - 13]
    denominator = comb(23, 3)
    return (LIMITS[-1] * comb(r, 3) + denominator - 1) // denominator


def partitions(n, maximum):
    """Generate every nonincreasing list of positive integers summing to n."""
    if n == 0:
        yield ()
        return
    for r in range(1, min(maximum, n) + 1):
        for tail in partitions(n - r, r):
            yield (r,) + tail


def charges(sizes):
    """Compute the constant and linear terms in the successor load u."""
    v = sum(sizes)
    slope = sum(comb(r, 2) for r in sizes)
    one_tag = sum(inside(r) for r in sizes)
    three_tags = comb(v, 3) - sum(
        comb(r, 3) + comb(r, 2) * (v - r) for r in sizes
    )
    two_tags = sum(
        min(comb(r, 2) * y, r * comb(y, 2))
        for i, r in enumerate(sizes) for y in sizes[i + 1:]
    )
    constant = one_tag + two_tags + three_tags

    # Independently compare the formula obtained by removing a largest tag.
    remainder = v
    sequential = one_tag
    for r in sizes:
        remainder -= r
        sequential += r * comb(remainder, 2)
    check(constant == sequential, "charge disagreement", sizes)
    return constant, slope


def expected_ties(D, u):
    """All partitions where the lower bound on the charge gives equality."""
    if D == 78 and u >= 13:
        return {(1,) * v for v in range(15)}
    if D == 39 and u >= 10:
        return {()}
    if u != 0:
        return set()
    if D == 78:
        shapes = [(19, 5)] + [(r, 4) for r in range(20, 24)]
    else:
        shapes = [(13, 4)] + [(r, 3) for r in range(13, 19)]
    return {shape for r, m in shapes for shape in ((r, m), (r, m - 1, 1))}


def verify_row(D, B, U, cutoff, minimum):
    def potential(x):
        if D == 39 and x == 0:
            return -21
        y = min(x, B)
        return D * y - comb(y, 3)

    at_cutoff = min(charges(part)[0] for part in partitions(cutoff, cutoff))
    check(at_cutoff == minimum and 3 * minimum > D * cutoff,
          "degree cutoff", D, at_cutoff)
    profiles = [
        (v, sizes, *charges(sizes))
        for v in range(cutoff) for sizes in partitions(v, v)
    ]

    checked = 0
    ties = 0
    minima = []
    for u in range(cutoff):
        seen = set()
        outside = []
        for v, sizes, base, slope in profiles:
            margin = U + potential(v) - potential(u) - D * v + base + u * slope
            checked += 1
            check(margin >= 0, "negative margin", D, u, sizes, margin)
            if margin == 0:
                seen.add(sizes)
            if v > 0 and not (v <= B and u >= B - 1):
                outside.append(margin)
        expected = expected_ties(D, u)
        check(seen == expected, "tie mismatch", D, u, seen ^ expected)
        ties += len(seen)
        minima.append(min(outside))

    displayed = MARGINS[D]
    check(tuple(minima[:len(displayed)]) == displayed, "margin list", D, minima)
    check(all(x >= displayed[-1] for x in minima[len(displayed):]),
          "larger successor", D, minima)
    print(f"D={D}  cutoff={cutoff}  minimum charge={minimum}")
    print(f"  {checked} profiles checked, {ties} ties as predicted")
    print(f"  minimum margins {list(displayed)}")


def verify_converse():
    for r in range(13, 24):
        missing = inside(r) - 1
        check(10 * missing < 3 * comb(r, 3), "four-clique test", r)
        if r <= 18:
            D, m, target = 39, 3, 583
        elif r == 19:
            D, m, target = 78, 5, 1457
        else:
            D, m, target = 78, 4, 1457
        score = D * (r + m) - missing - r * comb(m, 2)
        check(score == target and r + m <= 28 and m - 1 <= 4,
              "converse", r, m, score)
    print("All eleven four-clique and competitor checks passed.")


if __name__ == "__main__":
    verify_row(78, 14, 728, 28, 730)
    verify_row(39, 10, 291, 23, 340)
    verify_converse()
