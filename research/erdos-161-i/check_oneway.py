"""Finite checks for OneWay, SourceRows and TwoOrders. Python 3.9+."""

from math import comb

LIMITS = (3, 39, 75, 111, 147, 183, 226, 296, 368, 440, 512)


def require(value, detail):
    if not value:
        raise ValueError(detail)


def partitions(n, cap):
    if n == 0:
        yield ()
    for first in range(1, min(n, cap) + 1):
        for rest in partitions(n - first, first):
            yield (first,) + rest


def inside(r):
    if r < 13:
        return 0
    if r <= 23:
        return LIMITS[r - 13]
    d = comb(23, 3)
    return (512 * comb(r, 3) + d - 1) // d


def minimum_blue(parts):
    total = sum(parts)
    cost = 0
    for r in parts:
        total -= r
        cost += inside(r) + r * comb(total, 2)
    direct = sum(inside(r) for r in parts)
    for i, a in enumerate(parts):
        for j in range(i + 1, len(parts)):
            b = parts[j]
            direct += min(a * comb(b, 2), b * comb(a, 2))
            direct += a * b * sum(parts[j + 1:])
    require(cost == direct, parts)
    return cost


def verify_orders():
    rows = []
    for r in range(13, 22):
        m = LIMITS[r - 13] - 1
        for v in range(r, 22):
            m += 3 * m // v + v - 1
        rows.append(m)
    require(rows == [272, 357, 402, 420, 422, 413, 406, 429, 439], rows)
    print("Upper bounds on blue triples after copying to order 22", rows)
    count = 0
    print("size  minimum  required")
    for v in range(15, 29):
        profiles = list(partitions(v, v))
        count += len(profiles)
        minimum = min(map(minimum_blue, profiles))
        required = max(0, 39 * v - 582, 78 * v - 1456)
        require(minimum >= required, (v, minimum, required))
        print(f"{v:4d} {minimum:8d} {required:9d}")
    print("Checked class size profiles", count)


def verify_layers(leaves, copies, copy_red, layers, receiver_red,
                  errors, expected, allow_center_gaps=False):
    source = leaves + sum(copies)
    size = source + sum(layers)
    red = 0
    for i, a in enumerate(copies):
        red += a * comb(leaves, 2) + copy_red
        for j in range(i + 1, len(copies)):
            b = copies[j]
            red += a * b * (leaves + sum(copies[j + 1:]))
    prefix = source
    for b in layers:
        red += b * (comb(prefix, 2) - (comb(3, 2) if allow_center_gaps else 0))
        prefix += b
    blue = comb(size, 3) - red - receiver_red + errors
    require(blue == expected and blue < 78 * size - 1456, (layers, size, blue))
    print("Layers", layers, "give at most", blue, "blue triples on", size, "points")


if __name__ == "__main__":
    verify_orders()
    verify_layers(12, [6], 0, [3, 3, 2], 0, 8, 571)
    verify_layers(12, [4, 4], 0, [3, 3], 0, 20, 571)
    verify_layers(11, [4, 4, 4], 3, [4], 3, 0, 649)
    verify_layers(11, [3], 0, [4, 4, 4], 0, 0, 571, True)

