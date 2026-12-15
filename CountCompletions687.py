"""Count every possible completion for a fixed partial cover at x=59.

Run with Python 3.10 or newer. Only the standard library is needed.
Both computations are exact. One uses binomial moments, the other counts
transitions between subsets of survivors, retaining their multiplicities.
"""
from collections import Counter
from itertools import combinations, product
from math import comb, factorial, isqrt, prod

N = 117
X = 59
INITIAL = {2: 1, 3: 2, 5: 1, 7: 4, 11: 6, 13: 12, 17: 14, 19: 2, 23: 1, 29: 13}


def primes(n):
    return [p for p in range(2, n + 1)
            if all(p % k for k in range(2, isqrt(p) + 1))]


def moment_counts(sites, tail):
    """Invert the binomial moments of the final survivor count."""
    size = len(sites)
    moments = []
    for k in range(size + 1):
        # A k-set remains untouched at p for exactly p minus the number
        # of residue classes it occupies. Multiply the independent counts.
        moments.append(sum(prod(p - len({n % p for n in T}) for p in tail)
                           for T in combinations(sites, k)))
    counts = [0] * (size + 1)
    for k in reversed(range(size + 1)):
        counts[k] = moments[k] - sum(comb(j, k) * counts[j]
                                     for j in range(k + 1, size + 1))
    return counts


def direct_counts(sites, tail):
    """Independently propagate the counts of all possible remaining subsets."""
    states = Counter({tuple(sites): 1})
    for p in tail:
        new = Counter()
        for subset, multiplicity in states.items():
            classes = {i % p for i in subset}
            new[subset] += (p - len(classes)) * multiplicity
            for r in classes:
                new[tuple(i for i in subset if i % p != r)] += multiplicity
        states = new
    result = [0] * (len(sites) + 1)
    for subset, multiplicity in states.items():
        result[len(subset)] += multiplicity
    return result


def main():
    assert list(INITIAL) == primes(X // 2)
    tail = [p for p in primes(X) if p not in INITIAL]
    sites = [n for n in range(1, N + 1)
             if all(n % p != r for p, r in INITIAL.items())]
    print("Initial survivors", sites)
    total = prod(tail)
    counts = moment_counts(sites, tail)
    if counts != direct_counts(sites, tail) or sum(counts) != total:
        raise ArithmeticError("The counting methods disagree.")
    print("Final survivors     assignments")
    for k, number in enumerate(counts):
        print(f"{k:15d} {number:15,d}")
    print(f"Complete covers: {counts[0]} of {total:,}")
    print(f"Fraction: {counts[0]/total:.10g}")

    # For this particular example, equality in the sum of capacities
    # requires choosing maximum classes that are pairwise disjoint.
    pairs = {}
    singles = []
    for p in tail:
        groups = [frozenset(n for n in sites if n % p == r) for r in range(p)]
        cap = max(map(len, groups))
        if cap == 1:
            singles.append(p)
        else:
            pairs[p] = [g for g in groups if len(g) == cap]
    assert all(len(g) == 2 for choices in pairs.values() for g in choices)
    assert len(sites) == 2 * len(pairs) + len(singles)
    winners = []
    for chosen in product(*pairs.values()):
        union = set().union(*chosen)
        if len(union) == 2 * len(pairs):
            winners.append((chosen, set(sites).difference(union)))
    assert len(winners) * factorial(len(singles)) == counts[0]
    for chosen, remaining in winners:
        print("Forced pairs", {p: sorted(g) for p, g in zip(pairs, chosen)})
        print("Permute", sorted(remaining), "among primes", singles)


if __name__ == "__main__":
    main()
