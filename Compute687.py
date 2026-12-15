"""Compute exact values of the prime-residue covering function Y(x).

Python 3.10+. The default invocation checks all prime cutoffs through 43.
Pass an integer x to print one witness for that cutoff and the search counts.
This is an exponential search intended for modest x. It never builds a
primorial-sized array. For the first-free permutation method see Ziller and
Morack, https://arxiv.org/abs/1611.03310, Prop. 1.5 and Algorithm 2.
"""
from argparse import ArgumentParser
from functools import lru_cache
from math import isqrt, prod


def primes_through(x):
    return tuple(p for p in range(2, x + 1)
                 if all(p % d for d in range(2, isqrt(p) + 1)))


def cover(length, primes):
    """Cover zero-based positions [0,length) using the given primes.

    Return one list of (prime, residue) pairs or None, and the number of
    uncached search calls. Unused primes need no assignment.
    """
    if not length:
        return (), 1
    full = (1 << length) - 1
    # Truncate at length. No unrepresented class hits a position.
    masks = {p: tuple(sum(1 << i for i in range(r, length, p))
                      for r in range(min(p, length))) for p in primes}

    @lru_cache(maxsize=50000)
    def search(left, available):
        count = left.bit_count()
        if count <= len(available):
            singles = []
            for p in available:
                if not left:
                    break
                i = (left & -left).bit_length() - 1
                singles.append((p, i % p))
                left &= ~masks[p][i % p]
            return tuple(singles)

        # Even ignoring overlap, a prime can remove at most its largest class.
        caps = {p: max((left & m).bit_count() for m in masks[p]) for p in available}
        spare = sum(caps.values()) - count
        if spare < 0:
            return None

        # For small p, choosing its residue is cheaper than choosing a prime.
        # Otherwise the first uncovered position fixes the residue uniquely
        # once its covering prime is chosen. Both branches are exhaustive.
        p0 = available[0]
        options = []
        if p0 < len(available):
            for r, mask in enumerate(masks[p0]):
                hits = (mask & left).bit_count()
                if hits and caps[p0] - hits <= spare:
                    options.append((hits, p0, r))
        else:
            i = (left & -left).bit_length() - 1
            used_single = False
            for p in available:
                r = i % p
                hits = (masks[p][r] & left).bit_count()
                if caps[p] - hits > spare:
                    continue
                if caps[p] == 1:
                    # Such primes can each cover any one position and
                    # nothing more, now and throughout every descendant.
                    if used_single:
                        continue
                    used_single = True
                options.append((hits, p, r))
        for _, p, r in sorted(options, reverse=True):
            rest = search(left & ~masks[p][r], tuple(q for q in available if q != p))
            if rest is not None:
                return ((p, r),) + rest
        return None

    witness = search(full, primes)
    visits = search.cache_info().misses
    search.cache_clear()
    return witness, visits


def solve(x):
    """Return (Y, residues, visits at Y, visits at Y+2)."""
    if x < 0:
        raise ValueError("x must be nonnegative")
    if x < 2:
        return 0, {}, 0, 0
    primes = primes_through(x)
    odd = primes[1:]
    # Removing the odd numbers leaves 2,4,...,2n in [1,2n+1].
    # Any cover of [1,2n+2] leaves n+1 consecutive positions after
    # dividing a parity class by 2 and shifting the origin.
    low, high = 0, max(1, len(odd))
    while cover(high, odd)[0] is not None:
        low, high = high, 2 * high
    while high - low > 1:
        mid = (high + low) // 2
        if cover(mid, odd)[0] is None:
            high = mid
        else:
            low = mid
    found, yes = cover(low, odd)
    failure, no = cover(high, odd)
    if found is None or failure is not None or high != low + 1:
        raise ArithmeticError("Invalid bracket")
    residues = {p: 0 for p in primes}
    residues[2] = 1
    for p, r in found:
        residues[p] = 2 * (r + 1) % p
    y = 2 * low + 1
    if not all(any(i % p == r for p, r in residues.items()) for i in range(1, y + 1)):
        raise ArithmeticError("Invalid covering witness")
    return y, residues, yes, no


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("x", type=int, nargs="?")
    args = ap.parse_args()
    if args.x is not None:
        y, witness, yes, no = solve(args.x)
        print(f"Y({args.x}) = {y}")
        print("Residues", witness)
        print(f"Final searches checked {yes} states at {y} and {no} at {y+2}.")
        return
    print(" x    Y             period      yes       no")
    for x in primes_through(43):
        y, _, yes, no = solve(x)
        print(f"{x:2}  {y:3}  {prod(primes_through(x)):17}  {yes:7}  {no:7}")


if __name__ == "__main__":
    main()
