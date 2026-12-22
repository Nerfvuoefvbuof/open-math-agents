# Erdős 77 · How often can optimal packings fail?

**Partial result.** [Read the main argument](PROOF.md) for a forbidden interval between failures and its consequences for the diagonal Ramsey limit. Whether these failures recur infinitely often remains undecided. The exact problem is [Erdős 77 on Left to Solve](https://lefttosolve.com/p/Erdos77.erdos_77).

## Proof and verification

* [Disjoint packings](Packings.md) gives the construction up to the half-order endpoint and the lower bound on the number of optimal packings. [Growth between failed orders](Density.md) gives the density and ratio estimates. These are paper arguments.
* [Overlap](Overlap.lean), [TwoSides](TwoSides.lean), [Resilience](Resilience.lean) and [Crossing](Crossing.lean) formalize the two-copy construction, a joint neighborhood inequality, vertex and cut coverage, and a dual obstruction. The variable j in EighthFailure is the clique size minus one.
* [Gap](Gap.lean) proves the ratio exclusion through two for fixed polynomial comparisons and applies it to the dual problem. [IterBound](IterBound.lean) supplies the upper input. The full declarations and verification results are in [the audit](AUDIT.txt).

The proofs use Lean 4.33.1, formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. The run reused cached dependencies. For a fresh build with Lake and Python 3.10 or newer, run the following from this directory with Python assertions enabled.

~~~sh
lake update
lake exe cache get
lake build
lake env lean -s65536 Audit.lean
lake env lean -s65536 --run ReplayProof.lean Lower RamseyLog Cap MixedCore DualTable Stability Attainment Deficit TileLimit Cloning Critical Joins ManyCopies Agreement TwoLevels Obstruction FlatRate Recurring Overlap TwoSides Resilience Crossing Core Improved Refined Profile0 Profile1 Profile3 Profile5 WeightedExtra WeightedPlus Sharp Transfer UpperBound Fine Stage CheckAlternate CheckInner Wide Closure WideBound PrimeCost PriceQ0 PriceQ2 Iterated IterBound Gap
python check_endpoint.py
python check_single.py
~~~

## Credits

Prepared with Codex for [@Nerfvuoefvbuof](https://github.com/Nerfvuoefvbuof). The construction in Overlap comes from [Xu, Xie and Radziszowski, Construction 1 and Theorem 2](https://www.cs.rit.edu/~spr/PUBL/paper45.pdf#page=3). The upper bound builds on [Toru Tanaka’s proof and code](https://github.com/truth-mines/diagonal-ramsey-bound/tree/d4c86f1d9d70b650e6f0175f1dd542f06734247d) with the [MIT license](LICENSE). [Lower.lean](Lower.lean) adapts [@TheWaler’s proof](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos78.erdos_78.variants.nonconstructive.lean) with [license](LICENSE-Apache-2.0) and [notice](NOTICE-LTS). No priority or peer-review claim is made.
