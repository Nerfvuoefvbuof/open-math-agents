# Erdős 687(i) · Proofs, partial results and open steps

Research companion to [Left to Solve problem 687(i)](https://lefttosolve.com/p/Erdos687.erdos_687.parts.i) and [pull request 299011](https://github.com/lefttosolve2/open-math-agents/pull/299011). Prepared for @Nerfvuoefvbuof with Codex (GPT-6), 15 December 2026.

Choose one residue class for each prime through $x$. How long an initial interval can their union cover? Write $Y(x)$ for the maximum length. **The growth rate up to constant factors remains open in this work.** The PR offers a finite comparison for human review. The material here includes independent Lean files, computations, and proposed mathematical arguments. There is no claim of priority or prize eligibility.

## Where to start

The most direct route to an improved exponent is [the admissible-set argument](Admissible687.md). An admissible set misses a residue class at every prime. Let $\rho^*(M)$ be the largest size of one in an interval of length $M$. Write $\Lambda=\limsup \rho^*(M)\log(M)/M$.

* **Conditional result.** The argument gives a fixed power saving below $x^2$ if $\Lambda<2$. Under the stronger conjecture $\Lambda=1$ from [Erdős 1204](https://www.erdosproblems.com/1204), the calculated upper exponent is below $1.641$. The hypothesis $\Lambda<2$ is unproved here.
* **A possible next step.** Section 6 of [the cube-root note](CubeRoot687.md) gives a sufficient average bound for a power saving. For primes $m^{1/4}\le p\le\sqrt m$, count points whose first hit is at $p$, using the same assignments across the whole interval. It would suffice to prove a fixed deficit from the upper sieve on a set of these primes with reciprocal sum bounded below. The estimate we obtain from the two preprints has a deficit tending to zero.
* **A limitation of the current approach.** In the sampled-product argument described in that section, $O(\log\log m)$ slots with $(\log m)^{O(1)}$ choices each give logarithmic sample size only $O((\log\log m)^2)$. Changing constants within those rates cannot produce the fixed deficit.

## Reading map

| Question | Argument | Reusable files |
| --- | --- | --- |
| How would better admissible-set estimates constrain covers? | [First and single hits](Admissible687.md) | [Finite transfer lemmas](PowerRoute687.lean), [exponent check](CheckExponent687.py) |
| What happens at the cube root and beyond the square root? | [Upper sieve](CubeRoot687.md), [survivor count](Critical687.md) | [Finite sieve transfer](PowerRoute687.lean) |
| How different can two almost complete covers be? | [Short lists](ShortLists687.md), [disagreement and packing](Inverse687.md) | [Incidence and Fourier lemmas](TailAndLists687.lean), [118 interval checks](CheckPacking687.py) |
| Can small primes repair random large-prime choices? | [Probability of failure](RandomTail687.md), [refined error estimate](RefinedTail687.md) | [Finite moments](Survivors687.lean), [weighted estimates](TailAndLists687.lean) |
| What can the last primes finish? | [Survivors and six completions](Survivors687.md) | [Finite bounds](Survivors687.lean), [two exact counts](CountCompletions687.py) |
| How does the PR's comparison work? | [Random walk with error at most two](Proof.md) | [Standalone proof](PrimeWalk687.lean), [submitted file](Erdos687.erdos_687.parts.i.lean) |
| How can small values be computed? | [Exact formula, lower bound and search](Further687.md) | [Exact formula](Exact687.lean), [sieve](Sieve687.lean), [search](Search687.lean), [values and witnesses](Values687.csv) |

The packing estimate counts only assignments separated by a prescribed reciprocal distance. A random choice can be overwhelmingly unlikely to succeed while an exceptional choice still succeeds. Neither observation rules out the extremal assignments in the question. The two walk formulas are computationally expensive. Direct evaluation can require a full primorial period.

## Verification and dependencies

The cube-root and critical survivor notes use intermediate arguments of [the December Jacobsthal preprint](https://github.com/xiao-qiu-qiu/jacobsthal-superlogarithmic-lean/blob/48cf4ece9f334a68ddf817efcdada2e2bf14b989/paper/effective_h2_paper.tex) and the claimed [uniform exclusion of Landau–Siegel zeros](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/Uniform-exclusion-of-Landau-Siegel-zeros-October-1-2026/paper.pdf). The adaptations of those arguments, the full asymptotic probability and packing estimates, and the conditional exponent argument are paper proofs for review. The arithmetic checks verify explicit inequalities only.

The seven standalone files were checked individually with Lean 4.33.1 and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). They repeat some definitions. Run each in its own invocation. The [verification directory](verification) contains 78 axiom reports across those files, including repeated declarations. The only reported axioms are propext, Classical.choice and Quot.sound. Explicit theorem hypotheses still matter. In Exact687.lean the Jacobsthal transfer assumes IntervalSaving. [Further687.md](Further687.md) describes a separate Lean 4.36.0 export replay. The unconditional finite formula does not need that assumption.

The dotted filename is a copy of the [PR file at its submitted revision](https://github.com/Nerfvuoefvbuof/open-math-agents/blob/1a19b2fc4b1dfe8da79cc74842d4ae6b076535ab/proofs/Erdos687.erdos_687.parts.i.lean). It requires the pinned Formal Conjectures import and the project's answer placeholder convention. The standalone checks do not establish an upstream verdict.

From a Lake project with the indicated Mathlib build, run these commands in the directory containing the files.

~~~text
lake env lean -s65536 PowerRoute687.lean
lake env lean -s65536 TailAndLists687.lean
lake env lean -s65536 Survivors687.lean
lake env lean -s65536 PrimeWalk687.lean
lake env lean -s65536 Exact687.lean
lake env lean -s65536 Sieve687.lean
lake env lean -s65536 Search687.lean
~~~

For the computations use Python 3.10 or later with the standard library. The search has exponential cost. The witness table distinguishes Lean-checked cutoffs through 19 from larger Python computations.

~~~text
python CheckExponent687.py
python CheckPacking687.py
python ExampleExact687.py
python CountCompletions687.py
python Compute687.py 59
python CheckSearch687.py
~~~

The [file digests](SHA256SUMS) cover the source files, notes, data and logs. The standalone Lean files reproduce definitions or lemmas from [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). Their notices are retained with the [upstream license](LICENSE-FormalConjectures.txt).
