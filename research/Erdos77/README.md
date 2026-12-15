# Diagonal Ramsey numbers · Erdős problem 77

This Lean 4 development bounds the exponential growth of the diagonal Ramsey numbers. For $R(k)=R(k,k)$ it proves

$$
\sqrt{2}\;\le\;\liminf_{k\to\infty} R(k)^{1/k}
\;\le\;\limsup_{k\to\infty} R(k)^{1/k}
\;\le\;e^{1.13516216}\;<\;3.1116781.
$$

The [combined theorem](Interval.lean) uses the same `SimpleGraph.diagonalRamsey` and the same real exponent as the [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/77.lean#L54). [Erdős #77](https://lefttosolve.com/p/Erdos77.erdos_77) asks for the **exact limit**. The bounds leave both existence and value unresolved.

## Results

| Lean theorem in `Erdos77Bounds` | Conclusion |
| --- | --- |
| [`interval`](Interval.lean) | The full inequality above, without assuming convergence |
| [`floor_bound`](Bounds.lean) | For every sufficiently large $k$, $R(k)\le\lfloor 3.1116781^k\rfloor$ |
| [`uniform`](Bounds.lean) | Some fixed $A>0$ satisfies $R(k,\ell)\le 1 + A\exp(0.56758108(k+\ell))$ for all $k,\ell$ |
| [`two_pow_lt_ramsey_sq`](Lower.lean) | For $k\ge5$, $2^k<R(k)^2$ |
| [`any_limit`](Interval.lean) | Any limit $L$ must satisfy $\sqrt2\le L<3.1116781$ |

The threshold for the upper bound and the constant $A$ are existential. The strict decimal inequality is checked in Lean using rational arithmetic.

## How the upper bound improves

[Toru Tanaka's development](https://github.com/truth-mines/diagonal-ramsey-bound/tree/d4c86f1d9d70b650e6f0175f1dd542f06734247d) proves an eventual base of 3.115. It uses a finite family of bounds for red and blue clique sizes of the form $\exp(ak+b\ell+C)$. Improving estimates away from the diagonal can help on the diagonal because the proof applies those bounds to smaller graphs whose two target clique sizes differ.

1. [Core.lean](Core.lean) supplies the graph, analytic and finite verification lemmas from that development. The modules have been combined and ported to Lean 4.33.1.
2. [Improved.lean](Improved.lean) checks the original 66 lines. A new symmetric polynomial comparison, verified on 271 intervals, gives a first improved diagonal estimate.
3. [Refined.lean](Refined.lean) checks an asymmetric comparison in both color orders and adds seven off-diagonal estimates. The final 12 intervals give a coefficient of $0.56758108$ for each color. Setting $\ell=k$ gives the exponent $1.13516216k$.
4. [Transfer.lean](Transfer.lean) and [Bounds.lean](Bounds.lean) convert the forcing statement to the Ramsey number in formal-conjectures. For every $b>e^{1.13516216}$ the constant factor is absorbed for all sufficiently large $k$. This gives the upper limit bound by letting $b$ decrease to that endpoint.

[Search notes](SEARCH.md) give the numerical method, parameters, and the seven added estimates. The two optional JavaScript programs reproduce the proposed certificates. Lean checks the stored witnesses independently with kernel reduction.

The classical lower bound uses independent random edge colors. For $n=\lfloor\sqrt{2^k}\rfloor$, the expected number of monochromatic $k$-cliques is at most $2^{1+k/2}/k!<1$ for $k\ge5$. Thus some coloring avoids both kinds of clique and $R(k)>n$. [Lower.lean](Lower.lean) carries out the argument by finite counting.

## Reproduce the checks

With Git and elan installed, run these commands from the directory containing this README. The first build needs network access for the pinned dependencies and Mathlib cache.

~~~sh
lake update
lake exe cache get
lake build
~~~

To display the axiom audit for the combined result again, run `lake env lean Interval.lean`. The expected dependencies are `propext`, `Classical.choice` and `Quot.sound`. The proof imports the graph definitions directly, so it does not depend on the upstream answer placeholder.

The local check used Lean 4.33.1, formal-conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The optional witness regeneration commands are `node search.mjs` and `node refine.mjs`.

## Credits and scope

Prepared with Codex for [@Nerfvuoefvbuof](https://github.com/Nerfvuoefvbuof). This is partial research on [the original question](https://www.erdosproblems.com/77). No claim of priority or peer review is made.

* The upper-bound framework, original certificates, and supporting code come from [Toru Tanaka](https://isitsolved.com/journal/2612.01473/eventual-upper-bound-r-k-k-floor-3-115k-for-diagonal-ramsey), under the [MIT license](LICENSE). The new estimates and their use are described above.
* The graph-counting part of [Lower.lean](Lower.lean) adapts [@TheWaler's formalization](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos78.erdos_78.variants.nonconstructive.lean) to the classical base $\sqrt2$. The [Apache 2.0 license](LICENSE-Apache-2.0) and [upstream notice](NOTICE-LTS) accompany it.
