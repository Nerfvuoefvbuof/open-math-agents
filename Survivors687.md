# Erdős 687(i) · What must a successful cover look like?

[Left to Solve](https://lefttosolve.com/p/Erdos687.erdos_687.parts.i) asks for the order of growth of $Y(x)$, the longest initial interval covered by choosing one residue class modulo each prime up to $x$. The approach here studies the positions still uncovered after using a subset of the primes. It gives necessary conditions for success and a way to count completions. The constant-factor growth question remains open.

## One example with exactly six completions

Take $x=59$ and try to cover 1 through 117. Fix the following ten choices, taken from the earlier successful cover.

| Prime | 2 | 3 | 5 | 7 | 11 | 13 | 17 | 19 | 23 | 29 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Residue | 1 | 2 | 1 | 4 | 6 | 12 | 14 | 2 | 1 | 13 |

These leave eleven positions.

$$
S=\{10,22,30,34,52,54,58,84,108,112,114\}.
$$

Each of the remaining primes may take just one class. Here are all ways to cover two positions with one prime. No class hits three.

| Prime | Possible pairs | Forced choice in a successful cover |
|---|---|---|
| 31 | (52, 114) or (22, 84) | (52, 114) |
| 37 | (10, 84) or (34, 108) | (10, 84) |
| 41 | (30, 112) | (30, 112) |
| 43 | (22, 108) | (22, 108) |
| 47, 53, 59 | None | One position each |

The capacities add up to exactly eleven, so even one repeated hit wastes too much. The forced pair for 43 blocks one option each for 31 and 37. The remaining three positions, 34, 54 and 58, can be assigned to 47, 53 and 59 in any order. Thus **exactly six of the 297,194,980,009 completions work** for this fixed initial choice. Other initial choices may have different counts.

[CountCompletions687.py](CountCompletions687.py) verifies the full distribution of survivor counts in two independent ways. First, it propagates the number of assignments leading to each subset of survivors. Second, if $h_j$ counts assignments leaving $j$ positions, and $P$ is the set of remaining primes, it uses

$$
\sum_{j\ge k}\binom jk h_j =
\sum_{\substack{T\subseteq S\\ |T|=k}}\prod_{p\in P}(p-\nu_p(T)),
$$

where $\nu_p(T)$ is the number of residues represented by $T$ modulo $p$. Both sides count an assignment together with a designated untouched $k$-element subset. Solving from the largest $k$ down gives every $h_j$ using only $2^{11}$ subsets.

## An unconditional restriction on every maximum cover

Write $S_a(z,y)$ for the integers between 1 and $y$ still uncovered by the classes $a_p$ at primes $p\le z$. For all sufficiently large $x$, every assignment covering $[1,Y(x)]$ satisfies

$$
\boxed{\displaystyle
|S_a(\lfloor x/2\rfloor,Y(x))|
\le \frac{1024\,Y(x)}{\log x\,\log\log x}.}
$$

This is `Erdos687.TwoStage.few_survivors` in [Survivors687.lean](Survivors687.lean). The bound is uniform in the assignment. The constant is deliberately loose. The theorem gives no practical starting value of $x$.

For comparison, using only the number of positions available in each large-prime class would give $O(Y(x)/\log x)$. The extra factor of $\log\log x$ comes from sieving the indices inside the progression itself. Also, for independent uniform initial choices, the expected number left is $Y(x)\prod_{p\le x/2}(1-1/p)\sim e^{-\gamma}Y(x)/\log x$ by [Mertens’ product theorem](https://projecteuclid.org/journals/illinois-journal-of-mathematics/volume-6/issue-1/Approximate-formulas-for-some-functions-of-prime-numbers/10.1215/ijm/1255631807.pdf#page=7). Thus a successful initial choice has to leave a vanishing fraction of this mean. This last comparison uses a classical estimate outside the Lean file.

### The finite argument

1. If the primes through $z$ leave at most $\pi(x)-\pi(z)$ positions, give each its own unused prime. For $z\ge2$ and $y\le2(z+1)$, this is also necessary. The remaining positions all have one parity, and two positions covered by the same prime $p>z$ would be at least $2p$ apart.
2. In a longer interval, the positions hit by a prime $p>z$ lie in a progression with at most $T_p=\lceil y/p\rceil$ terms. Each prime $q\le z$ has already excluded one class of its indices because $p$ is invertible modulo $q$.
3. Suppose $A\subseteq\{0,\ldots,T-1\}$ misses one residue $b_p$ at every prime up to $z$. For every $1\le Q\le z$ with $Q^4\le T$, the proved estimate is $|A|\log Q\le4T$. Consequently if $Q^4 x\le y$, any full cover must satisfy

$$
|S_a(z,y)|\log Q\le4\sum_{z<p\le x}\lceil y/p\rceil.
$$

4. For $y=Y(x)$ use the elementary lower bound $Y(x)\ge x\log x/(3{,}000{,}000(\log\log x)^2)$ proved in the same file. Eventually $Q=\lfloor(\log x)^{1/8}\rfloor$ meets the conditions with $z=\lfloor x/2\rfloor$ and $\log Q\ge(\log\log x)/16$. Now $\lceil y/p\rceil\le4y/x$ for $p>x/2$, and eventually $\pi(x)\le4x/\log x$. Combining gives $4\cdot4\cdot4\cdot16=1024$.

### Why the estimate in step 3 holds

For squarefree $d\le Q$ define

$$
g_d(n)=\prod_{p\mid d}\left(\frac1p-\mathbf1_{n\equiv b_p\bmod p}\right),\qquad
D=\sum_{\substack{d\le Q\\d\ {\rm squarefree}}}\frac1d.
$$

Every $n\in A$ has $\sum_d g_d(n)=D$. For distinct $d,e$, the product $g_dg_e$ has average zero over a complete period. A prime appearing only once supplies a centered factor, and the Chinese remainder theorem separates the factors. The mean square of $g_d$ is at most $1/d$. An incomplete period costs at most $de$ since the summands have absolute value at most one. Summing over pairs gives

$$
|A|D^2\le \sum_{0\le n<T}\Big(\sum_d g_d(n)\Big)^2
\le TD+Q^4\le 2TD.
$$

Writing each positive integer as a square times a squarefree integer gives $\log Q\le \sum_{j\le Q}1/j\le2D$. This proves the estimate. The argument is an elementary form of an upper-bound sieve.

## Two further consequences explored on paper

* [Random larger primes](RandomTail687.md) shows that the small-prime assignment can be chosen after the random classes are known and still fail with probability tending to one as the interval grows. The proof gives a quantitative probability and a bound on how many prime choices would have to change. The finite exponential-moment and union bounds are checked in Lean. The full asymptotic argument is a paper proof.
* [Short lists of residue classes](ShortLists687.md) studies proposed covers near the square-root cutoff. It shows that for most of the relevant primes, measured by the sum of their reciprocals, successful residue choices must come from short lists determined by the smaller primes. This is a separate paper argument.

These deductions build on established sieve methods. No priority or record-bound claim is intended.

## Reproduction

Use Lean 4.33.1 and [Mathlib at the pinned revision](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). The Lean file includes the problem definitions and can be checked independently of the earlier files. The example uses Python 3.10 or newer with only the standard library.

```text
lake env lean -s65536 Survivors687.lean
python CountCompletions687.py
```
