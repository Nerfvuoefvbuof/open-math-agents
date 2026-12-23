# Selecting pivots using only specified pairs

The [concentration example](Concentration.md) gives very large intersections on pairs inside small sets. The following sufficient condition can ignore intersections on any prescribed collection of pairs. It strengthens [the symmetric overlap test](LinkOverlap.md#3-a-symmetric-version-using-all-links-together). It still needs enough red triples using the remaining pairs.

## 1. Statement

Fix constants $k>0$, $K\ge1$ and a graph $B$ of allowed pairs on the host. Let $n\ge 2^{C t^2}$ for large enough $C=C(k,K)$ and sufficiently large $t$. In each $U$ of size $u\ge\sqrt n$ choose a set $Z_{xa}$ for every ordered pair of distinct points of $U$, with
$$
Z_{xa}\subseteq\{y\in U\setminus\{x,a\}:xay\text{ is red and }xy\in B\}.
$$
Set $Z_{xx}=\varnothing$. These sets may depend on $U$, whereas $B$ stays fixed. Use the ordered edge count $e^*(G)$, twice the number of ordinary edges. Write $L_x$ for the red link and set
$$
\rho=u^{-3}\sum_{x,a}|Z_{xa}|,\qquad \delta=u^{-1/(10000t)}.
$$
Suppose the sets can be chosen in every such $U$ to satisfy

1. $\rho\ge t^{-k}$,
2. $\sum_{x,a}e^*((L_x\cap B)[Z_{xa}])\le \delta u^4$,
3. for each $yz\in B[U]$ there are at most $K\rho^2u^2$ ordered pairs $(x,a)$ with $y,z\in Z_{xa}$.

**Conclusion.** There is a blue $t$-clique whose pairs are all in $B$.

Only triangles $xyz$ of $B$ matter in the second and third tests. If we require all three pairs of each supporting triple $xay$ to belong to $B$, then only four-cliques of $B$ matter in those two tests. No conditions are placed on the intersection of two red links indexed by a pair outside $B$.

## 2. Proof

Maintain a pool $U$. The previously chosen pivots form a blue clique with all pairs in $B$, and every pool vertex is adjacent in $B$ to all the pivots and forms blue with every pair of them. On $U$ put
$$
F=B[U]\cap\bigcup_{\text{old pivot }v} L_v,\qquad
\epsilon=e^*(F)/u^2 .
$$
At the start take the full host and $F$ empty.

Sample $(x,a)$ with weights $|Z_{xa}|^2$, omitting sets of size below $\rho u/2$. The sum of the retained weights is at least $3\rho^2u^4/4$ by Cauchy–Schwarz. Put $Z=Z_{xa}$. The expected ordered density on $Z$ of the union of $F$ and $L_x\cap B$ is at most
$$
\frac{4K}{3}\epsilon+\frac{4\delta}{3\rho^2}.
$$
Indeed the weights cancel the squared denominator of each density. Each ordered edge of $F$ contributes to at most $K\rho^2u^2$ summands by condition 3. The other contribution uses condition 2.

The expected fraction of $Z$ adjacent to $x$ in $F$ is at most $4\epsilon/(3\rho^2)$. For each ordered edge $xy$ of $F$, at most $u$ choices of $a$ contribute, each with remaining weight $|Z_{xa}|\le u$ after cancellation. We check below that this expectation is at most $1/8$.

By Markov's inequality there is a choice for which at most half of $Z$ is lost to these neighbors, and the combined density is at most twice its displayed bound. Add $x$ as the next pivot, and keep $Z\setminus N_F(x)$. The new pool is adjacent in $B$ to $x$. Because all those pairs are in $B$, excluding $F$-neighbors removes every violation involving $x$, an old pivot and a future point. This is why it suffices to record the old red links on $B$ alone.

The pool retains a fraction at least $\rho/4$. Its new union density is at most $16K(\epsilon+\delta/\rho^2)$. With $\Delta=n^{-1/(20000t)}$, induction gives
$$
\epsilon_i\le (32K)^i t^{2k}\Delta
$$
after $i\le t$ choices. In fact $\delta\le\Delta$ and $\rho^{-2}\le t^{2k}$, and the recurrence starts at zero. Taking $C$ large gives $4\epsilon_i/(3\rho^2)\le1/8$. The remaining size is at least $n(4t^k)^{-t}\ge\sqrt n$, which justifies every use of the hypotheses. This proves the conclusion.

## 3. Using the absence of a blue clique

For the ordinary conclusion that some blue $t$-clique exists, there is a useful way to supply condition 1. Suppose at least a fixed positive fraction $c$ of the red triples in each $U$ contain an allowed pair, and use the full displayed sets $Z_{xa}$ of Section 1. If there is no blue $t$-clique, every $2t$ points have more than $t$ red triples, by deleting one vertex from each. Thus the red ordered density is at least $1/(2t^2)$ for large $t$ by averaging over $2t$-sets. Each red triple with an allowed pair contributes at least two of its six orderings. Consequently $\rho\ge c/(6t^2)$.

In this version the other two tests alone then suffice. The conclusion need not be a clique in $B$ if the no-blue hypothesis already fails. The receiver bounds by themselves have not supplied a graph $B$ meeting the hypotheses. This selection argument is a written proof.
