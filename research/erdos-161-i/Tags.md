# What near equality forces inside a part

At the [crossing bound](Sparse.md#1-statement), a typical part splits into smaller sets that we call **tags**. Almost every pair in a tag makes a blue triple with almost every vertex of one outside part. Almost every crossing triple counted by the bound arises this way. The destination can depend on the pair.

This is a stability result for the complete groups of fourteen. It does not exclude those groups or settle the [triples endpoint](README.md).

## 1. Statement

Use the red region $Z$, its $q=T/14$ parts, $L=N/2^w$, and the hypotheses of [the sparse crossing estimate](Sparse.md). Interchange red and blue for the other region. Use the first row below under the first-price hypotheses alone, and the second when the opposite optimizer at $2s$ has $52T/5$ omissions.

| Price used in blue | $g$ | $\theta$ |
| --- | --- | --- |
| $s$ | $78$ | $2/3$ |
| $2s$ | $39$ | $8/15$ |

Put $r=\theta T$, without rounding. Assume the number of blue triples using exactly two parts satisfies
$$
e_{21}(Z)=(1+o(1))\frac{qL^3}{2r}.
$$
After discarding $o(T)$ parts the following conclusions hold uniformly. In each remaining part $B$ there is a trimmed set $V=B'$ of size $n=(1+o(1))L$. Put $d=n/r$. There are $(1+o(1))r$ disjoint tags in $V$, each of size $(1+o(1))d$, covering all but $o(n)$ vertices.

* For all but $o(nd)$ pairs in a common tag, there are at least $(g-o(1))L/r$ red completions inside $B$. There is one outside part of size $(1+o(1))L$ in which almost every vertex gives a blue completion. The pair has only $o(L)$ blue completions in all other outside parts combined.
* All but $o(e_{21}(Z))$ of the crossing triples counted above use one of these pairs and its indicated destination.
* The number of red triples in $V$ using three different tags is $o(L^3/r)$.

For the quantitative statement use the outside parts retained in [Sparse, Section 1](Sparse.md#1-statement), before discarding any additional source parts. For a pair $e$ in $B$, let $d_J(e)$ be its fraction of blue completions in an outside retained part $J$. Put
$$
\sigma_e=\sum_J d_J(e),\qquad p(e)=1-\prod_J(1-d_J(e)).
$$
Draw one independent uniform vertex from each such $J$. Mark a pair when at least one draw gives a blue completion, using the same draws for all pairs. Thus $p(e)$ is its marking probability. With $I(e)=1$ if both endpoints belong to a common tag and zero otherwise, the tags satisfy
$$
\sum_{e\in\binom V2}|p(e)-I(e)|=o(nd),\qquad
\sum_{e\in\binom V2}(\sigma_e-p(e))=o(nd). \tag{1}
$$
The indicator is zero also on pairs involving untagged vertices.

## 2. Passing to a typical part

Choose the size and trimming tolerances $\eta,\epsilon$ of Sparse tending to zero sufficiently slowly. This is a diagonal choice. For each fixed pair of tolerances take $T$ large enough for the exceptional fraction of parts, the error in the hereditary mean bound and the parameter $\delta_T$ there to tend to zero along the diagonal. On the remaining parts the initial trimmed sets $V_0$ have size $n_0=(1+o(1))L$ and
$$
\sum_{e\in\binom{V_0}2}p(e)\ge (1-o(1))\frac{L^2}{2r}.
$$
Every such pair supplies at least $(1-\eta)L\sigma_e$ actual crossing triples. No triple is counted twice. Summing and comparing with the hypothesis shows that the total excess over the displayed lower bounds, the total of $\sigma_e-p(e)$, and the total number of blue completions in nonretained parts divided by $L$ are each $o(qL^2/r)$. For the excess, take the same uniform lower bound on every part. Discarding another $o(T)$ parts makes each of these quantities $o(L^2/r)$ per remaining part. This follows by taking the square root of the normalized mean error as a cutoff.

Let $\tau\to0$ slowly and remove vertices of $V_0$ with $\sum_{e\ni v}p(e)>n_0/(\tau r)$, losing $O(\tau)n_0$ vertices. Call the result $V$. The hereditary bound from Sparse still applies, so
$$
\sum_{e\in\binom V2}p(e)=(1+o(1))\frac{nd}{2},\qquad
\max_{v\in V}\sum_{e\ni v}p(e)\le \frac{2d}{\tau}.
\tag{2}
$$
The removed pairs have total marking probability $o(nd)$. The second estimate of (1) and the bound $o(ndL)$ on completions outside the retained parts still hold.

All arguments below work on any sequence of such parts. Consequently their conclusions are uniform. Otherwise one could take a sequence of parts witnessing a fixed failure.

## 3. A random graph and the score of every sampled subset

Take $h=\lceil Cr\rceil$ vertices uniformly without replacement from $V$, independently of the outside draws, and put $D=h/r$. Choose $C\to\infty$ sufficiently slowly that $h\le T^4$ and $\delta_T C^2/\tau^4\to0$. The preceding choice of $\tau$ can also be made slowly enough for this. Form a graph $G$ on the sample by marking as above and additionally declaring every pair with $p(e)\ge1-\tau$ an edge. Write $\widetilde p(e)$ for the resulting probability. Then
$$
p(e)\le\widetilde p(e)\le p(e)/(1-\tau),\qquad
\mathbb E e(G)\le(1+o(1))hD/2.
$$
Call a sampled red triple missed if none of its pairs is an edge. Its total count $M_G$ satisfies $\mathbb E M_G=o(h)$. Indeed the exceptional red triples of marking probability at most $1-\delta_T$ contribute $O(h^3 2^{-T})$ by Sparse. A remaining triple that can be missed has two pairs of probability at least $\tau/4$, since the three probabilities sum to at least $1-\delta_T$ and all are below $1-\tau$. By (2) the graph of these pairs has maximum degree at most $8d/\tau^2$. The expected number of sampled pairs of incident edges is $O(h^3/(r^2\tau^4))$, and each corresponding nonexceptional red triple is missed with probability at most $\delta_T$.

There is a stronger restriction than a bound on blue cliques. With probability tending to one, **every** subset $S$ of at most $T$ sampled vertices satisfies
$$
|S|-\frac{\#\{\text{red triples in }S\}}{g}\le r+o(T). \tag{3}
$$
To prove this, write $u$ for the price in the table, so $gu=A-w$. The blue minimum cost at $u$ is at least $(1-\theta)(A-w)T$. This is $26sT$ in the first case. In the second, comparison between the two prices gives at least $(26+52/5)sT$. A blue pattern on $m\le T$ positions omitting $l$ triples costs $A(T-m)+ul$ before information. If $m-l/g>r+\xi T$ for fixed $\xi>0$, its information cost must therefore be at least $\xi AT-O(wT)$. Here $l=O(T)$. For any fixed sample slots the restriction to $V$ costs at most $O(T\log T)$ bits since $n=\Theta(N/T)$. The choices of slots and of the $O(T)$ omissions also cost $O(T\log T)$ bits in a union bound. This proves (3) for each fixed margin and hence for a margin tending to zero slowly.

## 4. Near equality in the graph count

We record a deterministic argument for a graph on $m$ vertices. Repeatedly take a minimum-degree vertex in the remaining graph and remove its closed neighborhood. Let $c_i$ be the number removed, $a_i$ the missing edges within that set and $b_i$ the edges from it to the remaining vertices. The sum of degrees on the removed set is at least $c_i(c_i-1)$, giving $b_i\ge2a_i$. The $k$ centers are independent. For any real $D>0$,
$$
2e+m-2Dm+kD^2
=\sum_i(c_i-D)^2+2\sum_i(b_i-a_i)
\ge\sum_i(c_i-D)^2+\sum_i b_i. \tag{4}
$$

Delete at most $M_G$ vertices from $G$ to hit every missed triple. In the remaining graph every independent set is blue, so (3) bounds its independence number by $r+o(T)$, truncating first to $T$ if necessary. With high probability $m=h-o(h)$ vertices remain. Apply (4) with $D=h/r$. Since $D\to\infty$, this gives $2e(G)\ge(1-o(1))hD$ with high probability. Together with the expectation upper bound, it gives
$$
\mathbb E\left|\frac{2e(G)}{hD}-1\right|=o(1).
$$
Indeed the negative part of the difference is bounded by one and tends to zero in probability. The expectation bound then controls its positive part.

It follows that only $o(hD)$ edges were removed with high probability, and (4) gives $\sum(c_i-D)^2+\sum b_i=o(hD)$. In particular all but $o(h)$ vertices are in sets of size $(1\pm o(1))D$, after discarding the sets outside a sufficiently slowly shrinking tolerance. To see this, $k=O(h/D)$ and $\sum|c_i-D|=o(h)$ by Cauchy–Schwarz. The discarded sets also have total squared size $o(hD)$ by $c_i^2\le2(c_i-D)^2+2D^2$. Editing $o(hD)$ edges therefore turns $G$ into $(1+o(1))r$ disjoint cliques of sizes $(1\pm o(1))D$ with the remaining $o(h)$ vertices isolated.

This also proves
$$
\mathbb E\sum_v|\deg_G(v)-D|=o(hD). \tag{5}
$$
The corresponding bound holds with high probability by the edit estimate. After division by $hD$ the sum is bounded by $1+2e(G)/(hD)$, which converges in mean to two. In particular, random sets of $o(h)$ vertices in expectation touch only $o(hD)$ edges in expectation, even when chosen using the graph.

## 5. Taking two vertices from a clique

For a sampled pair $e$ let $c(e)$ count its red completions in the sample, regardless of marks. For every fixed $0<\xi<g$,
$$
\mathbb E\,|\{e\in G\mid c(e)<(g-\xi)D\}|=o(hD). \tag{6}
$$
Here and below membership in a graph means membership in its edge set.

If (6) fails, there are realizations satisfying (3) and the estimates of Section 4 in which a fixed positive multiple of $hD$ edges violate the threshold. Indeed events of probability $o(1)$ contribute $o(hD)$ edges in expectation by convergence in mean. Use the sets from the peeling argument on the graph after the missed triples have been hit. Only $o(hD)$ edges are lost or cross between the sets. Since each retained set has size $(1\pm o(1))D$, for some fixed small $\gamma>0$ at least $\lfloor\gamma r\rfloor$ retained sets each contain at least $\gamma D^2$ violating edges. Take $\gamma<1/4$.

Choose one uniform vertex in each retained set independently. In $\lfloor\gamma r\rfloor$ of these designated sets, independently with probability $b>0$, take both endpoints of a uniform violating edge instead. Choose $b$ sufficiently small depending on $\xi,\gamma$. Each vertex has inclusion probability at most
$$
\frac{1+o(1)}D+\frac{b(1+o(1))}{\gamma D}
\le\frac{1+\xi/(2g)}D.
$$
The expected number of selected edges between different sets is $o(hD)/D^2=o(r)$ by independence. Delete one endpoint of each such edge. Every remaining red triple uses a doubled pair, because all missed triples were hit and no edges remain between sets. Given a chosen doubled pair, the expected number of selected red completions outside its set, even before these deletions, is at most
$$
(g-\xi)(1+\xi/(2g))\le g-\xi/2.
$$
There is no third selected vertex in its own set. The total number selected is at most $(1+\gamma+o(1))r<T$. Thus the expected left side of (3) after the deletions is at least
$$
r-o(r)+b\lfloor\gamma r\rfloor\frac{\xi}{2g},
$$
contradicting (3). This proves (6).

## 6. Two independent choices of representatives

On the **same** sample take a fresh independent choice of outside representatives, producing a graph $H$ with the same deterministic extra marks. We claim
$$
\mathbb E\,|G\setminus H|=o(hD).
$$
By (5) the expected number of vertices with $H$-degree above $2D$ is $o(h)$, so their incident edges in $G$ cost $o(hD)$ in expectation. Ignore also every pair in a missed red triple of $H$, at expected cost at most $3\mathbb E M_H=o(h)$. For any remaining pair in $G\setminus H$, every red completion must be an $H$-neighbor of at least one endpoint. Its red completion count is at most $4D$. Since $g\ge39$, (6) proves the claim.

Conditional on the sample, the two marks of any fixed pair are independent. Averaging over the sample now gives
$$
\frac{(h)_2}{(n)_2}\sum_{e\in\binom V2}\widetilde p(e)(1-\widetilde p(e))
=o(hD).
$$
Here $(m)_j$ denotes the falling factorial. The deterministic extra marks increased the sum of probabilities by at most $\tau\sum p(e)/(1-\tau)=o(nd)$. Consequently
$$
\sum_{e\in\binom V2}p(e)(1-p(e))=o(nd). \tag{7}
$$
In particular the deterministic graph $F=\{e\mid p(e)\ge1/2\}$ satisfies
$$
\sum_{e\in\binom V2}|p(e)-\mathbf1_{\{e\in F\}}|=o(nd).
\tag{8}
$$
Its restriction to the sample differs from $G$ on $o(hD)$ edges in expectation.

We can also transfer the red completion bound to $V$. Conditional on a pair being sampled, its sampled red completion count is hypergeometric, independently of the outside marks, with mean $(h-2)/(n-2)$ times its count in $V$ and variance at most that mean. If the latter count is below $(g-2\xi)d$, the sampled count is below $(g-\xi)D$ with probability $1-o(1)$ for fixed $0<2\xi<g$. Each such pair in $F$ is marked with probability at least $1/2$. Equation (6) therefore leaves $o(nd)$ such pairs in $F$. Letting $\xi$ decrease slowly gives the bound $(g-o(1))d$.

## 7. Recovering the tags on the entire trimmed set

The sample describes $F$ at the required sparse scale. We give the lifting argument because a bound of $o(n^2)$ on edge changes would be insufficient here.

By (5) and (8), sampled degrees in the graph induced by $F$ have expected total absolute deviation $o(hD)$ from $D$. Conditional on sampling a particular vertex, its mean sampled degree is $(h-1)/(n-1)$ times its degree in $F$. Jensen's inequality gives
$$
\sum_{v\in V}|\deg_F(v)-d|=o(nd).
$$
Isolate all vertices of degree above $2d$ by deleting their incident edges. This costs $o(nd)$ edges. Call the resulting graph $F_0$. Its sample still differs by $o(hD)$ edges in probability from the disjoint cliques of Section 4.

An induced path on three vertices means a triple spanning exactly two graph edges. We claim that $F_0$ has $o(nd^2)$ such paths. In its sample first isolate every vertex of sampled degree above $3D$. The additional edits are $o(hD)$ in probability by the sampled degree deviation bound. In the resulting graph the number of induced paths is $o(hD^2)$ in probability. Indeed each such path uses an edited pair relative to the disjoint cliques. A changed pair lies in at most $6D$ such paths since the third vertex must neighbor an endpoint in the resulting graph. The clipped count is bounded by $O(hD^2)$ deterministically, hence has expectation $o(hD^2)$.

Conversely, conditional on the three vertices of any induced path of $F_0$ being sampled, the sampled degree of each of the three vertices is at most two plus a hypergeometric variable of mean at most $(2+o(1))D$ and variance $O(D)$. Uniformly, the chance of clipping any of the three tends to zero. Thus each original path survives in the clipped sample with probability at least $(1-o(1))(h)_3/(n)_3$. This proves the claim.

We now use the path count to find centers in the host. For a vertex $v$ in $F_0$, every missing edge inside its closed neighborhood gives an induced path centered at $v$, and every edge leaving that neighborhood gives one ending at $v$. By the path estimate and the degree deviation estimate, for some $\lambda\to0$ all but $o(n)$ vertices have closed neighborhood size $(1\pm\lambda)d$, at most $\lambda d^2$ internal missing edges and at most $\lambda d^2$ outgoing edges.

Repeatedly choose such a center still present whose closed neighborhood in the remaining graph has size at least $(1-\sqrt\lambda)d$ and remove that neighborhood as a tag. Each removal has at most $\lambda d^2$ missing edges and at most $\lambda d^2$ edges to the rest, by the bounds on the original neighborhood. There are at most $(1+o(1))r$ removals. At termination each remaining good center has lost at least $(\sqrt\lambda-\lambda)d$ neighbors to removed tags, while the sum of the cuts is $O(\lambda nd)$. Hence only $o(n)$ vertices remain, including the exceptional centers. As the maximum degree in $F_0$ is at most $2d$, isolating them costs $o(nd)$ edits. Filling the tags and deleting edges between them also costs $o(nd)$ edits.

The tags therefore have all the asserted sizes and their number is $(1+o(1))r$. Their graph differs from $F$ by $o(nd)$ edges. This and (8) give the first estimate of (1). The completion estimate at the end of Section 6 applies to all but $o(nd)$ same-tag pairs.

## 8. Where the triples go

There are $(1+o(1))nd/2$ same-tag pairs. By (1), outside $o(nd)$ exceptions these have $p(e)=1-o(1)$ and $\sigma_e-p(e)=o(1)$. Put $a_e=\max_J d_J(e)$. The [independent-trials estimate](Sparse.md#8-near-equality-concentrates-the-completions-of-a-pair) gives $\sigma_e-a_e\le8(\sigma_e-p(e))$ when $p(e)\ge1/2$. Hence $a_e=1-o(1)$ and the other retained destinations together contribute $o(L)$ completions. Completions outside the retained parts have total $o(ndL)$ on this source part, so outside another $o(nd)$ exceptions they too contribute $o(L)$ per pair. All tolerances can be taken to zero slowly, uniformly over the source parts.

These good pairs and their chosen destinations already account for $(1-o(1))qL^3/(2r)$ distinct crossing triples. This proves the global assertion without making assumptions about the discarded parts. The [bound on destinations](Destinations.md) limits each destination to at most 60 source parts after discarding $o(e_{21}(Z))$ triples.

Finally, except for at most $2^{-T}\binom{|B|}3$ red triples inherited from Sparse, every red triple in $V$ has its three pair probabilities summing to at least $1-\delta_T$. A red triple meeting three tags uses only pairs with $I(e)=0$. Sum the probabilities of those pairs, counting each at most $n$ times. Equation (1) bounds the resulting number of red triples by $o(n^2d)=o(L^3/r)$.

The companion [Lean file](Erdos161Tags.lean) concerns finite calculations in this argument. The stability theorem, probabilistic estimates and passage from the sample to the host are written proofs.
