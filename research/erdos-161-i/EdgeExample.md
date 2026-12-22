# How few exceptional edges could suffice?

This is a **conditional construction**. It shows why improving the exponent 2 in the [second edge bound](Edges.md#1-what-is-forced) by any fixed positive amount would have a substantial consequence for ordinary off-diagonal Ramsey numbers.

## 1. Claim

Suppose there is **no** constant $C$ with $R_3(4,u)\le2^{Cu^2}$ for all sufficiently large $u$. In other words, for arbitrarily large fixed exponents there are arbitrarily large $u$ admitting triple colorings of that exponential size with no red four-clique and no blue $u$-clique.

Fix any $K>1$, any cutoff $0<\delta<1$, any $0<\epsilon<1$ and any required exponent $D>0$. Under that hypothesis, for arbitrarily large $t$ there are examples on $n\ge2^{Dt^2}$ vertices satisfying all the following conditions.

* Every red triple contains an edge of a graph $G$ of density at most $K/t$.
* Every set of $15\le v\le28$ vertices contains at least $\max(39v-582,78v-1456)$ blue triples.
* There is no blue $t$-clique.
* The graph $J$ consisting of edges of $G$ with fewer than $(1-\delta)n$ red completions has density $\Theta_{K,\delta,\epsilon}(t^{-2+\epsilon})$.

In particular even an unconditional bound $\Omega(t^{-2+\rho})$ on the required density of $J$ for any fixed $\rho>0$ at fixed $K>1,\delta$ would imply the quadratic-exponent upper bound on $R_3(4,u)$. Choose $\epsilon<\rho$ in the construction. The hypothesis of the construction is unproved, so the claim supplies no unconditional counterexample.

## 2. The coloring

Choose an integer $L$ with $1/L<\min(\delta,1-\delta)$. Put $\theta=(1-1/K)/4$. Fix an integer $h>1+8/\epsilon$ and then an integer $C_*>Lh/\theta$. Take $t=C_*u$. Make
$$
b=L\lceil t/(LK)\rceil
$$
groups, partitioned into $L$ equal batches. For large $u$ we have $t/K\le b\le(1-3\theta)t$. Divide each group into $M$ equal tags where $M$ is the smallest even integer at least $t^{1-\epsilon}$. Each tag carries a copy of the hypothesized coloring on $m\ge2^{DC_*^2u^2}$ vertices. There are $n=bMm$ vertices. The graph $G$ consists of all within-group pairs.

Use the following rules, according to how many groups the triple meets.

* **One group.** Inside a tag keep its given coloring. Three distinct tags give blue. Orient tag pairs by any tournament. A pair in tag $X$ and a vertex of another tag $Y$ give blue exactly when $X\to Y$.
* **Three groups.** Give blue.
* **Two groups in different batches.** Give red exactly when the two vertices in the repeated group belong to distinct tags.
* **Two groups in the same batch.** Use the random rule below.

Within each batch orient the group pairs by any tournament. For each arrow $A\to B$ and each tag $X$ of $A$, independently draw a uniform perfect matching of the $M$ tags in $B$. Independently retain each matching edge with probability $p=t^{-\epsilon/2}$. Call the resulting matching $P_{X,B}$.

For this arrow give red in exactly the following two situations.

1. Two vertices are in $X$ and the third is in a tag of $B$ that is not incident to $P_{X,B}$.
2. One vertex is in $X$ and the other two occupy distinct tags of $B$ joined by $P_{X,B}$.

This completes the rule. Every red triple uses a within-group pair. The density of $G$ is $(Mm-1)/(n-1)<1/b\le K/t$. Two vertices from different tags in the same group have at least $(1-1/L)n$ red completions, while a pair inside one tag has at most $n/L$ red completions. Therefore $J$ consists exactly of the within-tag pairs and has density $(m-1)/(n-1)=\Theta(1/(bM))$.

## 3. The fourteen counts hold for every matching outcome

Write $H(r)=\binom r3$ and $C(r)=\binom r2$. Among $r$ occupied positions in one tag the number of blue triples is at least
$$
\lambda(r)=
\begin{cases}
0 & r<4,\\
1 & r=4,\\
\lceil 3H(r)/10\rceil & r\ge5.
\end{cases}
$$
Every five-set needs three blue triples since each blue triple covers only two of its five four-sets. Average over five-sets. The separate value at four is needed.

In a single batch of $w$ selected vertices write $r_1\ge\cdots\ge r_\ell>0$ for the tag sizes in nonincreasing order. A starting count for blue triples is
$$
Q(\mathbf r)=\sum_i\left[\lambda(r_i)+r_i C\left(\sum_{j>i}r_j\right)\right].
$$
It counts the internal bounds, all triples on three distinct tags, and for each pair of tags of sizes $a,b$ the smaller of $C(a)b$ and $aC(b)$. For each tag pair at least one direction of the repeated-tag triples is blue by the coloring rules. Triples on three distinct tags only need correction for retained matching edges.

Consider one such retained edge between tags of loads $y,z$ in $B$, with source tag $X$ of load $x$ in $A$. We need consider only positive loads. It loses $xyz$ blue triples from the starting count. But both directions of repeated-tag triples between $X$ and either endpoint are now blue. Relative to the starting count the two gains are
$$
\frac{xy(\max(x,y)-1)}2+\frac{xz(\max(x,z)-1)}2.
$$
Each tag pair pays this gain at most once by the matching property and orientation. The net loss is at most $x(y+z)/2$, using $2yz\le y^2+z^2$. It is nonpositive when one load is at least twice the sum of the other two plus two. The latter assertion follows directly from the display, or by the [finite check](check_batches_edges.py) on $x+y+z\le28$.

If the selected vertices lie in one batch, we may therefore subtract from $Q$ at most
$$
\left\lfloor\frac{C(w)-\sum_i C(r_i)}2\right\rfloor.
$$
When $r_1\ge2(w-r_1)+2$, every correction involving the largest tag is nonpositive. Then we may also use the smaller upper bound $\lfloor(w-r_1)^2/4\rfloor$ on the loss, by counting pairs outside that tag.

If several batches are occupied, each batch with $w$ vertices has $v-w\ge1$ outside vertices. Each within-batch pair from distinct groups gives blue with every such vertex by the three-group rule. These triples more than pay for the possible loss of one half per affected pair above. Separately, a within-tag pair gives blue with every outside vertex. Thus a valid contribution from this batch is
$$
Q(\mathbf r)+(v-w)\sum_i C(r_i).
$$
The contributions are disjoint over batches. Additionally all triples meeting three distinct batches are blue.

The [integer script](check_batches_edges.py) checks all 18,459 nonempty integer partitions of sizes through 28 as tag loads. For multiple batches it minimizes each batch contribution at fixed size and then tries every partition of the total into at least two batch sizes. It even allows more than $L$ batches. These are the minimum margins of the lower estimates over the required blue counts.

| $v$ | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| One batch | 95 | 81 | 69 | 60 | 55 | 55 | 60 | 70 | 62 | 42 | 27 | 18 | 16 | 20 |
| Several batches | 88 | 70 | 59 | 48 | 45 | 42 | 48 | 54 | 47 | 24 | 12 | 0 | 0 | 0 |

## 4. Ruling out a blue clique in the construction

We use two events, each holding with probability tending to one over the matchings.

**Few groups with a repeated tag.** In a blue clique a group can repeat at most one tag by its internal tournament. For $h$ such groups in a common batch, specify a repeated tag in each. For every group arrow $A\to B$ among them the specified tag of $B$ must be incident to the retained matching of the specified tag of $A$. Otherwise a repeated pair from $A$ gives red. These events have probability $p$ each and are independent across the group pairs. The union bound is at most
$$
(bM)^h p^{\binom h2}\le O_h(t^{2h-\epsilon h(h-1)/4})=o(1).
$$
Consequently fewer than $Lh$ groups can repeat a tag in any blue clique. Each repeated tag has fewer than $u$ vertices there. Thus a blue $t$-set would occupy at least $t-Lhu>(1-\theta)t$ distinct tags. Discard the groups represented by just one distinct tag, losing at most $b$ tags. There remain at least $2\theta t$ tags in groups represented by at least two distinct tags. These groups must lie in a common batch, because a pair from distinct tags of one group forms red with every vertex of another batch.

**No such large selection of distinct tags.** Fix a selection of tags in one batch, using $s_A\ge2$ in each occupied group $A$, with total $2\theta t\le S=\sum_A s_A\le t$. For each arrow $A\to B$ among these groups and each selected tag $X$ of $A$, the matching $P_{X,B}$ must have no edge between selected tags of $B$.

For a given target set of $s=s_B$ tags, expose successive partners of still unmatched selected tags for $\lfloor s/2\rfloor$ steps. At step $j$ starting at zero, at least $s-2j-1$ other selected tags remain unmatched. Conditional on the whole history, the chance of a retained edge to one of them is at least $p(s-2j-1)/M$. The sum of these numerators without $p$ is $\lfloor s^2/4\rfloor\ge s^2/8$. Thus the chance of avoiding all retained internal edges is at most $\exp(-ps^2/(8M))$.

Independence across the ordered group pairs and source tags bounds the chance of the specified selection by
$$
\exp\left(-\frac{p}{8M}\sum_{A\to B}s_A s_B^2\right).
$$
Here the sum is at least $2\sum_{A<B}s_A s_B=S^2-\sum_A s_A^2\ge S(S-M)$, since each $s_B\ge2$ and every unordered group pair has one direction. As $M=o(t)$, the probability is at most $\exp(-\Omega_\theta(t^{1+\epsilon/2}))$. There are at most $t(bM)^t=\exp(O(t\log t))$ selections. Their union bound tends to zero.

The two events together exclude a blue $t$-set. This proves the conditional construction. Run the finite verification with

~~~sh
python check_batches_edges.py
~~~

The random matching argument, the Ramsey implication and the reduction to the table are written proofs.
