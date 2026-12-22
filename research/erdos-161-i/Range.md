# How strong must the weighted test be?

**A partial result for Erdős 161(i).** This is a written proof. It uses the definitions of the [Lean-verified test](Links.md#almost-all-the-weight-fails-at-one-size). The construction and estimates below have not been formalized in Lean.

The test measures how rarely two vertices extend a monochromatic set together, among vertices that each extend it individually. The parameter $D$ controls how small a fraction counts as rare. Here are two results about its range.

* There is an absolute $h>0$ such that for all sufficiently large $k$ there is a coloring on $N=2^{k^3}$ vertices that satisfies the weighted condition in **both colors on every subset of size at least $2^{90k^2}$**, simultaneously for **every integer $2\le D\le 2^{hk}$**. Yet the coloring contains a monochromatic set of size $\lfloor k^{3/2}/2\rfloor$.
* A jump at zero for triples is equivalent to being able to do the following for **every** positive integer $C$ and every $A,K$. Find $k\ge\max(2,K)$, $n\ge 2^{Ak^2}$ and a coloring satisfying the weighted condition in both colors for the single value $D=2^{Ck}$. Here we only test the entire coloring.

The first assertion uses one small constant in the exponent, $h=10^{-44}$. The second requires arbitrarily large constants. That gap remains open.

## 1. The counting argument for the second assertion

Write $L(T)$ for the number of single extensions, $Q_T$ for the set of ordered pairs extending $T$ together, and $M_r=\sum_T L(T)^{2k-r}$, with the sum over $r$-cliques in one specified color. Write $P_r$ for the same sum over just those cliques with $D^k|Q_T|\ge L(T)^2$. The weighted condition asks that some $1\le r<k$ have

$$
M_r\ge n^{2k}(16D^k)^{-4kr},\qquad
P_r<(16D^k)^{-k}M_r.
$$

A jump supplies the colorings by [the Lean result](Erdos161Links.lean) `Link161.jump_iff_tests`. Conversely suppose both colors meet the condition at $D=2^{Ck}$. For each color use its own $r$ and put $q=2k-r$. Count ordered monochromatic $2k$-tuples of distinct vertices in that color by exposing the first $r$ vertices, then taking disjoint pairs and possibly one singleton. Ignoring disjointness gives an upper bound

$$
r!\sum_T |Q_T|^{\lfloor q/2\rfloor} L(T)^{q\bmod 2}
\le r!\left(P_r+D^{-k\lfloor k/2\rfloor}M_r\right)
\le 2\cdot 2^{-Ck^3/3} n^{2k}.
$$

Here $r!M_r\le n^{2k}$ and $\lfloor k/2\rfloor\ge k/3$ for $k\ge2$.

If there were no jump, some integer $B\ge1$ would give $R_3(d,d)\le 2^{Bd^2}$ for every $d$. Take $A=4B$ and $C=30(B+1)$. For $d=2k$, the [incidence count](README.md#why-counting-suffices) gives one color with at least a $2^{-8(B+1)k^3}$ fraction of all $2k$-sets. There are at least $n^{2k}/2$ ordered distinct tuples for large $k$, since $n\ge 2^{4Bk^2}$. Taking $K$ sufficiently large contradicts the upper bound.

## 2. The coloring

The rest proves the first assertion. Fix

$$
\theta=10^{-4},\quad \eta=10^{-30},\quad
\lambda=\eta\theta/100,\quad h=\lambda\theta^2.
$$

Let $r$ be the largest even integer at most $\theta k$, $q=2k-r$, and $p=2^{-\lambda k}$. All asymptotic estimates below are as $k\to\infty$ with these constants fixed.

Use a set of roles $[r]=\{1,\ldots,r\}$. Choose $r$ binary words of length $r$ with every two differing in at least $r/3$ positions. Independent fair bits achieve this with positive probability by a binomial tail bound and a union bound over pairs.

Assign labels independently to unordered pairs of vertices.

* With probability $p$ give a pair label $R$ and assign its two endpoints uniformly random distinct roles. Write $R_{ij}$ when the endpoints in the indicated order have roles $i,j$. Give label $B$ with the same probability and convention.
* Otherwise pick a uniformly random arrow direction, a uniformly random type $u$ or $v$, and a uniformly random index $i\in[r]$. Write $u_i$ or $v_i$ with its arrow.

For an edge $e$ of type $R$ or $B$ with roles $a,b$, let $F(e)$ be the set of coordinates where words $a,b$ differ. For an arrow of index $j$, let $F(e)$ be the indices of parity opposite to $j$. Always $|F(e)|\ge r/3$.

Force a triple to be red whenever one of the following holds.

1. All three edges have type $R$ and at each vertex its two incident edges give it the same role.
2. An edge $R_{ij}$ has arrows $u_i,u_j$ from its respective endpoints into the third vertex.
3. Two $B$ edges have the same role at their common vertex and the same role at their two other endpoints. The opposite edge has type different from $B$.
4. Two arrows $v_i$ of the same index point into one vertex and the opposite edge has type $B$.
5. Two arrows $v_i$ of the same index point out of one vertex and the opposite edge $e$ satisfies $i\in F(e)$.

Force blue by the rules obtained by swapping $R,B$ and $u,v$. These lists are disjoint. In particular rule 2 needs two distinct indices, while the opposite rule 4 needs equal indices. A pair of arrows into one vertex cannot also point out of one vertex. Give every remaining triple an independent fair color.

These rules create many $R$ cliques with large sets of single extensions. The intended extensions receive arrows from every vertex in the clique. Two typical extensions force a blue triple and so cannot extend the red clique together.

## 3. Two typical extensions cannot work together

We state the argument for red. Allow a red clique $T$ of size between $0.99r$ and $r$. This slack will let us discard a few vertices in the probability estimate. Suppose at most $\eta r^3$ internal triples of $T$ are not forced red. Call a vertex $y\in U(T)$ good if

* fewer than $r/100$ edges from $y$ to $T$ have type $R$ or $B$, and
* at most $\eta r^2$ triples with $y$ and two vertices of $T$ are not forced red.

**Claim.** No pair of good vertices belongs to $Q_T$.

Fix a good extension $y$. Any subset $S$ of $T$ of size at least $r/200$ contains 2,048 vertices with all their internal triples and all their pairs with $y$ forced red. Indeed a uniform sample of that size has expected number of exceptions at most

$$
\eta\big((2048\cdot200)^3+(2048\cdot200)^2\big)<1.
$$

Here an exceptional $j$-set is included with probability at most $(2048/|S|)^j$ for a sample from $S$.

Consider edges joining a good $y$ to $T$.

* Fewer than $r/200$ can be $u$ arrows pointing out of $y$. Two such arrows cannot give a forced red test.
* Fewer than $r/100$ can be $v$ arrows pointing into $y$. Otherwise restrict to at least $r/200$ with one parity of index, and take the sample above. Rule 5 at another vertex cannot apply since the opposite arrow would have the same parity. Thus each pair in the sample requires rule 4, making all internal edges $B$. An all-$B$ triangle cannot be forced red.
* Fewer than $r/200$ can be $v$ arrows pointing out of $y$. Otherwise the sample forces a single common index $i$ by rule 5, with $i\in F(e)$ on every internal edge. Among 2,048 vertices there is a triangle of a single edge type from $R,B,u,v$. Indeed, take a vertex and its largest single-type neighborhood. If there is no triangle of that type, the neighborhood uses one fewer type. Iterating gives at least 511, then 170, then 84 vertices, leaving just one type. An all-$R$ forced red triangle would need three roles pairwise separated at the same binary coordinate $i$, which is impossible. Neither all-$B$ nor all-$u$ can be forced red. In an all-$v$ triangle all indices have parity opposite to $i$, ruling out rule 5 as well.

Thus more than $0.96r$ vertices $t$ have an arrow $u_{i_t}$ from $t$ to $y$. On this set a forced red pair test requires an $R$ edge with roles exactly $i_t,i_{t'}$. Discard vertices missing more than $0.01r$ such neighbors among the other vertices of this set. At most $200\eta r$ are discarded by counting missing pairs. More than $0.95r$ vertices remain.

On the remaining vertices the indices $i_t$ are distinct. Indeed if two agree and their edge is $R$, blue rule 4 fires at $y$. If the edge is not $R$, take a common matched neighbor in the set. Its two $R$ edges give it the same role and assign equal roles to the two vertices, so blue rule 3 fires inside $T$.

For two good extensions $y,z$, the remaining vertex sets overlap on more than $0.90r$ vertices. At each such $t$ the two assigned indices agree, since there is a neighbor whose $R$ edge matches both assignments at $t$. These common indices are distinct and hit $F(yz)$. At one such $t$, blue rule 5 forces $tyz$ blue, proving the claim.

## 4. A rare configuration

Take an ordered list of $2k$ distinct vertices. Call it successful in red if the first $r$ vertices are a red clique $T$ and each of the $q/2$ successive ordered pairs in the remaining positions belongs to $Q_T$. We will need the following robustness property.

**After deleting any fixed set of at most $0.001r$ positions, the probability that all remaining required triples are red is at most $2^{-20hk^3}$.** For this estimate discard a whole extension pair if either endpoint is deleted. Write $T'$ for the remaining base.

Condition on the pair labels inside $T'$. If more than $\eta r^3$ internal triples are not forced red, either some is forced blue or independent fair colors cost at least $\eta r^3$ bits. Thus the probability is at most $2^{-\eta r^3}\le 2^{-20hk^3}$ for large $k$.

Otherwise expose the internal colors, continuing only if $T'$ is red. For a fresh vertex $y$, the probability that it extends $T'$ but fails to be good is at most

$$
2^r(2p)^{r/100}+2^{-\eta r^2}.
$$

The first term is a union bound for many $R,B$ edges. For the second, after revealing the new pair labels, each test that is not forced red costs an independent fair coin or makes extension impossible. By Section 3 at least one endpoint in every surviving pair must fail to be good. The variables used for different pairs are independent given the internal data. Thus the probability per pair is bounded by twice the displayed expression, which is at most $2^{-50hk^2}$ for large $k$. Indeed $\lambda\theta/100=100h$ and $\eta\theta^2>100h$. More than $0.99k$ pairs remain, giving the claimed bound.

## 5. Uniformity over all large subsets

For a subset $W$ of size $m\ge 2^{90k^2}$, let $X_W$ be the number of successful ordered lists divided by the number of ordered lists of $2k$ distinct vertices in $W$. With probability tending to one,

$$
X_W\le 2^{-6hk^3}
$$

for every such $W$ in both colors. Here is a moment argument that accounts for overlaps between lists.

Independently sample $t=mk$ lists uniformly with replacement, each list having distinct entries. The probability all succeed, averaged over the coloring too, is $\mathbb E[X_W^t]$. Before drawing each list reveal all pair labels and triple coins internal to earlier lists. Mark every pair of vertices used together in any earlier list. At most $t\binom{2k}2$ pairs are marked.

Set $s=\lceil 10^{-4}r\rceil$. The conditional probability of at least $s$ vertex-disjoint marked pairs in the next list is at most

$$
\left(\frac{(2k)^2\,2t\binom{2k}2}{(m-2k)^2}\right)^s
\le 2^{-20hk^3}
$$

for large $k$. This counts choices of $s$ pairs of positions, their ordered images among marked pairs, and the probability of those $2s$ specified images. The base is $O(k^5/m)$.

Otherwise take a maximal matching of marked pairs inside the new list and delete its endpoints. At most $2s\le 0.001r$ positions are deleted, leaving no marked pair. The deletion depends only on the lists. No surviving pair, and therefore no surviving triple, was exposed in an earlier list. Conditional on the revealed history and the list of vertices, all the surviving labels and coins still have their original independent distributions. Section 4 gives a conditional success bound $2^{-20hk^3}$ for each such list. Thus

$$
\mathbb E[X_W^t]\le (2\cdot 2^{-20hk^3})^t,
\qquad
\Pr[X_W>2^{-6hk^3}]\le 2^{-(14hk^3-1)mk}.
$$

For each $m$ there are at most $N^m=2^{k^3m}$ choices of $W$. Summing over $m$ and both colors tends to zero.

## 6. Many single extensions

We also need a lower bound on $M_r$ throughout every such $W$. With probability tending to one, for any two disjoint sets of size at least $H=2^{k^2}$, the density of each specified ordered pair label between them is at least half its probability. For sets of sizes $a,b$ and a label of probability $\pi$, a binomial lower tail gives failure probability at most $\exp(-\pi ab/8)$. Use $ab\ge H(a+b)/2$, at most $N^{a+b}$ choices of sets, $O(r^2)$ labels, and $\pi\ge p/r^2$ for large $k$.

Fix a labeling with that property. Divide $W$ into $r+1$ parts each of size at least $m/(2r+2)$. Use parts $1$ through $r$ for the corresponding roles of an $R$ clique. Use the last part for extensions. Keep a set of candidates in each unused part. At step $i$ select a vertex in part $i$ having

* at least a $p/(2r^2)$ fraction of candidates of label $R_{ij}$ in every later role part $j$, and
* at least a $1/(16r)$ fraction of candidates reached by $u_i$ arrows in the last part.

For each later part fewer than $H$ vertices can fail its requirement, by the density property. Keep only the candidates with the required label. At every stage the smallest candidate set has size at least

$$
\frac{m}{2r+2}\left(\frac{p}{2r^2}\right)^r
\ge 2^{(90-\lambda\theta-o(1))k^2},
$$

so at least half the current part can be selected. There are at least

$$
\left(\frac{m}{4r+4}\right)^r
\left(\frac p{2r^2}\right)^{\binom r2}
$$

distinct cliques. Their vertices are in specified parts, so no permutation factor is needed. Each has at least $\frac{m}{2r+2}(16r)^{-r}$ single extensions, by rule 2. Consequently

$$
M_r\ge m^{2k}2^{-\lambda k\binom r2-O(k^2\log k)}\ge m^{2k}2^{-hk^3}.
$$

The last step uses $\lambda k\binom r2\le hk^3/2$. The blue calculation uses $B$ and $v$.

## 7. Putting the estimates together

Take any $2\le D\le 2^{hk}$. The lower bound of Section 6 is stronger than required, since $4kr\log_2(16D^k)\ge 4k^2 r\ge hk^3$. We check the upper bound on the passing weight $P_r$.

Cliques with $L(T)\le m^{0.9}$ contribute at most $m^{r+0.9q}\le m^{2k}2^{-9k^3}$ in total. For a passing clique with larger $L(T)$, we have $|Q_T|\ge 2^{-hk^2}L(T)^2$. Among $q/2$ independently sampled ordered pairs from $Q_T$, the probability any two pairs collide is at most

$$
4\binom{q/2}2\frac{L(T)}{|Q_T|}\le 2k^2\,2^{hk^2}m^{-0.9}=o(1).
$$

One fixed pair excludes at most $4L(T)$ other ordered pairs. Thus each such clique, in just one fixed ordering, accounts for at least $\tfrac12 2^{-hk^3}L(T)^q$ successful lists. Section 5 then gives

$$
P_r\le m^{2k}\left(2^{-9k^3}+2^{1-5hk^3}\right)
< 2^{-hk^3-4k}M_r\le(16D^k)^{-k}M_r.
$$

All estimates hold simultaneously for the indicated range of $D$.

Finally, with probability tending to one the same random coloring contains a large red clique. Use $d=\lfloor k^{3/2}/2\rfloor$ successive disjoint blocks of size $\lfloor N/d\rfloor$, choosing one vertex per block. Require every pair to be a $u_1$ arrow from the earlier choice to the later choice and every triple to be red. These triples get fair colors, because $1\notin F(u_1)$. When $j<d$ choices have been made, a fresh candidate succeeds with probability at least

$$
(8r)^{-j}2^{-\binom j2}\ge 2^{-k^3/4}
$$

for large $k$. Test only candidates of the current block against the previous choices. The trials in that block are conditionally independent, and the sum of the step failure probabilities is at most $d\exp(-\lfloor N/d\rfloor 2^{-k^3/4})=o(1)$. This event and the two uniform estimates therefore hold together with positive probability.

The example shows that the weighted condition can hold up to an exponential cutoff while large cliques survive. Section 1 explains why obtaining the condition for arbitrarily large coefficients in the exponent would settle the remaining endpoint.
