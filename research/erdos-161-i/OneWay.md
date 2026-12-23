# One-way red interactions

**Partial results for Erdős 161(i).** No reverse red triples are assumed. Three successive sets of common red receivers are impossible for a sufficiently large source. With two sets the same method forces a blue clique within a logarithmic factor of $t$. Even one set improves the exponent in the [earlier routing bound](Routing.md#2-a-bound-from-just-the-27-vertex-test).

There are also consequences for arbitrary sparse covers. Section 4 excludes many specified patterns simultaneously. [Source rows](SourceRows.md) proves a dichotomy between wide unions of completion lists and small intersections on dense 23-sets. [Two orders](TwoOrders.md) gives the precise remaining Ramsey problem for a strong version of one-way concentration.

## 1. What counts as a layer

For disjoint sets $X,Y_1,\ldots,Y_j$ call $Y_i$ a layer of receivers when all triples consisting of two points of
$$
X\cup Y_1\cup\cdots\cup Y_{i-1}
$$
and one point of $Y_i$ are red. Count a missing red requirement as one error. There are **no** conditions on triples using two points of a later layer and one earlier point. Note that the requirement includes pairs from two different earlier sets. An ordinary directed path of pairwise interactions need not meet it.

Let $A$ be a set of $N$ points in a coloring passing the 26- and 27-point tests of the [local Ramsey question](Cover.md#1-statements-and-quantifiers). They require at least 572 and 650 blue triples, respectively. Take an integer $u\ge 2$. For a sufficiently large absolute constant $C$, each row of the table suffices for a blue $u$-clique **inside** $A$ when $\log_2 N\ge C u^j\log_2(2u)$, with $j$ as indicated. The receivers may depend on $X$ and must be outside $X$.

| Receiver sizes in order | Required for every $X\subseteq A$ of size | Further conditions | $j$ |
|---|---:|---|---:|
| $3,3,2$ | 18 | At most 8 errors in total | 1 |
| $3,3$ | 20 | At most 20 errors in total | 2 |
| $4$ | 23 | No errors and at least three red triples within the four | 3 |

For the last row there is a convenient alternative. If the whole host has no blue $t$-clique, it suffices to have at least $2^{C_0 t\log_2(2t)}$ common red receivers of all pairs of each $X$, for a suitable absolute $C_0$. Indeed the four required receivers then exist by Section 2. The first two rows use only the 26-test.

Consequently, at $N\ge 2^{c t^2}$ for fixed $c>0$ and large $t$, the first case contradicts the absence of a blue $t$-clique. The second forces a blue clique of size $\Omega_c(t/\sqrt{\log t})$ and the third one of size $\Omega_c((t^2/\log t)^{1/3})$.

All three statements allow exceptions. For the respective size $a=18,20,23$ we need the indicated receiver condition only for $a$-sets having **at most 420, 420, 510 blue triples**, respectively. Even among those we allow up to $N^{-1/10}$ of **all** $a$-sets to fail.

## 2. The tree and the counts

A configuration with $j$ core points and $l$ leaves requires every triple touching any core point to be red. Only triples entirely in the leaves are unspecified.

We use the following form of [binary-tree routing](Routing.md#2-a-bound-from-just-the-27-vertex-test). For $1\le j\le3$ and $3\le l\le12$, a set of size at least $2^{D u^j\log_2(2u)}$ contains this configuration or a blue $u$-clique, where $D$ is absolute. To recall the proof, insert points one at a time into a binary tree using a common pool. At a stored point $x$, for the arriving point $y$, take the red branch if at least a $1/(2u)$ fraction of the remaining pool forms red with $xy$, otherwise blue. Keep only the pool points giving that color. Store at an empty node, or together in a terminal bin after $j$ red decisions. Each later point at that exit survived the earlier restriction. Thus $u$ blue decisions would give a blue clique, and $l$ points in a terminal bin give the configuration with its red ancestors. With neither outcome, the recursion $B(i,b)=1+B(i-1,b)+B(i,b-1)$, $B(0,b)=l-1$, $B(i,0)=0$ for $i>0$, gives fewer than $l\binom{u+j}j$ insertions. Each costs a factor at most $2(2u)^j$ after removing one point, proving the bound.

In particular any $2^{D t\log_2(2t)}$ points without a blue $t$-clique have four points supporting three red triples. Use $j=1$, $l=3$. We will also use the counting version. In a set of size at least $M=\lceil 2^{D t\log_2(2t)}\rceil$, four independent uniform draws form four distinct points of this kind with probability at least $M^{-4}$. Double count over $M$-subsets, using $(v)_4/v^4\ge(M)_4/M^4$ in a set of size $v\ge M$.

Write $E(a,b)=a\binom b2+\binom b3$. Adding $b$ receivers to $a$ points costs at most $E(a,b)$ additional blue triples plus the number of errors. The same expression bounds the number of unrestricted triples with at least two positions inside a copied role of size $b$ and $a$ positions outside. In the source we count only those unrestricted triples and those entirely among the leaves.

* **Three layers.** Use one core role copied six times and twelve leaves. At most $\binom{12}3+E(12,6)=420$ source triples are blue. Adding the layers gives at most
$$
420+E(18,3)+E(21,3)+E(24,2)+8=571<572.
$$
* **Two layers.** Use two core roles copied four times each and twelve leaves. At most $\binom{12}3+2E(16,4)=420$ source triples are blue. The total is at most
$$
420+E(20,3)+E(23,3)+20=571<572.
$$
* **One layer.** Use three core roles copied four times each and eleven leaves. Require at least three red triples inside each group of four copies. At most
$$
\binom{11}3+3\left(19\binom42+1\right)=510
$$
source triples are blue. With the four receivers as in the table the total is at most
$$
510+23\binom42+1=649<650.
$$

The receivers are chosen **after** all role copying, on the entire resulting set. In particular two copies of the same role must also form red triples with each receiver except where errors are explicitly allowed. Just finding common receivers for the smaller, uncopied configuration would not ensure this.

## 3. Why the copied configurations occur often enough

Assume there is no blue $u$-clique inside $A$. Use the configuration for the relevant row of Section 2. Put $s=\lceil 2^{D u^j\log_2(2u)}\rceil$. Every $s$-subset of $A$ contains an ordered instance, so the probability $p$ of a successful ordered instance in independent uniform draws from $A$ is at least $s^{-(j+l)}$. Indeed at least one ordered placement works per $s$-subset, and the correction for distinctness is as in the four-point count. Take $C$ large enough that $p\ge N^{-1/10000}$, and, in the one-layer case, $M\le N^{1/100000}$. For the source copies use $M=\lceil2^{D u\log_2(2u)}\rceil$ with $u$ in place of $t$ in the four-point count, since we assumed $A$ has no blue $u$-clique.

Copy one core role at a time. At each step require the constraints of the previous configuration on every choice of one copy, retaining all previous internal requirements. For now permit coincidences between different copies of a role when there is no internal condition. Conditional on the other positions let $x$ be the fraction of possible values that work in the old role. If the old success probability is $p_0$ then $\mathbb E x=p_0$. Without an internal requirement on the new role, $b$ copies work with probability $\mathbb E x^b\ge p_0^b$.

For the one-layer case restrict to $x\ge p_0/2$. If $Np_0/2\ge M$, the four-point argument applied to the eligible values gives success probability at least
$$
M^{-4}\mathbb E[x^4\mathbf 1_{\{x\ge p_0/2\}}]\ge M^{-4}(p_0/2)^4.
$$
This uses $\mathbb E[x\mathbf 1_{\{x\ge p_0/2\}}]\ge p_0/2$. Over three steps the lower bound is $p^{64}(2M)^{-84}$, which is at least $N^{-1/50}$ for large $N$. The same is true at each intermediate step, justifying $Np_0/2\ge M$ throughout. In the other cases the lower bounds $p^6$ and $p^{16}$ also suffice.

Collisions among the at most 23 sampled positions have probability at most $253/N$. The allowed exceptional source sets cost at most $N^{-1/10}$ unconditionally before requiring success. Thus a successful distinct placement exists outside the exceptions. Section 2 contradicts the local test, proving the bounds.

## 4. Avoiding many specified one-way interactions at once

This part uses the absence of a blue $t$-clique and only the 26-test. Start with any set $U$ of size $w\ge 2^{c t^2}$, for a constant $c>0$. Specify $q$ ordered triples of disjoint receiver sets, of sizes either $(3,3,2)$ or $(4,4,4)$. Each triple of sets is one test. Different tests can overlap. A source pair passes if it lies outside the three sets and **all** successive layer requirements hold starting with that pair. In particular the definition checks a triple with one source point, one earlier receiver and one later receiver, without imposing the opposite direction. Let $F$ be the graph of passing pairs for a test.

Write $q_0$ for the number of tests of size $(3,3,2)$. There are constants $c_1,c_2>0$ such that if
$$
1\le q,\qquad q(q_0+1)\log_2 t\le c_1 t,
$$
then some subset of $U$ of size at least $\lfloor 2^{c_2 t/(q(q_0+1))}\rfloor$ has **no passing pair** for any test. Here $c_1$ can be chosen small relative to $c_2$. In particular this allows order $t/\log t$ tests of size $(4,4,4)$ alone.

To see this, use the [simultaneous avoidance proof](Returns.md#3-many-specified-return-patterns-at-once) with the following graphs in place of the return tests.

* For $(3,3,2)$ take twelve leaves forming a clique in $F$. The centers joined to all leaves in $F$ and giving red with every leaf pair cannot contain a six-clique of $F$. Indeed these 18 points would have the first configuration of Section 2 and all the receiver requirements, giving the contradiction even with zero errors.
* For $(4,4,4)$ take eleven leaves forming a clique in $F$, defining centers as above. There cannot be three centers, **even without center-center adjacency**. Indeed the source has 14 points. Besides the triples entirely among the leaves, count all triples on the eventual 26 points using at least two of the three centers as unrestricted. Every other required crossing is red because each individual center is joined to all leaves. The blue upper bound is
$$
\binom{11}3+E(23,3)+E(14,4)+E(18,4)+E(22,4)=571 .
$$

For precision, in that proof set $T=\lfloor w^{1/(100(q_0+1))}\rfloor$. Restrict to abundant center sets only for the first kind of test. This finishes each such test at most once by reducing it to a six-clique-free graph. The remaining set $V$ has size at least $w^{0.84}$. A uniform sample of size $T$ has at most $q_0 T^{-3}+2q T^{12}/|V|=o(1)$ expected occurrences of one center and its leaves in unfinished graphs. On a sample avoiding these occurrences there are fewer than $14t$ insertions per test in the [separate color chains](Returns.md#routing-one-color-at-a-time). The same two pool-size estimates there now apply unchanged.

**Application to arbitrary sparse covers.** Take $U,S$ from the [target set theorem](TargetSets.md#1-statement). Choose tests even after seeing them. Besides the first conclusion, there is a subset avoiding all the tests on which all pairs send red to the **same** receiver in $S$, of size at least
$$
\left\lfloor\frac{c_3 t}{(q_0+1)\log_2 t}\right\rfloor
$$
by the second color-chain estimate, where $c_3>0$ can depend on the target-set constants. All pairs still hit the prescribed number of separated groups. Thus no collection of the indicated size can account for all pairs of this source by these successive one-way interactions.

This says nothing against a single layer sending only from its source, with no further layers overlapping it. [The next argument](SourceRows.md) treats the union of lists in that case.

[Lean](Erdos161OneWay.lean) checks the source and layer bounds, the separated-center count, the copying arithmetic for [two orders](TwoOrders.md) and the packet deletion estimate for [source rows](SourceRows.md). The routing, probability and asymptotic arguments are written proofs. After building Erdos161Returns.olean, run

~~~sh
lake env lean -o Erdos161OneWay.olean Erdos161OneWay.lean
~~~

