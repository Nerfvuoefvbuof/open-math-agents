# Restrictions on red triples going in both directions

In the [small target set theorem](TargetSets.md), every source pair has red receivers in several groups. Can the receivers also send many red triples back to both endpoints? We give two restrictions that use the **absence of a blue clique of size $t$**.

* If one direction stays dense in all sufficiently large subsets, then in the opposite direction the average density of four-cliques in the link graphs tends to zero. This rules out the mechanism of the [earlier example](RowObstruction.md), even if its internal triples are changed.
* In arbitrary colorings, a growing number of specified configurations with many red triples in both directions can all be avoided on a large source clique. The configurations may be chosen after seeing the target set.

These results are partial. They require only the local count of at least 572 blue triples on each 26-set, together with the absence of a blue $t$-clique.

## 1. Three forbidden configurations

For a set $Y$ of receivers, let $D_x[Y]$ join $z,w\in Y$ when $xzw$ is red, for $x\notin Y$. Define a graph $F_Y$ on the host. A pair $xy$ belongs if

1. $x,y\notin Y$ and $xyz$ is red for **every** $z\in Y$,
2. each of $D_x[Y]$ and $D_y[Y]$ has at least the number of red pairs in the table.

| Size of $Y$ | Required red pairs per endpoint | Extra requirement on $Y$ |
|---|---|---|
| 8 | 23 of 28 | None |
| 9 | 27 of 36 | Three parts of three with all 27 transversal triples red |
| 10 | 39 of 45 | None |

The red pairs can differ between endpoints. These are tests of the actual colors. No graph cover is needed to define them.

Consider twelve leaves forming a clique in $F_Y$. Call a point a center for them if it is adjacent in $F_Y$ to all twelve and forms a red triple with each pair of leaves.

* For $|Y|=8$ the centers contain no six-clique in $F_Y$. Otherwise the 18 source points and eight receivers have at least
$$
8\binom{18}2+23\cdot18+6\binom{12}2=2034>2028
$$
red triples, violating the 26-test.
* For $|Y|=9$ the centers contain no five-clique in $F_Y$. The corresponding lower bound is
$$
9\binom{17}2+27\cdot17+5\binom{12}2+27=2040>2028 .
$$

For $|Y|=10$ use **thirteen** leaves instead, with the same definition of a center. There cannot be $t$ centers, regardless of adjacency among them. Otherwise choose three centers forming a red triple, by the absence of a blue $t$-clique. Including that triple raises the lower bound one past the 26-test limit, giving
$$
10\left(\binom{16}2-\binom32\right)+39\cdot16+3\binom{13}2+1=2029>2028 .
$$
In each calculation the terms count disjoint types of triples. We have made no hypothesis on the colors of triples within the leaves.

## 2. Dense forward links obstruct reverse four-cliques

Take disjoint sets $A,B$ of sizes $a\ge2^{c t^2}$ and $b\to\infty$, for some fixed $c>0$. Let $F$ be a graph on $A$ such that each edge forms red triples with all of $B$. For some fixed $C$ suppose the edge density of $F$ in **every** subset of $A$ of size at least $m\le a^{1/100}$ is at least $\delta\ge t^{-C}$. We may take $m\ge2$. Write $D_x=D_x[B]$.

**Theorem.** If there is no blue $t$-clique, then, averaging over $x\in A$,

1. the density of four-cliques in $D_x$ is $o(1)$,
2. the density of triangles of $D_x$ whose three points also form a red triple in $B$ is $o(1)$,
3. the edge density of $D_x$ is at most $2/3+o(1)$.

**A uniform bound.** For every particular eight- or nine-point set $Y\subseteq B$ from Section 1, fewer than $\sqrt a$ points $x\in A$ can meet its reverse pair requirement. Otherwise let $V$ be all such points. On $V$ every edge of $F$ is in $F_Y$. For each possible twelve-leaf clique in $F[V]$, its set of centers defined using $F[V]$ has size less than
$$
M=m(2/\delta)^6 .
$$
Indeed any $M$ or more points contain a six-clique in $F$ by repeatedly taking a vertex of degree at least the average and continuing in its neighborhood. Each step retains a fraction at least $\delta/2$ as long as the current size is at least $m$. This contradicts Section 1 if applied to that many centers.

Sample $s=\lfloor a^{1/40}\rfloor$ points in $V$ without replacement. The expected number of configurations of one center and twelve leaves in the sample is at most
$$
|V|^{12}M (s/|V|)^{13}\le M a^{13/40-1/2}=o(1).
$$
Fix a sample containing none. Its subgraphs still have the given density property above $m$.

**How the missing blue clique enters.** Starting with the sample as a pool, at each insertion take a point $y$ with at least the current average $F$-degree. Keep only its $F$-neighbors for future insertions, retaining at least a fraction $\delta/2$. Thus all inserted points form an $F$-clique. Route $y$ along a chain of previously stored vertices. At node $x$, if at least a fraction $1/(2t)$ of the current pool forms red with $xy$, restrict to them, record $y$ at the red exit of $x$ and stop this insertion. Otherwise restrict to the blue choices and continue to the next node. If the chain ends, append $y$.

Twelve arrivals at the same red exit would give the forbidden one-center configuration, since each later arrival survived the earlier restriction. The chain itself is blue, since for each triple the last member survived the blue restriction by its first two members. Hence there are fewer than $t$ chain vertices and at most eleven red exits per node counting arrivals. There can be fewer than $12t$ insertions. But every insertion retains at least
$$
(\delta/2)(1-1/(2t))^t/(2t)\ge\delta/(8t)
$$
of the pool. We have $s(\delta/(8t))^{12t}>m$ for large $t$, a contradiction. This proves the uniform bound.

**Counting back from the configurations.** Draw $x$ uniformly in $A$ and four positions independently in $B$. Write $p$ for the probability they form a four-clique in $D_x$, requiring distinctness. Duplicate each position once independently, requiring the original event on every transversal. By [successive conditional power means](Routing.md#duplicating-positions) the probability is at least $p^{16}$. The argument retains the same $x$ throughout. In the absence of a collision the eight points have at least $6\cdot4=24$ red pairs with $x$. By the uniform bound,
$$
p^{16}\le a^{-1/2}+28/b .
$$
Likewise for the probability $p'$ of an internally red triangle in $D_x$, take three copies of each of the three positions. This forces all 27 transversal triples red and all 27 pairs across the parts in $D_x$. Thus
$$
(p')^{27}\le a^{-1/2}+36/b.
$$
Conditioning on distinct positions changes the asymptotics by a factor tending to one. For the edge assertion, take a uniform $l$-subset of $B$ for each fixed $l\ge4$. Averaging also over $x$, the probability of any four-clique there is $o(1)$ by the first bound. Turán's theorem bounds the number of edges in the other cases by $l^2/3$. Let $l$ tend to infinity after taking the limit superior.

**Application to the earlier example.** In [the construction with two destination classes](RowObstruction.md#2-a-random-choice-of-two-destinations), take two consecutive base classes $A,B$. A fixed type of pairs in $A$ sends red to all of $B$, and one in $B$ sends red to all of $A$. By its discrepancy property both graphs have density bounded below by a fixed positive constant in every subset above $O((\log n)^2)$, by splitting that subset into two almost equal parts. The second graph contains a positive fraction of all four-cliques by successive neighborhood selection, using at each step a positive fraction of choices with at least half the guaranteed average degree. It lies in every $D_x$, contradicting the theorem. Therefore **no change of internal triples** can remove every blue $t$-clique while keeping these mixed triples and the 26-test. The argument also allows adding red mixed triples if the test is maintained.

## 3. Many specified return patterns at once

Assume again that the 26-test holds and there is no blue $t$-clique. The next statement needs **no density assumption** on the links. Let $U$ be any set of size $w\ge2^{c t^2}$. Use $q\ge1$ tests $Y$ from Section 1, chosen arbitrarily. Put $q_0$ equal to the number of eight- or nine-point tests. There is a sufficiently small constant $\gamma>0$ depending on $c$ such that if
$$
q(q_0+1)\log_2 t\le\gamma t, \tag{1}
$$
there is a subset $U'\subseteq U$ of size at least
$$
\left\lfloor 2^{\gamma t/(q(q_0+1))}\right\rfloor \tag{2}
$$
on which **no pair passes any test**, that is, $U'$ is independent in the union of all the $F_Y$. One can take $\gamma$ smaller in (1) than in (2). This permits a constant times $\sqrt{t/\log t}$ arbitrary tests, or a constant times $t/\log t$ tests of size ten alone.

There is also a common-receiver version. Suppose every pair in $U$ has a red receiver in a fixed set $S$ of size at most $D t$ outside $U$. There is a subset avoiding all tests of size at least
$$
\left\lfloor\frac{\gamma' t}{(q_0+1)\log_2 t}\right\rfloor \tag{3}
$$
on which every pair has the **same** red receiver in $S$, for a sufficiently small $\gamma'=\gamma'(c,D)>0$. The subsets in (2) and (3) can differ.

### Reducing each test to a simpler graph

Let $T=\lfloor w^{1/(100(q_0+1))}\rfloor$. Start with $V=U$. Whenever a remaining test of size eight or nine has twelve leaves forming a clique in $F_Y[V]$ with at least $|V|/T^{16}$ qualifying centers in $V$, restrict $V$ to those centers. Record this test as finished. Its graph now has no six-clique by Section 1, and this persists on further subsets. There are at most $q_0$ restrictions, leaving $|V|\ge w/T^{16q_0}\ge w^{0.84}$.

Take a uniform sample of $T$ points of the final $V$. For each unfinished small test the expected number of configurations of one center with twelve leaves is at most
$$
|V|^{12}(|V|/T^{16})(T/|V|)^{13}=T^{-3}.
$$
For each ten-point test the corresponding bound for thirteen leaves is $tT^{14}/|V|$, by Section 1. Their sum over tests tends to zero under (1). Fix a sample avoiding all these configurations. In each test graph on this sample we now have either no six-clique or no clique of fourteen points containing a star, meaning a center forming red triples with every pair of the other thirteen. The latter also follows for a twelve-leaf prohibition by dropping a leaf.

### Routing one color at a time

On the sample give each pair passing any test one such test as its color. Leave the remaining pairs uncolored. We will repeatedly insert a vertex, keeping a smaller future pool such that all its pairs to that future pool have the same status, either one specified color or uncolored. For any fixed color the vertices inserted with that color therefore form a clique of the color. At most five insertions of a finished color are possible.

For each other test color maintain its own chain as in Section 2, routing an insertion along **only that color's chain** after the restriction to a single color. For a red exit use the same threshold $1/(2t)$. Thirteen arrivals at one red exit would give the prohibited star, and $t$ chain vertices would be blue. Thus each test color accounts for at most $14t$ insertions, and the routing step alone leaves at least $1/(4t)$ of the pool it receives. All color chains draw from the same decreasing pool, so intervening restrictions by other colors preserve every earlier constraint.

For (2), write $k$ for its right side, assumed at least two. In a pool of size $v$ take any point. If some test color appears on at least $(v-1)/(2qk)$ incident pairs to other pool points, insert the point with that color, retain those neighbors and perform its routing. This leaves at least $v/(16qkt)$ for $v\ge2$. Otherwise insert it as uncolored and retain the uncolored neighbors. At least $(1-1/(2k))(v-1)$ remain. There can be fewer than $k$ uncolored insertions unless (2) is already proved. For $v\ge2k$ the uncolored step retains at least $1-1/k$ of $v$, so all uncolored steps together cost a factor at most four.

Consequently
$$
T\ge 8k(16qkt)^{14qt+1}
$$
suffices to continue until success. This holds because $\log_2 T\ge c t^2/(101(q_0+1))$ for large $t$ and the logarithm of the right side is $O(qt\log_2 t+qt\log_2 k)$, with an absolute constant. Choose the constants in (1) and (2) sufficiently small. This proves (2).

For (3), give each uncolored pair the name of one red receiver in $S$, using new colors. At each step insert a point with its most frequent incident color, retain that class of neighbors, and route only for test colors as above. Each step leaves at least $v/(8t(q+|S|))$ points when $v\ge2$. Without the desired conclusion the total number of steps is at most $14qt+|S|k'$ where $k'$ denotes the right side of (3). Thus it suffices that
$$
T\ge 2(8t(q+|S|))^{14qt+|S|k'+1}.
$$
The same lower bound on $\log_2 T$ works by (1) and the choice of $\gamma'$ with $D$ fixed. Indeed the logarithm on the right is $O_D((qt+t k')\log_2 t)$, and the coefficient needed for the $qt$ term can be taken absolute for fixed $D$ and sufficiently large $t$. This proves (3).

## 4. Consequence for arbitrary sparse covers

Apply the [target set theorem](TargetSets.md#1-statement) first. The set $U$ has size at least $n^c$ and every pair has red receivers in at least $r+1$ groups of $S$. Both conclusions of Section 3 now apply to **any** list of tests chosen after seeing $U,S$. They retain all the separated-group guarantees on the remaining pairs. In (3) the common receiver is graph-nonadjacent to every leaf. In particular, under (1) the source pairs cannot all be accounted for by the specified reciprocal patterns, even if the eight-point tests permit five missing reverse pairs at each endpoint.

The argument allows different target sets $Y$ in different tests. It does not bound how many tests would be needed to account for all pairs. A pair can also send many triples in red without enough red triples coming back to pass even one test. These possibilities prevent a conclusion for the [full local Ramsey problem](Cover.md#1-statements-and-quantifiers).

[Lean](Erdos161Returns.lean) checks the three local contradictions and finite estimates used with the [target set argument](TargetSets.md). The sampling, tree arguments and asymptotic conclusions are written proofs. After building Erdos161Crossing.olean, run

~~~sh
lake env lean -o Erdos161Returns.olean Erdos161Returns.lean
~~~

