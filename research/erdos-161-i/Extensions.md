# Sparse common receivers in a possible counterexample

This is a partial result on the [two-order Ramsey problem](TwoOrders.md). It gives a quadratic exponent under a condition on one-way interactions, allowing a different source, size and list of missed pairs at each step. Section 5 treats frequent seven-point configurations by forcing some triples that use two copies of a single role.

## 1. A simultaneous restriction

Write $\mathcal P$ for a 22-set with at most 439 blue triples or a 23-set with at most 511. Take $n\ge 2^{t^2}$ for sufficiently large $t$. Assume the coloring contains neither $\mathcal P$ nor a blue $t$-clique.

For an $r$-set $Q$ write $b(Q)$ for its blue triple count. A vertex $y$ outside $Q$ **misses** a pair $ij$ of $Q$ if $ijy$ is blue. Let $E_d(Q;W)$ consist of vertices in $W\setminus Q$ missing at most $d$ pairs. There is no condition here on triples using two receivers.

**Theorem.** There is one set $W$ with
$$
|W|\ge n^{1/1000000},\qquad
|E_d(Q;W)| < \rho |W|,\qquad \rho=n^{-1/(10000000t)}
$$
simultaneously for all $Q\subset W$ and nonnegative integers $d$ qualifying by (1) below. In particular each entry in this table is an allowed **maximum** for $b(Q)$. A dash makes no assertion.

| $r$ | $d=0$ | $d=1$ | $d=2$ | $d=4$ |
|---:|---:|---:|---:|---:|
| 6 | 0 | — | — | — |
| 7 | 3 | 2 | 1 | 0 |
| 8 | 9 | 8 | 6 | 4 |
| 9 | 19 | 17 | 15 | 12 |
| 10 | 31 | 29 | 27 | 24 |
| 11 | 47 | 44 | 42 | 38 |
| 12 | 67 | 64 | 61 | 56 |
| 13 | 93 | 90 | 87 | 81 |
| 14 | 126 | 122 | 119 | 113 |
| 15 | 167 | 163 | 159 | 152 |
| 16 | 218 | 214 | 209 | 199 |
| 17 | 272 | 268 | 264 | 256 |
| 18 | 333 | 329 | 325 | 317 |
| 19 | 399 | 395 | 391 | 383 |
| 20 | 453 | 450 | 447 | 441 |
| 21 | 491 | 489 | 487 | 483 |

For example, in $W$ every red six-clique has very few extensions to a red seven-clique. The conclusion also applies to 18-sets with 249 blue triples and receivers missing up to 21 pairs each, since $249+4\cdot21=333$. In the 21-point row only $d=0$ qualifies when $b(Q)=491$. Here the 23-test gives the result even though $Q$ together with one such receiver would still have 491 blue triples.

**A sufficient hypothesis for the quadratic bound.** If every subset of at least $n^{1/1000000}$ vertices contains some qualifying $Q$ with at least a $\rho$ fraction of the subset as receivers, then $\mathcal P$ or a blue $t$-clique exists. Even inverse-polynomial receiver fractions in $t$ suffice for large $t$. This hypothesis concerns subsets of the original coloring, with the receivers inside the current subset. A single set of receivers outside a class does not establish it.

## 2. The weights and the two cutoffs

Choose $v=22$ or $23$ and set $L_{22}=440$, $L_{23}=512$. Use $2\le u\le5$ receivers. Put $z=v-u$ and take $6\le r\le21$ with $r\le z\le 3r$. Divide $z$ as evenly as possible into $r$ positive integer weights $m_i$. Write
$$
A=\frac{\sum_{i<j<k}m_i m_j m_k}{\binom r3},\quad
B=\frac{\sum_{i<j}m_i m_j}{\binom r2},\quad
C=\sum_i(v-m_i)\binom{m_i}2+\binom u3+
(z-\max_i m_i)\binom u2.
$$
The qualifying condition is that some such choice satisfies
$$
C+A b(Q)+u B d<L_v. \tag{1}
$$
The table takes the largest integer allowed by this strict inequality over the listed choices. For $r=18,v=22,u=4$ all weights are one, $C=106$ and $A=B=1$. For $r=11,v=23,u=4$ there are eight twos and three ones, $C=274$ and $A=833/165$. This gives $b(Q)\le47$ at $d=0$.

Assign the weights to $Q$ by a permutation. Write $H$ for the sum of products of the three weights over blue triples in $Q$. For receiver $y$, let $D_y$ be the sum of products of the two weights over its missed pairs. A uniform assignment has $\mathbb E H=A b(Q)$ and $\mathbb E D_y\le B d$. Thus for each $y$ some assignment gives
$$
C+H+u D_y<L_v.
$$
A single assignment works for at least a $1/r!$ fraction of the receivers. Pick a maximum-weight member $q$ of $Q$ for this assignment. On those receivers form the graph joining $x,y$ if $qxy$ is red.

After the preliminary selection of Section 3, this graph contains no $K_u$. To see the count, suppose $u$ receivers form such a clique. Copy each member $i$ of $Q$ to $m_i$ positions, preserving each specified red triple on every transversal. Require each group of three copies to be internally red. The number of possible blue triples on the resulting $v$ distinct vertices is bounded by
$$
C+H+\sum_y D_y\le C+H+u\max_y D_y<L_v.
$$
Indeed all triples with two copies of one role and an outside point are charged in $C$. So are receiver triples and triples on two receivers and a copy of any role other than $q$. All remaining losses are counted by $H$ and the $D_y$. The conclusion uses the same weights for the selected receivers, even when they miss different pairs.

## 3. Making the copying argument simultaneous

We first find a set $V$ of size $\lfloor n^{1/400000}\rfloor$ on which every forbidden configuration from Section 2 is absent. The copy operation itself takes place in the original host.

For each fixed choice of ordered roles, requirements and weights that would contradict a cutoff after copying, let $p$ be the probability of its original distinct occurrence on independent uniform draws. Only finitely many types, independent of $t$, arise. If $p\ge n^{-1/10000}$, copy the roles one at a time. At a step with success probability $p_0$, condition on the other roles and write $x$ for the fraction of values eligible for the role to be copied. Its mean is $p_0$. With two copies the joint probability is at least $p_0^2$. With three copies, if $np_0/2\ge t$, the probability of three eligible points forming a red triple is at least
$$
t^{-3}\mathbb E[x^3 \mathbf 1_{\{x\ge p_0/2\}}]\ge (p_0/(2t))^3.
$$
Indeed every $t$-set has a red triple, and counting over all $t$-sets inside the eligible set gives the stated lower bound for three independent draws. The last inequality follows by convexity. Preserve all earlier requirements on each choice of a new copy.

The product of multiplicities is at most $3^7$, since $m^3\le3^m$ for $1\le m\le3$ and $z\le21$. We also allow the two special patterns below, whose products are at most $4\cdot3^6$. All products are less than 3000. At every stage the probability is at least $p^{3000}(2t)^{-23\cdot3000}> n^{-1/2}$ for large $t$. This justifies the size condition at each step and beats the collision probability $253/n$. A distinct realization contradicts the cutoff. Consequently $p<n^{-1/10000}$.

In a uniform sample of the specified size the expected number of occurrences of any one type is at most $2 n^{23/400000-1/10000}=o(1)$, by converting independent draws to ordered injections. A union bound gives $V$ as claimed.

**A stronger fact for six points.** If $Q$ is a red six-clique in $V$, on $E_0(Q;V)$ put an edge $xy$ whenever $qxy$ is red for at least one $q\in Q$. Then the whole graph is triangle-free, and each edge has just one witness $q$.

* From a triangle, duplicate one receiver to get four positions with five witnessed pairs. Triple each member of $Q$ with its internal triple red. The blue upper bound is
$$
6\cdot19\binom32+\binom43+18\binom42-3\cdot5=439.
$$
* From a pair with two witnesses, duplicate both receivers. This gives four pairs with two witnesses each. Replacing the last deduction by $3\cdot8$ gives 430.

In each case prescribe the witnesses before the sampling argument. Duplicating receivers imposes no internal condition. These two patterns were included in the finite list above.

## 4. Selecting pivots and stopping

Start with pool $V$ and an empty list of graphs. Take $\sigma=\rho/21!$. Each listed graph is the red link of a previously selected pivot on the current pool. This means the pair $xy$ is an edge exactly when it forms a red triple with that pivot. At entry it has clique number at most four.

1. If any listed graph has a vertex with degree greater than $\sigma/(2t)$ times the pool size, restrict the pool to that vertex's open neighborhood in this graph. This decreases its clique number by at least one. Return to step 1.
2. If the claimed inequalities for the pool all hold, stop. Otherwise some qualifying $Q$ has at least a $\rho$ fraction of the pool as receivers. Use Section 2 to find a pivot $q$ in $Q$ and a set of at least a $\sigma$ fraction of the pool on which its link has no $K_u$.
3. Keep this set, removing all neighbors of $q$ in the old graphs. Select $q$ as the next pivot and add its link to the list. Return to step 1.

The pivots form a blue clique. For any three, at the selection of the middle one, all neighbors of that vertex in the first pivot's link were removed. Thus fewer than $t$ pivots are selected. Step 3 retains at least a $\sigma/2$ fraction since the old graphs together remove at most $t\cdot\sigma/(2t)$ of the previous pool. There are at most four neighborhood restrictions per graph. The pool stays nonempty since even after $5t$ steps its size is at least
$$
\lfloor n^{1/400000}\rfloor
\left(\frac{\rho}{2t\cdot21!}\right)^{5t}
\ge n^{1/1000000}
$$
for sufficiently large $t$, using $t\log t=o(\log n)$. The stopping pool proves the theorem.

The same stopping argument also works with an extra case. Each seven-set in $W$ with four blue triples and some vertex in at least three of them has fewer than $\rho |W|$ exact common receivers. For the additional seven-set case, take $v=23,u=4$ and weights $2,2,3,3,3,3,3$. Give weight two to a vertex in three blue triples. If the fourth meets any of those three away from that vertex, give weight two to a point of intersection. The blue weight is then at most $12+2\cdot18+18=66$. If all four contain the vertex, give the second two to a point of one triple, for weight at most $12+3\cdot18=66$. Otherwise a disjoint fourth triple leaves just three other vertices besides the first vertex for the first three triples. Give weight two to one of these three, obtaining $2\cdot12+18+27=69$. In all cases $C=442$, so even 69 is allowed. This is a finite addition to the list in Section 3.

## 5. When seven-point patterns are frequent

This part is a separate restriction inside **any** set of $N\ge 2^{c t^2}$ points, for fixed $c>0$, avoiding $\mathcal P$ and a blue $t$-clique. Fix a labeled pattern on seven roles requiring all but at most two triples red. There is a role $x$ outside both possible omissions. Use independent uniform draws and require the roles to be distinct.

Let $N^{-1/10000}\le\delta\le 1/16$. If this pattern occurs with probability at least $\delta$, at least $\delta^{2000}N$ points $x$ each admit a set $Y_x$ outside $x$ of size at least $\delta^{2000}N$ on which the red link of $x$ has triangle probability below $\delta$. Triangle probability uses three independent draws and requires distinct vertices.

For the proof suppose fewer such points exist. Replace each of the six roles other than $x$ by three copies in turn. Require every new pair of siblings to form red with $x$, as well as preserving all inherited requirements. Let $p_i$ be the probability after $i$ replacements. We claim
$$
p_i\ge\delta^{2\cdot3^i-1}.
$$
Given all positions except the role being replaced, write $a$ for its eligible fraction. Then $\mathbb E a=p_i$. Discard choices with $x$ among the exceptional points and choices with $a<\delta^{2000}$. Since $2\cdot3^6-1=1457$, the remaining mean, with discarded values counted as zero, is at least $p_i/2$. On each retained choice the eligible set gives a link triangle with probability at least $\delta$. By convexity
$$
p_{i+1}\ge\delta(p_i/2)^3\ge\delta^2 p_i^3,
$$
which proves the claim. One can require distinctness throughout since all single replacements respect it and the link triangles are distinct.

Finally fix the eighteen positions so at least $N p_6$ values work as $x$. Among these find four supporting at least three red triples by the [one-center argument](OneWay.md#2-the-tree-and-the-counts), since $N p_6\ge N^{1-1457/10000}$ and $t\log t=o(\log N)$. Use them as the four copies of $x$. The blue count is at most
$$
6\left(19\binom32+1\right)+18\binom42+1
+2\cdot 3^3-6\cdot4\binom32=439.
$$
The deduction of 72 is for the sibling pairs forced red with **all four** final copies of $x$. This contradicts the 22-test.

In particular one may take $\delta=N^{-1/(10000t)}$, obtaining exponentially small triangle probability on sets still of size $N^{1-1/(5t)}$ or larger. Those sets may differ with $x$. Small triangle probability alone does not give the clique-number bound used in Section 4.

## 6. What remains

Neither conclusion forces a qualifying source with enough receivers in every large subset. In particular the six-clique argument offers no pivot in a coloring without red four-cliques. A proof for unrestricted one-way interactions would also give the quadratic exponent for $R_3(4,t)$ by [the two-order reduction](TwoOrders.md#3-common-red-receivers). The [ordered pair obstruction](PairBarrier.md) explains a limitation of the simpler strategy of retaining one color per pair.

[Lean](Erdos161Extension.lean) verifies the 61 numerical certificates, the averaging and maximum inequalities, and selected finite counts. [Python](check_extension.py) recomputes the table by enumerating weight products. The selection, sampling and asymptotic arguments are written proofs.
