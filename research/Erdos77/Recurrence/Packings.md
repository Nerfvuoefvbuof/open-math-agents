# Half the clique order, and how many optimal packings are forced

This paper argument includes the two-neighborhood lemma and the reservoir proof. All logarithms are natural. Let $R(i,k)$ be the least order forcing a red $i$-clique or a blue $k$-clique. Put $M=R_k-1$ with $R_k=R(k,k)$. A critical coloring is a red-blue coloring of $K_M$ with no monochromatic $K_k$. A packing is an unordered family of vertex-disjoint monochromatic $j$-sets. Different sets may have different colors. Call it optimal if its remainder has size $M\bmod j$, with the obvious change of the modulus calculation on a smaller host.

There are two gains.

* In critical colorings we can include **$j=\lceil k/2\rceil$** in the implication from a sufficiently large ratio $M/R_{j+2}$ to optimal packing. The change concerns the last residue adjustment.
* A sufficiently large ratio forces many different optimal packings. If the diagonal roots converge, a fixed positive proportion of the exponent $M\log M$ is forced even at half the order. This gives a test for nonconvergence that allows optimal packings to exist.

## Local extension and two-copy construction

We use the equal-copy case of [Xu Xiaodong, Xie Zheng and Stanisław P. Radziszowski, Construction 1 and Theorem 2](https://www.cs.rit.edu/~spr/PUBL/paper45.pdf#page=3), also summarized in [Small Ramsey Numbers, Section 2.3(h)](https://www.cs.rit.edu/~spr/ElJC/ejcram18.pdf#page=12). We give the argument to make the color conventions explicit.

Suppose $U$ is a red-blue complete graph with no red $K_{j-1}$ and no blue $K_k$. Let $S\subseteq U$ induce no blue $K_{k-1}$. Then, whenever $2(j-2)<k$,
$$
 2|U|+|S|\le M. \tag{A}
$$

Make two copies $U_1,U_2$ of $U$ and a third part $S_0$ copying $S$. Use the original colors inside each part. Between $U_1$ and $U_2$ put blue on the matching between the two copies of each label in $S$ and red everywhere else. Between $S_0$ and either full copy, use the original color of the pair of labels if they differ and red if they agree.

A blue clique meeting at most one full copy projects injectively to a blue clique in $U$. A blue clique meeting both full copies takes exactly one vertex from each, of the same label $x\in S$. Its other labels are distinct from $x$ and form with $x$ a blue clique in $S$, so there are at most $k-3$ other vertices. Both cases exclude a blue $K_k$.

For a red clique let $A_1,A_2,B$ be its label sets in $U_1,U_2,S_0$. Each $A_i\cup B$ is a red clique in $U$, with size at most $j-2$. No label of $B$ lies in both $A_1$ and $A_2$, by the blue matching. Thus
$$
 |A_1|+|A_2|+|B|
 \le |A_1\cup B|+|A_2\cup B|\le 2(j-2)<k .
$$
The constructed graph has no monochromatic $K_k$, proving (A). Interchanging the colors gives a second version.

Let $U,V$ be disjoint vertex sets of any coloring with no monochromatic $K_k$. Suppose $U$ contains no red $K_{j-1}$ and $V$ contains no blue $K_{j-1}$. If $2(j-2)<k$, then
$$
 \boxed{|U|+|V|\le \frac56 M.} \tag{B}
$$

If either set is empty, (A) with empty extra set gives the stronger upper bound $M/2$. Otherwise let $p$ be the fraction of blue edges between $U$ and $V$. Some $x\in V$ has at least $p|U|$ blue neighbors in $U$. These neighbors induce no blue $K_{k-1}$, since such a clique extends by $x$. Using this extra set in (A) gives $(2+p)|U|\le M$.

Similarly some $y\in U$ has at least $(1-p)|V|$ red neighbors in $V$. These neighbors induce no red $K_{k-1}$. Use the color-reversed construction on $V$ to obtain $(3-p)|V|\le M$. Consequently
$$
 |U|+|V|\le M\left(\frac1{2+p}+\frac1{3-p}\right)
 =\frac{5M}{6+p(1-p)}\le\frac56 M.
$$
The same cross density is used in both bounds, so the conclusion also holds at $p=0,1$.

In particular, under $2(j-2)<k$, in every monochromatic-$K_k$-free coloring on $N$ vertices, every vertex $v$ lies in a monochromatic $j$-clique avoiding any prescribed set $Q$ disjoint from $v$ as long as
$$
 N-1-|Q|>\frac56 M.
 \tag{C}
$$
Indeed in the absence of such a clique the red and blue neighbors of $v$ outside $Q$ give sets $U,V$ satisfying (B).

## 1. A large set contains a prescribed color

Let $\delta=23/250$. For $k\ge4096$, every subset $U$ of more than $M/(2+\delta)$ vertices in any coloring avoiding a monochromatic $K_k$ contains a $j$-clique of either prescribed color whenever $3\le j\le\lceil k/2\rceil$. This version uses only the elementary bounds on Ramsey numbers.

Suppose $U$ has no red $K_j$ and write $m=|U|$. We first show that some vertex in $U$ has at least $\delta m$ blue neighbors there. Otherwise choose a largest red clique $X$ in $U$, of size $h\le j-1\le k/2$. For each $y\in U\setminus X$ let $d_y$ count blue neighbors in $X$. Then $\sum d_y\le h\delta m$. Keep each point of $X$ independently with probability $z=1/210$, obtaining $B$. The outside vertices with all their blue neighbors in $X$ contained in $B$ have expected number at least
$$
 (m-h)z^{h\delta m/(m-h)}
$$
by convexity of $d\mapsto z^d$ and the fact that it decreases. For each $B$ the selected outside vertices avoid a red $K_{|B|+1}$ by maximality of $X$, since such a clique together with $X\setminus B$ would be larger. They avoid a blue $K_k$ by hypothesis. The elementary bound
$$
 R(i,k)\le \binom{i+k}i\le (22/21)^k22^i
$$
uses the recurrence $R(i,k)\le R(i-1,k)+R(i,k-1)$ for $i,k\ge2$ by splitting one vertex's neighbors, starting at $R(1,k)=R(i,1)=1$. The second inequality retains the $i$th term in the binomial expansion with success probability $1/22$. Hence their expected number is at most
$$
 22(22/21)^k(1+21z)^h=22(22/21)^k(11/10)^h.
$$
Here $M\ge\lfloor2^{(k-1)/2}\rfloor$ since at that order a random coloring has expected number of monochromatic $k$-sets at most $2/k!<1$. Thus $m>2^{k/2}/8$ by $m>M/(2+\delta)$. For $k\ge4096$, $2^{k/2}/8>185k/2$ by checking the initial value and using growth by a factor $\sqrt2$ at each step. Hence $m>185h$, $m-h>2^{k/2}/16$ and $\delta m/(m-h)\le37/400$. Combining the expectation bounds yields
$$
 2^{k/2}/16<22\left((22/21)(11/10)^{1/2}210^{37/800}\right)^k
 <22\cdot 2^{k(1/2-1/400)} .
$$
The strict comparison is the integer inequality $22^{800}11^{400}210^{37}<21^{800}10^{400}2^{398}$. This would give $2^{k/400}<352$, impossible for $k\ge4096$.

The blue neighborhood in $U$ of the high-degree vertex has no blue $K_{k-1}$. Use it as the extra part in the [Xu–Xie–Radziszowski construction, Theorem 2](https://www.cs.rit.edu/~spr/PUBL/paper45.pdf#page=3) with two copies of $U$, as proved in (A). Here the red budget is $j$, and $2(j-1)<k$ holds up to the asserted endpoint. This gives $M\ge(2+\delta)m$, a contradiction. Interchanging colors proves the assertion.

## 2. Extending the tiling theorem to the endpoint

Let $3\le j\le\lceil k/2\rceil$. Set
$$
 R=R_{j+2},\qquad T=2^{36}j^{11}R,\qquad
 P=2^{26}j^9R,\qquad b=2^8 j^5 R
$$
with $\delta=23/250$. For $k\ge4096$ the following conditions suffice for an optimal packing in every coloring on $N$ vertices avoiding a monochromatic $K_k$.
$$
 M\ge16jT,\qquad N>2M/(2+\delta)+2jT+1.
 \tag{1}
$$
In particular $M\ge512jT$ suffices for all $N\ge24M/25$, even using only the elementary bound, since $500/523+1/256+1/2^{16}<24/25$ and $M>2^{16}$.

By (C) every vertex extends to a monochromatic $j$-clique even after excluding $2jT$ other vertices, since $2(j-2)<k$ and $N-1-2jT>5M/6$. The reservoir lemma in the appendix says that every set of size at least $T$ contains a set $W$ of size at most $P$ with $m$ designated vertices $X$, where $m$ is the least power of two at least $2^{14}j^6R$. In particular $m\ge64jb$. Deleting any subset of $X$ leaves a packing inside $W$ with fewer than $j$ vertices uncovered. We now use several such sets.

### Choosing reservoirs

For a reservoir with designated set $X$, call a vertex outside the
reservoir *good* for $X$ if after forbidding any at most $b$ members
of $X$ it can be covered by a monochromatic $j$-clique with $j-1$
remaining members of $X$. Call it *bad* otherwise. If there are no
bad vertices, greedily pack outside this reservoir. Each of the fewer
than $R_j$ leftover vertices can be inserted separately using the
designated set, since $(j-1)R_j<b$. Retile the reservoir to finish.

Otherwise fix any bad vertex $v$ and a set $F_v\subseteq X$ of at
most $b$ members witnessing badness. In $X\setminus F_v$, let $A$
be the neighbors of $v$ in a majority color $c$. Then
$$
 |A|\ge(m-b)/2,\qquad A\text{ contains no }c\text{-clique of size }j-1.
$$
Every bad vertex $w$ sees color $c$ to all but at most $b+R_{j-1}$
members of $A$. Indeed, take its own witness $F_w$. The neighbors
of $w$ in $A\setminus F_w$ in the opposite color contain no
$(j-1)$-clique of that color and no such clique in color $c$.
This argument applies to bad vertices anywhere outside the reservoir.

Choose reservoirs $W_1,\ldots,W_s$ successively, with associated
$X_i,A_i,c_i$ as above. Each new reservoir is chosen within the set
of vertices outside the preceding reservoirs that are bad for every
preceding $X_i$. Start with the whole host. Stop when the eligible
set has size less than $T$ or when $s=2j+1$. If any chosen reservoir
has no bad vertex in its whole complement, the single-reservoir
argument already finishes the proof. Thus $1\le s\le 2j+1$ and
$$
 i<\ell,\quad w\in W_\ell
 \quad\Longrightarrow\quad
 |\{a\in A_i:wa\text{ does not have color }c_i\}|
 \le b+R_{j-1}\le 2b.
$$

In all uses of the designated sets below, at most $b$ points in each
will have been consumed before any new choice. Thus good vertices
remain insertable. Moreover one can choose a point of $A_i$ adjacent
in color $c_i$ to any prescribed at most $j$ vertices bad for $X_i$,
since $|A_i|\ge(m-b)/2>b+2jb$. After at most $b$ deletions $A_i$
still has at least $R_{j-1}$ vertices and thus a $(j-1)$-clique of
the opposite color. We verify the total budget below.

### Covering the exterior

Write $Y$ for the vertices outside all reservoirs bad for every $X_i$.
If $s\le 2j$, then $|Y|<T$. Cover these vertices first by repeatedly
applying local extension to a still uncovered member of $Y$, forbidding
all reservoir vertices and all earlier vertices covered in this step.
At most $(2j+1)P+jT\le 2jT$ vertices are forbidden, as required.
Each remaining exterior vertex is good for some $X_i$.

If $s=2j+1$, every exterior vertex is coverable with $j-1$
designated vertices, even if it is in $Y$. Choose $j-1$ distinct
indices with a common color $c_i=c$, which exist by pigeonhole.
For $y\in Y$ choose one point from each of the corresponding $A_i$
in decreasing index order, requiring color $c$ to $y$ and all points
chosen so far. These vertices are all bad for $X_i$ at the moment
of choice. This constructs the insertion of $y$ without any size
assumption on $Y$.

In the early stop with all $c_i$ equal we will first set aside a few
exterior vertices for adjusting residues, described below. In every
case greedily pack all other remaining exterior vertices, leaving
fewer than $R_j$. Insert these leftover vertices one at a time by the
rules just proved, paying at most $(j-1)R_j$ designated vertices.

### Adjusting residues

Let $d_i$ count the designated vertices of $X_i$ used in cliques
before the final internal tiling of $W_i$. We work with these counts
modulo $j$ and write $e_i$ for a coordinate unit vector. The goal is
to make $|W_i|-d_i$ divisible by $j$ for all but one $i$. The
sum of the remaining sizes automatically has residue $N\bmod j$
because all exterior vertices have been covered.

We use the following elementary observation. For a spanning tree on
the $s$ indices suppose each edge $ab$ has $j-1$ disjoint reserved
choices, each allowing two options for which the difference of the
counts is $e_a-e_b$ modulo $j$, up to orientation. Then we can make
any change with coordinate sum zero, relative to a baseline in which
one option is selected for every choice. Orient every edge as
desired by interchanging options first. The $j-1$ copies allow all
multiples modulo $j$. Successively fix a leaf's required change and
pass the complementary correction to its parent, removing that leaf.
The final root is unrestricted. Designated vertices required for
chosen options can be selected successively within the stated budget.

**Two different colors among the $c_i$.** Edges between different
colors form a connected graph, so take a spanning tree there. For
an edge $i\ell$ with $i<\ell$, choose $j-1$ vertices of $A_\ell$
forming a clique of color $c_i$, and one member of $A_i$ joined
to all of them in that color. Compared with using no clique, this
changes the counts by $e_i-e_\ell$ modulo $j$. Each such operation
can be repeated up to $j-1$ times.

**A single color and at least $j+1$ groups.** For any pair of indices
choose $j-1$ other indices. A monochromatic clique in the common
color can be formed with one point from each of these $j-1$ sets
$A_i$ and one from either member of the pair, choosing in decreasing
index order as before. The difference is the required unit transfer.
Use these options along a tree, each $j-1$ times.

**A single color $c$ and at most $j$ groups.** If $s=1$ no adjustment is needed. Suppose $2\le s\le j$. We describe the transfer choices reserved before the ordinary greedy exterior packing. They are made after covering $Y$.

**Choices across a cut.** Given a partition of the indices into two nonempty sides, use only exterior vertices that have not yet been covered or reserved. We produce two possible coverings of the same exterior vertices whose designated consumptions differ by a unit vector transfer across the cut, modulo $j$.

1. If a vertex is good for two indices $i,t$ on opposite sides, insert it into either index. The consumptions are $(j-1)e_i$ and $(j-1)e_t$.
2. Otherwise each available exterior vertex is good only for indices on one side. This splits the vertices into two classes. Provided more than $2M/(2+\delta)$ vertices are available, one class contains more than $M/(2+\delta)$ vertices. By Section 1 take a color-$c$ clique $C$ of size **$j$** in this class. One option is to cover $C$ directly. In the other, choose $x\in C$ and insert it into a good index $i$. Every other member of $C$ is bad for any index $t$ in the opposite side. Cover those $j-1$ members with one designated point of $A_t$. The difference from the first option is $(j-1)e_i+e_t\equiv e_t-e_i$ modulo $j$.

**Obtaining a tree.** Start with no edges on the indices. Until the forest is connected, separate one component from the rest and make
$$
 B=(j-2)\binom{s}{2}+1
$$
disjoint exterior choices for that cut, setting their exterior vertices aside temporarily. By pigeonhole some pair $i,t$ across the cut occurs at least $j-1$ times. Add that edge, keep $j-1$ of its choices and release all other temporary vertices. We have used no designated points yet. At every trial fewer than
$$
 (2j+1)P+jT+j\big((s-1)(j-1)+B\big)<2jT
$$
vertices need be excluded, using the displayed parameters and $3\le j$. Thus (1) ensures the required available order throughout.

Greedily pack the unreserved exterior, inserting the fewer than $R_j$ leftover vertices into good reservoirs. Now use the tree transfers to prescribe the residues. Relative to one baseline option for each choice, the $j-1$ choices on an edge allow any multiple of its unit transfer modulo $j$, after orienting the two options consistently. Successively fix each leaf and pass its imbalance to the parent, leaving one root unrestricted. All chosen options can be implemented sequentially because the total number of designated points consumed is at most
$$
 (j-1)R_j+j(s-1)(j-1)<b.
$$
In the other tree cases the same total consumption bound applies with $s\le2j+1$, still strictly below $b$. Retile the reservoirs after deleting the consumed designated vertices, leaving fewer than $j$ points in each by the reservoir lemma. By divisibility all but the root are tiled exactly. Thus the only remainder is $N\bmod j$, proving (1).

Consequently a failure at **any** $3\le j\le\lceil k/2\rceil$ in a critical coloring forces $M<512jT=2^{45}j^{12}R_{j+2}$ for $k\ge4096$. The same holds on $N\ge24M/25$ vertices. This removes the strict endpoint restriction from the criterion based on a flat interval up to bounded index changes. The polynomial bound is necessary for a failure here, with no assertion that it is sufficient.

## 3. Counting by the exterior step

One can count **all** the initial choices in the ordinary greedy exterior packing. There is no need to choose a large reserve ahead of time. Write $Z_j(G)$ for the number of optimal $j$-packings in a coloring $G$ on $N$ vertices satisfying (1).

Fix the reservoir choices, the early covering step, and the exterior sets reserved for transfers as above. Denote the remaining unreserved exterior by $D$, and reuse $m$ in Sections 3 and 4 for $|D|$. We have
$$
 m\ge N-2jT.
$$
This is also true in the single-reservoir case where all exterior vertices are good, in the multicolor case, and with $2j+1$ reservoirs, none of which need exterior sets reserved for transfers. Define
$$
 r=\left\lfloor\frac{m-R_j}{j}\right\rfloor+1.
$$
Here $m>R_j$. **Every** ordered list of $r$ disjoint monochromatic $j$-cliques inside $D$ extends to an optimal packing. In fact the number of remaining vertices in $D$ is between $R_j-j$ and $R_j-1$. Each can be inserted by the good-vertex rule or, when $s=2j+1$, by the multiple-reservoir rule above. None of the reserved choices is touched. The adjustments work regardless of the residues caused by these insertions, within exactly the budget already proved.

Consequently
$$
 Z_j(G)\ge
 (N/j)^{-r}
 \prod_{i=0}^{r-1}
 \frac{\binom{m-ij}{j}}{\binom{R_j}{j}}.
 \tag{2}
$$
Indeed on $n\ge R_j$ remaining vertices there are at least $\binom nj/\binom{R_j}j$ monochromatic $j$-sets, by double counting $R_j$-subsets and a clique in each. Count ordered choices of the first $r$ disjoint cliques and complete each in one way. A given packing arises from at most $(N/j)^r$ ordered lists. This proves (2). Its numerator product telescopes to $m!/((m-rj)!(j!)^r)$.

## 4. A count on the scale $N\log N$

Assume $j\to\infty$, $j\le\lceil k/2\rceil$, $N\ge24M/25$ and
$$
 \frac{\log R_j}{\log M}\to u<1.
$$
Then
$$
 \boxed{\displaystyle
 \liminf \frac{\log Z_j(G)}{N\log N}\ge 1-u.}
 \tag{3}
$$
All estimates are uniform over the colorings. Indeed the elementary bound $R_{j+2}\le8j^2R_j$ proved in the appendix gives $jT=o(M)$, since $j=O(\log M)$ and $\log(M/R_j)$ is at least a fixed positive multiple of $\log M$. Thus (1) holds eventually, $m/N\to1$, $m-rj<R_j=o(N)$, and $rj/N\to1$.

Use $\binom nj/\binom{R_j}j\ge(n/R_j)^j$. Taking logarithms in (2) gives
$$
 \log Z_j(G)\ge j\sum_{i=0}^{r-1}\log(m-ij)-rj\log R_j-r\log(N/j).
$$
The sum with its prefactor is at least $\int_{m-rj}^{m}\log x\,dx=(1+o(1))N\log N$, by monotonicity and the above size estimates. The integral from zero, if needed, is improper and finite. The second term costs $(u+o(1))N\log N$, and the last costs $o(N\log N)$ since $j\to\infty$. This proves (3).

More generally, without the assumption on the log ratio, a compactness argument gives
$$
 \liminf\left(
 \frac{\log\max(1,Z_j(G))}{N\log N}+\frac{\log R_j}{\log M}
 \right)\ge1.
 \tag{4}
$$
Indeed the log ratio has all its limit points in $[0,1]$, and on a subsequence with limit $1$ the inequality is automatic. A useful finite version for $j$ fixed uses the falling factorial product in (2). Since $N-m$ and $m-rj$ are then bounded, Stirling's formula gives $\log Z_j(G)\ge (1-1/j)N\log N-O_j(N)$, matching the leading coefficient for unrestricted partitions into $j$-sets and a remainder.

## 5. Consequence for the recurrence question

Suppose the diagonal roots converge to $e^s$. Then $s\ge(\log2)/2$, and whenever $j\to\infty$ and $j/k\to\alpha\in[0,1/2]$ with $j\le\lceil k/2\rceil$ we have $u=\alpha$. Consequently every sequence of critical colorings, and even the near-critical colorings above, satisfies
$$
 \liminf\frac{\log Z_j(G)}{N\log N}\ge 1-\alpha.
 \tag{5}
$$
Under the convergence hypothesis there are optimal packings for all sufficiently large indices. Thus a sequence with counts falling below the exponent in (5) by a fixed margin would disprove convergence. For example, it would suffice to have $Z_{\lceil k/2\rceil}(G)\le M^{0.49M}$ in critical colorings for infinitely many $k$. This allows exponentially many optimal packings on the scale $M\log M$. No such sequence of colorings is known here.

Quantitatively, suppose $\log\max(1,Z_j(G))/(N\log N)\le\lambda+o(1)$ along a sequence as above, with $0\le\lambda<1$. Write $L$ and $U$ for the lower and upper limits of $(\log R_n)/n$. Then (4) gives
$$
 (1-\lambda)L\le\alpha U,
$$
by multiplying the log ratio bound by $\log M/k$ and taking limits. Thus $\lambda<1-\alpha$ forces the positive gap $U-L\ge (1-\lambda-\alpha)L/\alpha$ when $\alpha>0$, while for $\alpha=0$ such scarcity is impossible. These comparisons are one-way constraints on hypothetical failures or scarcity.

## Appendix. The reservoir lemma

First, $R_{i+1}\le 2iR_i+1$ for $i\ge2$. Indeed,
if there is no monochromatic $(i+1)$-clique on $2iR_i+1$ vertices,
fix a vertex and a set of $iR_i$ neighbors in one color, say red.
This set has no red $i$-clique. Within it, each vertex has fewer than
$R_i$ blue neighbors, since a monochromatic $i$-clique among them
would either be red or extend in blue. Greedily choosing a vertex
and discarding it and its blue neighbors therefore gives a red
$i$-clique, a contradiction. Applying the bound twice gives
$R_{j+2}\le 4j(j+1)R_j+2j+3\le 8j^2R_j$.

### Paths and a robust subset

Use the parameters $R,T,P,m$ from Section 2 and set $D=8j$, $h=\lceil\log_2 T\rceil\le27j$, by $R\le4^{j+2}$. Start with an arbitrary set of size $T$. The goal is the reservoir property asserted there.

A path from $x$ to $y$ of length $\ell$ has distinct vertices
$v_0=x,v_1,\ldots,v_\ell=y$ and pairwise disjoint $(j-1)$-sets
$F_1,\ldots,F_\ell$ disjoint from all $v_i$. Each
$F_i\cup\{v_{i-1},v_i\}$ is a monochromatic $(j+1)$-set, with colors
allowed to vary. A singleton is a length-zero path. A positive-length
path has $j\ell+1$ vertices. After omitting either endpoint its
remaining vertices can be tiled by using all $F_i$ with the preceding
$v_{i-1}$, or all $F_i$ with the next $v_i$.

Let $B_d(z;W)$ consist of the vertices reachable from $z$ in $W$ by a
path of length at most $d$. Every vertex of a witnessing path belongs
to this ball. For a vertex in $F_i$ one can terminate the path at that
vertex instead of $v_i$ by exchanging the two in the last step.

**Claim.** Some $U$ of size greater than $8P$ has the following property.
After forbidding any at most $P$ vertices of $U$, every two distinct
remaining vertices are joined in the remaining set by a path of length
at most $2D+1$.

Suppose otherwise. We split the original set recursively. For a piece
$U$ of size $u>8P$, choose a forbidden set $F$ of at most $P$ vertices
and distinct $x,y\in U\setminus F$ violating the property.

For some $z\in\{x,y\}$ and some
$F'\subseteq U\setminus(F\cup\{x,y\})$ of size at most $2jDR$, the set
$$
 W=U\setminus\big(F\cup F'\cup(\{x,y\}\setminus\{z\})\big)
$$
satisfies $|B_D(z;W)|\le u/2$. To see this, suppose all these balls are
larger. Construct $R$ meeting vertices $w_i$ successively. At step $i$,
forbid all vertices except $x,y$ from all earlier paths, at most
$2jD(i-1)$ vertices in addition to $F$. The two radius-$D$ balls,
each also forbidding the opposite endpoint, intersect since their
sizes sum to more than $u$. Take a point $w_i$ in the intersection
and a path to it from each of $x,y$. These two paths need not be
disjoint. Paths from different steps are disjoint away from $x,y$,
and each path avoids the opposite endpoint.

Among the $R$ meeting vertices choose a monochromatic $(j+1)$-clique.
For two different members $w_i,w_t$, concatenate the path from $x$
to $w_i$, that clique as one step to $w_t$, and the reversed path
from $w_t$ to $y$. Each of the other $j-1$ members of the clique
comes from a different step and belongs to neither chosen path. The
two chosen paths are disjoint since they come from different steps
and avoid opposite endpoints. This gives the forbidden path.

Now take $W,z$ as above and put $B_i=B_i(z;W)$. For some $0\le d<D$,
$$
 |B_{d+1}\setminus B_d|\le u/(16j).
$$
This follows by summing the $D$ fringe sizes and using
$|B_D|\le u/2$. Split into two children
$$
 A=B_d,\qquad B=U\setminus A.
$$
Both are nonempty since $z\in A$ and $|A|\le u/2$. The second child
includes all forbidden vertices and the fringe.

For each $v\in A$, fix a witnessing path from $z$ to $v$ entirely in
$A$. At this split record as exceptions for $v$ the vertices of its
path other than $v$, the set $U\setminus W$, and the fringe
$B_{d+1}\setminus B_d$. These number at most
$$
 jD+P+2jDR+1+u/(16j)\le 2P+u/(16j).
$$
Every monochromatic $(j+1)$-clique in $U$ containing $v$ and meeting
$B$ must meet these exceptions. Otherwise it lies in $W$, intersects
the chosen path only at $v$, and meets $W\setminus B_{d+1}$. Append
it to the path as a step ending at a vertex of $W\setminus B_{d+1}$
to obtain a contradiction.

Continue until the pieces have size at most $8P$. Order the leaves
of the splitting tree by placing all descendants of each $A$ before
all descendants of the corresponding $B$. Call a vertex *later* than
$v$ if its leaf comes strictly after the leaf of $v$. Let $E_v$ be
the union of all exceptions recorded for $v$. Each vertex lies on the
$A$ side at most $h$ times. The parent sizes $u$ at those splits
decrease by a factor of at least two, so their sum is at most $2T$.
Consequently
$$
 |E_v|\le H:=2hP+T/(8j)\le 54jP+T/(8j).
$$

For each color, the later neighbors of $v$ in that color outside
$E_v$ contain no $j$-clique of that color. Otherwise consider the
first split separating the vertices of this clique together with
$v$. At this split all $j+1$ vertices lie in the same parent,
$v\in A$ because it comes first, and some other vertex lies in $B$.
This contradicts the exception property just proved.

Fix $y$ in the first leaf. At least $(T-8P-H)/2$ later neighbors
of $y$ outside $E_y$ have the same color to $y$, say red. Call
their set $Z$. This set has no red $j$-clique. For any $v\in Z$,
its later blue neighbors in $Z$ outside $E_v$ have no blue
$j$-clique either, and hence number less than $R_j$. Greedily
choose vertices of $Z$ in leaf order. Each time discard all remaining
vertices of the chosen leaf and all later blue neighbors, at most
$8P+H+R_j$ vertices including the chosen vertex. This produces a
red $j$-clique, a contradiction, since
$$
 8P+H+2j(8P+H+R_j)
 \le 200j^2 P+T/3 < T .
$$
Here $T=1024j^2P$, $j\ge3$ and $R_j\le P$. This proves the claim.

### A reservoir with removable vertices

Let $m$ be the least power of two at least $2^{14}j^6R$, so $m\le2^{15}j^6R$.
We build a set in $U$ with $m$ designated vertices such that deleting
any subset of those vertices leaves a tiling with fewer than $j$
vertices uncovered.

Use a network with $m$ input positions, $m$ terminal positions, and
$L=2\log_2 m-1$ layers of switches. Each layer pairs its inputs. Each
pair has two output positions to which the two inputs can be routed
in either order. Outputs are identified by fixed bijections with the
inputs of the next layer, or with terminals at the last layer.

A network realizing every permutation exists by induction. Width
two requires one switch. For larger widths use input and output pair
layers with two width-$m/2$ networks between them, each receiving one
wire per input pair and supplying one wire per output pair. For a
desired permutation, form the bipartite multigraph on the input pairs
and output pairs, with one edge per input position to the pair of
its destination. This is 2-regular and decomposes into even cycles,
possibly of length two. Alternating two labels around the cycles gives
one edge of each label at each pair. Route each label through its own
smaller network, using the first and last switches to order the wires.
Each smaller network is asked to realize a permutation. This proves
the assertion and gives the stated layer count.

Give every input position $x$ of every switch a separate monochromatic
$(j+2)$-clique
$$
 \{x,u_0(x),u_1(x)\}\cup F_x,\qquad |F_x|=j-1.
$$
The $m$ inputs of the first layer are the designated vertices.
Choose $m$ additional distinct terminals in a list in which each
successive full block of $j$ is monochromatic. The final partial block
may be arbitrary. All these choices can be made disjointly by Ramsey's
theorem and greedy selection in $U$.

For each $x$ connect $u_d(x)$ to output $d$ of its switch, for
$d=0,1$, by paths of length at most $2D+1$. A nonterminal output is
the vertex at its input position in the next layer. For each path
forbid all reserved vertices except its two endpoints, including
every interior vertex of each earlier path. Paths to the same output
may share that endpoint. They have no other overlap, and their
interiors avoid all input cliques and terminals. The claim applies
at each stage, since $L\le29j$ by $m\le2^{15}j^6\,4^{j+2}$, and the total reserved size is
at most
$$
 m((j+2)L+1)+2mLj(2D+1)
 \le 2^{26}j^9 R=P .
$$
This bound also justifies the initial greedy choices, since
$|U|>8P$ and $P\ge R$. The reservoir consists exactly of the input
cliques, the terminal list and the path interiors.

Suppose $s$ designated vertices were deleted. Fix a permutation sending
them to the last $s$ terminal positions, and choose switch settings for
it. Process the layers in order, calling an input used if deleted or
covered in the preceding layer.

* For an unused input $x$, cover $F_x$ with $x$ and tile both paths
  including their initial $u_d(x)$ but excluding their outputs.
* For a used input $x$ routed to output $d$, cover $F_x$ with $u_d(x)$.
  Tile path $d$ omitting $u_d(x)$ and including its output. Tile the
  other path including its initial vertex and omitting its output.

The two inputs of each switch are routed to distinct outputs, so an
output is never covered twice. Exactly the images of the used inputs
are used in the next layer. At the end the uncovered terminals are a
prefix of length $m-s$. Group these into consecutive full blocks of
$j$, leaving fewer than $j$ vertices. This proves the reservoir
property.
