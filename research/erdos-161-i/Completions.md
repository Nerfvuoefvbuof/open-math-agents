# A sufficient condition on red completions, and the minimum graph density

Use the [local Ramsey question](Cover.md#1-statements-and-quantifiers). Every red triple has at least one pair belonging to a graph $G$ on the same $n$ points, and $G$ has edge density at most $K/t$ for fixed $K>0$. Define
$$
d_R(xy)=|\{z:\{x,y,z\}\text{ is red}\}|.
$$
Call a graph edge heavy if $d_R(xy)\ge13n/14$. Write $F$ for the graph of heavy edges, $J=G\setminus F$. All graph densities use the number of unordered pairs as denominator.

## 1. Result

Suppose every 26-set has at least 572 blue triples. For $n\ge2^{t^2}$ and all sufficiently large $t$ the following hold.

* **If the density of $J$ is at most $t^{-A_K-1}$, there is a blue $t$-clique.** One possible choice is $D=1+1250K$ and $A_K=\lceil100000 D\rceil$.
* More generally if there is no blue $t$-clique, there is a set of at least $n/25$ points on which $F$ has no clique of size $t^{244}$. There is a subset of $\Omega_K(t^3/\log t)$ points containing no heavy edge at all. Every red triple on this latter set has to be covered by $J$.

This uses only one of the fourteen tests. The exceptional density in the first conclusion is deliberately very small. [Section 5](#5-why-the-edge-count-alone-is-difficult) explains the obstruction to an argument using graph density alone.

## 2. Packing thirteen points at a time

Assume there is no blue $t$-clique. First, every set of at least $M=t^{244}$ vertices contains thirteen vertices with at least eighty red triples. Indeed in any such set of size $m$ a uniform $t$-subset contains at least one red triple. The red density among triples is at least $1/\binom t3$. Three independent uniform draws give a genuine red triple with probability at least $t^{-3}$ for large $t$, allowing for collisions. Replace the three positions successively by four, four and five copies as in [the duplication argument](Routing.md#duplicating-positions). All eighty transversal triples are red with probability at least $t^{-240}$, exceeding the collision bound $78/m$. This proves the claim.

Now take an inclusion-maximal disjoint collection of 13-sets which are cliques of $F$ and each have at least eighty internal red triples. Write $r$ for the number of sets. For any two of them $X,Y$, at most
$$
2\binom{13}3-160=572-160
$$
blue triples are internal to the two sets. The 26-test therefore requires at least **160 mixed blue triples** on $X\cup Y$.

Each such triple uses one pair in one packed set and a third vertex in another. That pair is heavy and has at most $n/14$ blue completions in the entire host. Counting across all unordered pairs of packed sets gives
$$
160\binom r2\le r\binom{13}2\frac n{14}.
$$
Thus $13r\le 13+(13\cdot78/1120)n<24n/25$ for large $n$, including the case $r=0$. On the remaining set $W$ of size at least $n/25$, the graph $F$ cannot contain an $M$-clique. Such a clique would contain another eligible 13-set by the first paragraph. This proves the first structural restriction.

## 3. An elementary sparse graph estimate

Let $Q$ be any graph on $m\ge t$ vertices with edge density at most $D'/t$, $D'\ge1$, and no clique of size $M=t^{244}$. If its independence number $s_0$ is at most $t^3$, then
$$
\log_t(m/4)\le 3000D' s_0/t. \tag{1}
$$

Discard vertices with degree above $2D'm/t$, leaving at least $m/2$ vertices. Take a maximum independent set $S$ in the remaining graph. Give each remaining vertex $x$ the label $I(x)=S\cap N[x]$, using the closed neighborhood. The labels are nonempty by maximality and
$$
\sum_x |I(x)|\le |S|(1+2D'm/t)\le 3D's_0m/t.
$$
So at least $m/4$ vertices have label size at most $b=\min(s_0,\lfloor12D's_0/t\rfloor)$. In particular $b\ge1$.

There are at most $(s_0+1)^b$ such labels, by listing a label in increasing order with padding. Every class with a common label $I$ has independence number at most $|I|$. Otherwise an independent subset of it could replace $I$ in $S$, since its members have no neighbors in $S\setminus I$ and cannot themselves be in $S\setminus I$.

The ordinary graph Ramsey bound gives at most $\binom{M+b-1}b\le(M+b)^b$ vertices in any such class. This bound follows by the usual induction splitting at a vertex into neighbors and nonneighbors and adding the two smaller Ramsey bounds by Pascal's identity. Thus
$$
m/4\le ((s_0+1)(M+b))^b\le t^{250b}
$$
for large $t$, which proves (1). Applied to $F[W]$ with $D'=D$, since restricting to $W$ increases density by a factor of at most 1250, this gives the claimed independent subset. Indeed $\log_t(|W|/4)=\Omega(t^2/\log t)$, and an independence number above $t^3$ already suffices.

## 4. Allowing exceptions

Suppose $J$ has density at most $t^{-A_K-1}$. Take a uniform sample of $m=t^{A_K}$ points of $W$. Its expected number of $J$-edges is at most $1250t^{-A_K-1}\binom m2=o(m)$, and its expected $G$-density is at most $D/t$. By Markov's inequality some sample has at most $m/2$ edges of $J$ and $G$-density at most $4D/t$.

Delete one endpoint per sampled $J$-edge. At least $m/2$ points remain and the induced graph $G$ there has density at most $32D/t$. It equals the induced graph $F$, so it has no clique of size $M$. Its independence number is below $t$, since an independent $t$-set of $G$ has every triple blue. By (1),
$$
\log_t(m/8)\le3000\cdot32D.
$$
This contradicts $A_K\ge100000D$ for large $t$. This proves the sufficient condition.

## 5. Why the edge count alone is difficult

If $K\le1$, the independent-set bound already gives a blue $t$-clique for $n>t^2$. Indeed the expected number of vertices preceding all their neighbors in a uniform order is $\sum_x1/(1+\deg x)\ge n/(1+(n-1)/t)>t-1$. These vertices are independent.

Here is a limitation immediately beyond that argument. **Even the proposed quadratic-exponent theorem restricted to minimum-size covering graphs compatible with independence number below $t$ would imply**
$$
R_3(\mathcal F,u)\le2^{O(u^2)},\qquad
R_3(4,u)\le2^{O(u^2)},
$$
where $\mathcal F$ is the [eleven-order family](Tournament.md#1-the-family-and-the-equivalence). Minimum size here refers to the minimum number of edges of a graph on $n$ vertices with independence number less than $t$. The implication concerns $n$ divisible by $t-1$.

To prove it take $t=3u$ and $b=t-1$. Suppose there is a coloring on $m$ vertices avoiding the red family and a blue $u$-clique. Take $b$ disjoint copies as tags. On $n=bm$ vertices let $G$ be the union of the complete graphs inside the tags. Its independence number is $b$ and its edge density is
$$
\frac{m-1}{bm-1}<\frac1{t-1}.
$$
It attains the lower bound $n/(1+\bar d)$ for the independence number, with $\bar d$ the average degree. Therefore no graph with fewer edges has independence number below $t$.

Orient the pairs of tags by a tournament with outdegrees at most $\lceil(b-1)/2\rceil$. For odd $b$ use the cyclic orientation with half the other tags ahead, and for even $b$ delete one vertex of that tournament on $b+1$ tags. Color three distinct tags blue. For a pair from tag $X$ and one vertex from a different tag $Y$, color the triple blue precisely when $X\to Y$. All red triples are covered by $G$.

A blue clique can repeat at most one tag, since two repeated tags would require both directions on the same pair. With no repetition it has at most $t-1$ vertices. With a repeated tag it has fewer than $u+\lceil(b-1)/2\rceil<t$ vertices, as every other occupied tag must be an out-neighbor.

Finally all fourteen local counts hold. Apply the [tournament charge inequalities](Tournament.md#3-charging-a-main-group) with successor load zero to this single group of tags. At orders 15 through 22 the second-price row gives at least $39v-582$ blue triples. At orders 23 through 27 the first-price row gives at least $78v-1456$. At order 28 the first cutoff gives at least $730>728$. These conclusions can be checked by the [finite partition script](check_tournament.py).

Thus the asserted theorem for such covers would bound $m$ by $2^{O(u^2)}$. The ordinary four-clique consequence follows because every family member contains a four-clique. This construction proves an implication only. No counterexample to either Ramsey bound is assumed to exist. For every fixed $K>1$ the displayed graph density is eventually below $K/t$.

## 6. Verification and remaining case

[Lean](Erdos161Routing.lean) checks the arithmetic for the 13-set count, the packing inequality and the tournament clique sizes. The graph extraction, sampling and implications are written proofs. The general case allows $J$ to have density of order $1/t$, far larger than the exceptional density treated in Section 4. The large set independent in $F$ need not be independent in $J$.
