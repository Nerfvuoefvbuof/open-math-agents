# Sparse common receivers allow concentration in every link

**The common-receiver bounds alone cannot rule out the concentration in [ThinLinks, Sections 2 and 5](ThinLinks.md#2-what-failure-forces-on-the-same-set).** We give a construction satisfying those bounds, including the two local exclusions and a positive density of the seven-point patterns. Its links contain the required dense subsets at every pivot. The example has blue $t$-cliques. The full problem still requires using their assumed absence.

There is a stronger connection with the open Ramsey bound. A quadratic-exponent theorem just for the family constructed below would imply the same exponent for $R_3(4,t)$. The converse holds for this family too.

## 1. Statement

Take a sufficiently large multiple $n$ of seven. Partition the vertices into seven equal parts, called roles. Inside each role put **any** red triple system with no complete red four-set. All unspecified triples start blue. There is a way to add red triples with the following properties.

* Every 22-set has at least 440 blue triples and every 23-set has at least 512. This avoids the [two-order family](TwoOrders.md).
* For **every** qualifying $(Q,d)$ in the [weighted receiver condition](Extensions.md#2-the-weights-and-the-two-cutoffs), the number of receivers missing at most $d$ pairs is at most $1260 n^{1/100}$. This also holds for any seven-set with at most four blue triples and $d=0$. In particular the sharper compatible-receiver test in [ThinLinks](ThinLinks.md#2-what-failure-forces-on-the-same-set) holds with the exceptional graph empty.
* Every transversal of the seven roles has exactly two blue triples, on disjoint sets of roles. The probability of the specified labeled pattern in seven independent draws is at least $7^{-7}$.
* For every vertex $x$ and each role different from its own, its red link $L_x$ on that role splits into disjoint sets of size at most $2n^{1/100}$ with no edges between sets. Its ordered edge and triangle densities on that entire role are at most $14 n^{-99/100}$. Nevertheless the link has many dense subsets as described below.
* Every blue clique meets at most three roles. Its size is at most three times the largest blue clique in the starting interiors.

For the concentration assertion let $n\ge 2^{t^2}$ and take $t$ sufficiently large. Use the constants $A,\beta,M,h,\tau,\lambda,B$ of [ThinLinks](ThinLinks.md#1-a-sufficient-condition), with arbitrary fixed $A\ge1$ and $0<\beta<1$. For **every** $x$ and every set $Y$ of at least $n^{1-1/t}$ other vertices, there are at least
$$
|Y|/(4n^{1/100})
$$
pairwise disjoint sets $S\subseteq Y$. For each there is a $Z\subseteq S$ such that

1. $|Z|\ge M$, the ordered edge density of $L_x[Z]$ is at least $1/10$, and $L_x[Z]$ contains a clique of size $h$.
2. Every distinct pair of points in $Z$ has at least $\lambda |S|$ common neighbors in $L_x[S]$.
3. $|Z|\ge |S|\tau^{\lceil 3\log_2 |S|/(Bt)\rceil}/2$.

Thus one can take $T=Z$ in the earlier concentration conclusion. Even the sets $S$ carrying the common neighbors are disjoint. On a role different from that of $x$, one may start with that entire role as the sparse domain of the seven-point argument. All of these properties hold in the same coloring.

## 2. How to color the triples

Before making the sparse additions, color every triple on three different roles red except those using $123$ or $456$. Keep triples meeting exactly two roles blue. Keep the chosen interiors. Call this the base coloring.

Independently choose two collections of random variables.

* For every ordered pair of different vertices $x,y$, choose $f_x(y)$ uniformly from $1,\ldots,m$ with $m=\lceil n^{99/100}\rceil$.
* For every unordered pair $y,z$ in the same role, choose a number $g(y,z)$ uniformly from $1,\ldots,7$.

All variables within each collection are independent as well. A triple can acquire red through a choice of one of its vertices $x$ as center. With $y,z$ the other two vertices, the rule is
$$
y,z\text{ have the same role},\qquad f_x(y)=f_x(z),\qquad
g(y,z)=\operatorname{role}(x).
$$
Make the triple red if at least one center works. We call these extra requirements the added triples, even if the base was already red. The value of $g$ permits a given pair to be used by only one role of centers. This point matters for small mixed sets.

### Three simultaneous properties

With probability tending to one the choices satisfy all the following.

**Small sets.** For any set $Q$ of $r\le23$ points and each $x\in Q$, group $Q\setminus\{x\}$ by the pair of values $(\operatorname{role}(y),f_x(y))$. Write $j_x$ for the sum of $b-1$ over its nonempty groups of size $b$. Then
$$
\sum_{x\in Q}j_x\le r. \tag{1}
$$
Indeed a fixed grouping with total $L$ requires equalities of probability at most $m^{-L}$ by independence of the ordered labels. There are only a bounded number of grouping patterns per set. The union bound for a violation at size $r$ is $O(n^{r-0.99(r+1)})=o(1)$, uniformly over the 23 sizes.

**Sizes and pair degrees.** Every label class of every center has size at most $2n^{1/100}$. Also, for each fixed pair $y,z$, at most $2n^{1/100}$ third points $x$ have $f_x(y)=f_x(z)$. Both counts are binomial with mean at most $n^{1/100}$. Chernoff bounds and a polynomial union bound suffice. Thus every pair belongs to at most $6n^{1/100}$ added triples, allowing either endpoint or the third vertex as center.

**Each of the seven pair colors is dense.** Within each role, every subset of at least $n^{1/500}$ points has ordered pair density at least $1/10$ in each color of $g$. For size $w$ and a particular color, the unordered count is binomial with mean $\binom w2/7$. The failure probability is at most $\exp(-c w^2)$ for an absolute $c>0$. Sum over at most $n^w$ sets and the seven colors. This works for all indicated $w$.

Fix such choices. None of these three properties depends on the interior colorings.

## 3. Why the links concentrate

Fix $x$ and $Y$ as in Section 1. Group $Y$ by role and by label at $x$. There are at most $7m$ groups. Groups smaller than $n^{1/200}$ account for at most $7m n^{1/200}=o(|Y|)$ points since $t$ is sufficiently large. The others each have size at most $2n^{1/100}$, giving at least $|Y|/(4n^{1/100})$ groups of size at least $n^{1/200}$.

Use each such group as $S$. On any subset of $S$ of size at least $n^{1/500}$ the link contains the pair color of $x$'s role, of ordered density at least $1/10$. Apply [dependent random choice](ThinLinks.md#3-finding-many-common-neighbors-at-controlled-cost) on $S$ to obtain $Z$ of the stated size with the required common neighbors. Indeed $\log |Z|\ge (1-o(1))\log |S|$ since $\log t/t\to0$ and $\log |S|\ge t^2\log(2)/200$. In particular $|Z|\ge n^{1/250}\ge M$ for sufficiently large $t$. Greedily taking a point of at least the average degree and continuing in its neighborhood retains a tenth at each step. This gives the $h$-clique since $|Z|10^{-h}\ge n^{1/500}$. The subsets $S$ for different groups are disjoint.

If $Y$ is contained in one other role, an edge in $L_x[Y]$ can only come from the rule at $x$. There are no edges between different label groups. The degree bound $2n^{1/100}$ on the full other role gives the densities asserted in Section 1, since ordered triangle density is at most ordered edge density. This proves concentration even inside a link domain that is extremely sparse overall.

## 4. Elementary interior bounds

Write $T_k$ for the following **lower bounds** on the number of blue triples of a $k$-set inside a role before additions.

| $k$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $T_k$ | 0 | 0 | 0 | 0 | 1 | 3 | 6 | 12 | 20 | 30 | 44 | 61 |

| $k$ | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $T_k$ | 82 | 107 | 137 | 172 | 212 | 258 | 310 | 369 | 435 | 508 | 589 | 678 |

For context, exact small Turán numbers have been studied computationally, including in [Zou's thesis](https://repository.rit.edu/theses/651/). The weaker bounds needed here have short proofs. Start with $T_4=1$. Sum over single-point deletions to get $T_k=\lceil kT_{k-1}/(k-3)\rceil$, except for the two improvements below. Degrees and pair degrees in this paragraph count blue triples.

**Seven points.** The deletion bound gives eleven. If there were exactly eleven, each degree would be at most five and their sum would be 33. The degrees are thus six fives and a three, or five fives and two fours. Removing a degree-five point leaves six triples on six vertices. This system is regular of degree three by $T_5=3$ and the degree sum. Therefore a degree-three point would have pair degree zero with every degree-five point, impossible in the first case. In the second case each pair of a degree-four and a degree-five point has pair degree one. The pair of degree-four points then has pair degree $8-5=3$. There is exactly one blue triple at each degree-four point using two degree-five points. This leaves six blue triples entirely on the five high points. Take one low point. Its single blue pair among the high points can cover at most three of their four red triples, leaving a red four-set with the low point. This contradiction proves twelve.

**Ten points.** The deletion bound gives 43. At equality the maximum degree is at most thirteen, so nine points have degree thirteen and one has degree twelve. Deleting any high point leaves thirty triples on nine points, regular of degree ten by $T_8=20$. Each pair through the low point has degree two, giving $9\cdot2$ instead of $2\cdot12$ incidences.

**Attaching a receiver.** Suppose $k$ points are in the same role as an outside vertex $y$ that misses at most $d$ pairs there in the base coloring. The blue count on the $k$ points is at least
$$
B(k,d)=\max\{T_k,\ T_{k+1}-d,\ \binom k3-(k-2)_+d\}. \tag{2}
$$
The second bound adjoins $y$ before counting. The third follows because every red triple on the $k$ points must contain a pair missed by $y$, to avoid a red four-set. Here $(a)_+=\max(a,0)$.

## 5. Checking all the receiver and local thresholds

For $6\le r\le21$, let $b_r(d)$ be the largest allowed blue count in the weighted [criterion (1)](Extensions.md#2-the-weights-and-the-two-cutoffs) at $d$ misses. Set it to $-1$ if no nonnegative count qualifies, and raise $b_7(0)$ to four for the extra test. The caps are nonincreasing in $d$. We will prove that if $y$ misses exactly $d$ pairs of an $r$-set $Q$ in the **base**, then the **final** blue count in $Q$ is greater than $b_r(d)$. At $r=22,23$ we use the fixed caps 439 and 511 without a receiver.

### A source in one role

Let $j=\max_{x\in Q} j_x$, so $0\le j\le r-2$. A group of size $b$ accounts for at most $\binom b2$ additions at cost $b-1$ in (1). Since $b\le j+1$, the number of additions in $Q$ is at most $\lfloor r(j+1)/2\rfloor$.

Delete a center achieving $j$. The remaining groups have total cost at most $r-j$, since restricting the groups of another center cannot increase cost. Their additions number at most
$$
L=\min\left\{\left\lfloor (r-j)(j+1)/2\right\rfloor,\binom{r-j+1}2\right\}.
$$
The second bound follows by putting the entire remaining cost in one group. No triple surviving the deletion can use the deleted center.

Write $B(k)=B(k,d)$ for a receiver in the role. A receiver outside the role misses every pair in the base, so $d=\binom r2$ and the same formula reduces to $T_k$ for $k=r,r-1$. With no receiver just take $B(k)=T_k$. The final blue count is at least
$$
\max\{ B(r)-\lfloor r(j+1)/2\rfloor,\ B(r-1)-L\}. \tag{3}
$$

### A source in several roles

Let $a_i$ be the role counts, $k=\max_i a_i$, and $R=\sum_i\binom{a_i}2$. The number of additions is at most
$$
J=\min\{\lfloor kr/2\rfloor,\ kR\}.
$$
Indeed each group has size at most $k$, so (1) gives the first bound. Each pair in one role has only one permitted role of centers by the rule for $g$, giving the second. The blue lower bound without using a receiver is
$$
b=\sum_i\left(T_{a_i}+(r-a_i)\binom{a_i}2\right)
  +a_1a_2a_3+a_4a_5a_6-J. \tag{4}
$$
The three terms before the deduction count triples internal to one role, meeting exactly two roles, and transversal on the two omitted role triples.

For a base receiver of role $j$ let $i=a_j$, and let $P_j$ be the product of the two other multiplicities in the omitted role triple containing $j$, or zero for role seven. If the receiver misses $e$ pairs internal to role $j$, the number of misses is
$$
d=i(r-i)+R-\binom i2+P_j+e.
$$
The first term comes from pairs with just one endpoint in role $j$. The second and third together count pairs within other roles. The fourth counts the missing transversals. Replace (4) by $b+B(i,e)-T_i$ in this case.

### Finite comparison and conclusion

The [integer checker](check_concentration.py) reconstructs the caps from the strict weighted inequalities, using all admissible orders and receiver sizes. It checks (3) for each $j,d$ and (4) with the attachment correction for all feasible multiplicities, receiver roles and $0\le e\le\binom i2$. Sorting within each of the role triples $123,456$ preserves every comparison. Cases with negative cap are automatic. For orders 22 and 23 it uses just the blue lower bounds without an attachment. The minimum margins over the caps are as follows.

| $r$ | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| One role | 7 | 2 | 1 | 4 | 4 | 6 | 10 | 13 | 11 |
| Several | 2 | 3 | 3 | 4 | 4 | 7 | 9 | 11 | 13 |

| $r$ | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| One role | 17 | 20 | 18 | 15 | 15 | 8 | 13 | 14 | 18 |
| Several | 19 | 25 | 29 | 28 | 26 | 26 | 34 | 22 | 29 |

The margins at 22 and 23 prove the local exclusions. If $(Q,d_0)$ qualifies, every final receiver at tolerance $d_0$ must use at least one added triple. Otherwise its base count $d$ of misses is at most $d_0$, so the final blue count on $Q$ would be at most $b_r(d_0)\le b_r(d)$, contrary to the comparison. This also treats $d_0>\binom r2$ by monotonicity. Taking the union of the added completion lists on at most $\binom{21}2=210$ pairs gives the promised bound $1260 n^{1/100}$.

## 6. Blue cliques and the strength of the remaining problem

A blue clique meets at most three roles since among four distinct roles some triple is red. Inside each role the additions can only decrease the largest blue clique.

Conversely, in any one role we can find a set of size $\lfloor n^{3/10}\rfloor$ containing no added triple. A uniform sample of that size has expected number of added triples $O(n^{9/10} n^{-99/100})=o(1)$ by the pair-degree bound. On such a set the original interior is unchanged.

These observations have three consequences.

1. Taking all interiors blue gives an unconditional counterexample to the proposed **exclusion of concentration from receiver bounds alone**. It contains a blue $t$-clique when $n\ge 2^{t^2}$ and $t$ is large.
2. One can make the maximum blue clique as small as $O(\log n/\log\log n)$ by taking the interiors from [Fox and He, Theorem 1.1](https://arxiv.org/pdf/1909.05988). Their systems have at most two red triples on four vertices. The unchanged sample still contains a blue $t$-clique in our range by the [one-center argument](OneWay.md#2-the-tree-and-the-counts).
3. Write $\mathcal C$ for the family built in Section 2 with all three simultaneous properties, allowing arbitrary red-four-clique-free interiors. The assertion that every member on $n\ge 2^{C t^2}$ has a blue $t$-clique for some absolute $C$ is **equivalent** to $R_3(4,t)\le 2^{O(t^2)}$. Indeed this Ramsey bound suffices on the unchanged sample, increasing $C$ as needed. Conversely, take seven copies of an arbitrary coloring on $m$ vertices without a red four-clique. A guaranteed blue $3t$-clique in the construction on $7m$ vertices has at least $t$ points in a single role. They were already blue in the original coloring. Taking $m\ge 2^{9Ct^2}$ suffices.

### A version with sparse triangles on every full link

One may instead use **just one role**, keep an interior with at most two red triples on every four points, and add triples by the same label equalities with every pair selector fixed to this role. The one-role calculation of Section 5 is unchanged. Every link is a triangle-free graph plus edges of maximum degree at most $6 n^{1/100}$, so its full ordered triangle density is at most $18 n^{-99/100}$ by specifying which of the three edges is added. Each label group is now an actual clique in the center's link. The same disjoint-set argument applies, taking $Z=S$. This variant gives up the frequent seven-role pattern.

Thus concentration persists even under very small receiver bounds. The example does not refute the desired hypergraph Ramsey upper bound. [An additional sufficient condition](SupportedPairs.md) explains how a proof can ignore large intersections on some pairs while using the absence of a blue clique.

## 7. Verification

[Lean](Erdos161Concentration.lean) checks twelve finite steps, including the deletion rounding, arithmetic for the two small orders, and the bounds used to count additions and possible receivers. The [Python checker](check_concentration.py) performs the threshold comparisons separately, including 3,340,980 mixed comparisons. The construction, probability estimates, reduction and equivalence are written proofs. With Erdos161ThinLinks.olean built, run

~~~sh
lake env lean -o Erdos161Concentration.olean Erdos161Concentration.lean
python check_concentration.py
~~~
