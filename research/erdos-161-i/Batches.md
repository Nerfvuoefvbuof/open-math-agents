# How sparse can equality be?

The following construction is **conditional**. It neither supplies an unconditional example of equality nor proves the quadratic Ramsey bound. It shows that a fixed improvement in either of two density coefficients would prove that bound. Section 7 gives an additional equivalence for the number of disjoint sets with perfectly colored triples between them.

## 1. Result

Use the [smaller test](Boundary.md#1-what-is-ruled-out-and-what-remains) with any fixed admissible $a$. Suppose there is no $C$ such that $R_3(t,t)\le2^{Ct^2}$ for all sufficiently large $t$. Then for arbitrarily large admissible $T$ there are colorings satisfying **all** of the following.

* Both first-price optimizers omit precisely the complete triple systems on groups of fourteen. Both colors attain equality at the two prices, including the local tests. These conclusions hold for every choice of optimizers.
* There are disjoint red and blue regions $Z$ of size $(1/2-o(1))N$ each, with $q=T/14$ equal parts in each. In each region the minority color has density $(196+o(1))/T^2$. No minority triple meets three parts.
* In the notation of [the crossing bound](Sparse.md), for **each** region
$$
\frac{e_{21}(Z)}{\binom{|Z|}3}=\frac{2205/2+o(1)}{T^3}.
\tag{1}
$$
The estimates hold also for the parts obtained by the fiber construction of [PairCover.md](PairCover.md). With just the first-price requirement, a variant realizes $(882+o(1))/T^3$ instead.

In particular the crossing bound is sharp conditional on failure of the quadratic Ramsey bound. A fixed improvement even on just one side of every such pair of regions, at some fixed $a$ and all sufficiently large test sizes, would settle the triples endpoint. The examples can have both nearly all minority triples inside the parts and a precise structure on the remaining fraction.

## 2. Parameters

For later use let $3\le m(t)\le t$. Write $R_3(m,t)$ for the least size forcing a red $m$-clique or a blue $t$-clique. Assume for each positive integer $B_0$ there are arbitrarily large $t$ and colorings of $n=2^{B_0t^2}$ vertices with neither clique. The diagonal hypothesis uses $m(t)=t$.

Take $F$ tending to infinity through integers. For **each** $F$ first choose $B_0\ge a(2^{157}F)^2$, then choose a sufficiently large $t$ as above. Use the first odd positive $j$ with
$$
w=78j,\quad K=2^w,\quad T=7(K-4)\ge Ft.
$$
Consecutive such sizes have ratio tending to $2^{156}$, so $T<2^{157}Ft$ and $n\ge2^A$ for $A=aT^2$. Thus $t=o(T)$. As in [Boundary.md](Boundary.md), $210\mid T$, $s=(A-w)/78$ and $w=\log_2 T+O(1)$.

Use the two halves and two layers of [the earlier construction](Boundary.md#2-a-coloring-under-the-failure-hypothesis). Modify its main layer, called layer 0, in each half. Put
$$
\theta=8/15,\qquad b=\lfloor\theta T-5000t\rfloor,\qquad
l=\lfloor T/8\rfloor,\qquad n_0=ln,\qquad P=Tb/7.
$$
There are $q$ groups in the main layer of each half, $b$ tags per group, $l$ subtags per tag and $n$ vertices per subtag. For large $T$, $b\ge T/2$. In each half partition the $q$ groups into batches of between $1000m(t)$ and $2000m(t)$ groups, possible since $m(t)=o(T)$ by distributing the remainder. Put the groups of each batch in a directed cycle. The successor of a group is the next group in its cycle.

The rare layer, called layer 1, still has $M=13T/15$ tags in groups of fourteen per half. Its tag size and the total size are
$$
d=A-72s,\qquad n'=C_0 Pn_0\,2^{-d},\qquad N=Pn_0+2Mn',
$$
with a fixed integer $C_0>4\cdot14!$. This gives integral $2^{72s}\le n'\le n$ for large $T$, $N/n_0=P+o(1)$ and $N/n'=2^d/C_0+2M$.

## 3. Coloring

In the red half, use the base coloring inside each subtag and its restriction inside each rare tag. The rare layer uses the degree-36 triple system $J$ and the same rules as [before](Boundary.md#2-a-coloring-under-the-failure-hypothesis). A triple spanning layers is blue. In each main group orient all pairs of its tags with maximum outdegree at most $b/2$. For instance use cyclic order and direct to the next $\lfloor(b-1)/2\rfloor$ tags, orienting any remaining antipodal pairs arbitrarily.

Use the following main-layer rules.

* **One tag.** Three distinct subtags give blue. Exactly two subtags give red.
* **One group, several tags.** Three distinct tags give blue. For two vertices of tag $i$ and one of tag $j$, give blue if $i\to j$ and red otherwise.
* **Several groups.** Give red except in the following two cases. A pair in one tag with its third vertex in the successor group gives blue. A pair in one subtag with the third vertex in any other group of its batch also gives blue.

Reverse all colors in the blue half. Use the color opposite to the half used twice for triples spanning halves. In particular **every triple in one main layer crossing batches has that layer's majority color**.

## 4. Localizing a winner

We target red. For $z$ active positions, $h$ omissions, information $I$ and price $p\in\{s,2s\}$, the cost is $A(T-z)+ph+I$. Prescribing distinct tags in the main comparison, or using the rare comparison, still gives the [upper bounds](Boundary.md#3-locating-the-active-entries)
$$
26sT+O(T\log T),\qquad AT-48sM+O(T)
$$
at the respective prices. Therefore a winner has $z\ge (8/15)T-o(1)$ at either price, using $A=78s+w$ and $A=\Theta(T^2)$. Its omitted degree at each position is at most $D=78$ or $39$, respectively.

In a surviving placement every wrong triple must be omitted. In any subset of its positions, joining the pairs in omissions gives maximum degree at most 156, so greedy independent selection gives a red clique of at least a $1/157$ fraction. Each subtag or rare tag thus has at most $157m(t)$ entries on the red side and $157t$ on the blue side.

**Blue half.** A main tag has at most $\max(l,157t+78)=l$ entries. Indeed two in one subtag make wrong triples with every other subtag of that tag. If two groups are occupied, take a pair from different groups. Any third entry in a different tag from both makes a wrong triple, so the main layer has at most $2l+78$ entries.

In just one occupied group, consider the tags with at least two entries. Any one of them has at most 78 out-neighbors among these tags. Each such neighbor contributes a wrong triple through any fixed entry of the first tag, using two entries in the neighbor, by color reversal. Counting arcs bounds the number of these tags by 157. If none has at least fourteen entries there are at most $b+157\cdot12$ entries. A tag with at least fourteen entries must point to every other occupied tag, since otherwise a single entry of an in-neighbor would see at least $\binom{14}2>78$ wrong triples. There can be only one such large tag and the total is at most $l+b/2+157\cdot12$.

The blue rare layer has at most $157\cdot14t$ entries as before, since a red clique meets at most fourteen rare tags there. By $b=\lfloor(8/15)T-5000t\rfloor$ the combined bounds leave a number of red-half entries tending to infinity. Even one blue-half entry would see too many wrong triples with pairs of these entries. So all entries lie in the red half. A mixed-layer pair there makes wrong triples with every other entry. Hence only one layer is used.

**Red half.** In the rare layer all entries have distinct tags, exactly as before. In the main layer a tag holds at most $314m(t)+78$ entries, by picking two different subtags if present and using the wrong triples with all other subtags. A group similarly holds at most $628m(t)+234$ entries. If a subtag is repeated, the whole batch has at most
$$
628m(t)+312
$$
entries, since every entry of another group of that batch gives a wrong triple with the repeated pair. We compare this with a batch free of subtag repetitions next.

## 5. A score bound around a cycle

Write
$$
(D,B,U)=(78,14,728)\ \text{or}\ (39,10,270),\qquad
f(v)=Dv-\binom v3,\qquad P_*(v)=f(\min(v,B)).
$$
In each case $U=f(B)$ is the maximum of $f$ on the nonnegative integers. The score before information is $Az-ph=p(Dz-h)+wz$. We bound the integer $Dz-h$.

In a batch with no repeated subtag, consider one group with $v$ entries, having positive tag occupancies $r_i$. Write $u$ for the number of entries in its successor. Each $r_i\le B$ since all triples inside a tag are wrong. Also $v\le2B$. Indeed a position in a largest tag of size $r$ has wrong degree at least
$$
\binom{r-1}2+\frac{(v-r)(v-2r)}2,
$$
counting also pairs in two other distinct tags. For $v\ge2B+1$ the expression increases in $v$ and decreases in $1\le r\le B$. At $v=2B+1,r=B$ it is $85.5$ or $41.5$, respectively, above $D$.

Charge to the group its internal wrong triples and those wrong triples with two positions there and one in its successor. Denote $Dv$ less this charge by $W$. If every within-group triple on exactly two tags were red, we would have equality in
$$
W\le f(v)+\sum_i\binom{r_i}2(v-r_i-u).
\tag{2}
$$
Our orientation can only reduce $W$. We claim
$$
W\le U+P_*(v)-P_*(u).
\tag{3}
$$

For $u\ge1$ each summand in (2) is bounded by $r_i\max(v-u-1,0)^2/8$, by bounding the product $(r_i-1)(v-u-r_i)$. The finite inequality used here is
$$
8[U+P_*(v)-P_*(u)-f(v)]>v\max(v-u-1,0)^2
$$
for $0\le v\le2B$, $1\le u\le2B$ outside the rectangle $v\le B,\ u\ge B-1$. It is checked by [Lean](Erdos161Batches.lean) for both parameter rows. It can also be checked by evaluating the displayed integer difference over those ranges. Its minimum outside the rectangle is 82 or 48 respectively. Inside the rectangle $P_*(v)=f(v)$ and $P_*(u)\le U$. Every repeated tag contributes strictly negatively in (2), so equality in (3) requires all tags distinct and $f(\min(u,B))=U$.

For $u=0$ and $v\le B$, use $W\le Dv<U+f(v)$ since $\binom B3<U$. For $v>B$ the right side of (3) is $2U$. In the expression on the right of (2), merging the two smallest positive tag sizes $x,y$ while at least three remain increases the expression by
$$
xy\big(v-3(x+y)/2+1\big)>0
$$
since $x+y\le2v/3$. This is a numerical comparison and the merged sizes need not satisfy the degree cap. The final expression with at most two tags is $f(x)+f(y)\le2U$, allowing an empty tag. Equality without any merger would require two maximizing sizes, both at least two. The orientation then makes at least one of their mixed triples wrong. Thus (3) is strict whenever $u=0$.

The potential terms in (3) cancel around the cycle. A batch of $g$ groups contributes at most $Ug$. If it has a repeated subtag, even its gross reward $D(628m(t)+312)$ is strictly below $Ug$ since $g\ge1000m(t)$. Summing over batches, counting every wrong triple and allowing extra omissions gives
$$
Dz-h\le Uq.
\tag{4}
$$
At $D=78$ equality requires exactly thirteen or fourteen entries per group, all on distinct tags, with precisely the within-group omissions. Indeed equality forces every group to have size at most $B$ and to have maximizing size as the successor of its predecessor.

## 6. Winning patterns and densities

For any optimizer, use a layer carrying at least half the probability in the target half, incurring at most one bit of information loss as in [the earlier comparison](Boundary.md#4-the-two-competing-costs). In the main layer at $s$, a strict loss in (4) costs at least $s$ versus the full comparison before information, since $z\le T$. This dominates the $O(T\log T)$ information allowance. At $2s$ the normalized score of this layer is at most
$$
\frac{2s\cdot270q+wT}{AT}=\frac{45}{91}+o(1)<\frac8{15}+o(1)
$$
and loses to the rare comparison. All rare-layer costs and deletion comparisons are unchanged. They leave only the full rare pattern at $s$, and at $2s$ its groups may each be short by at most one. Extra omissions are excluded in these possibilities.

A main winner at $s$ uses at least $13T/14>M$ positions and so has no rare placements. Conversely, any remaining rare pattern with $y$ vacancies has maximum omitted degree at most 36 and
$$
39z-h=39(M-y)-(12M-36y)=27M-3y>270q,\qquad 0\le y\le M/14.
$$
This contradicts (4) with $D=39$ in any main placement. That numerical bound uses only the degree cap and applies even if the pattern is being tested at price $s$. The localization in Section 4 also applies directly to both full comparisons, which use at least $M$ entries.

For main patterns with $y$ vacancies the integer score in (4) is exactly $728q$, so every placement uses only distinct tags. The [placement counts](Boundary.md#5-counting-placements-and-breaking-the-tie) therefore apply with $n_0$ in place of the old main tag size. In particular the full pattern has $q!(b)_{14}^q$ placements on tags. The probability ratio for $y$ vacancies is at most
$$
\left(\frac{N/n_0}{b-13}\right)^y<K^y\quad (y>0)
$$
because $N/n_0=Tb/7+o(1)$ and $b\ge T/2$. Thus no vacancy can repay the cost $wy$. For the rare pattern the same comparison as before uses $14!N/n'<2^d$. Finally the full main and rare information costs are
$$
\frac{13}{14}T\log_2 T+O(T),\qquad dM-\frac M{14}\log_2 T+O(T),
$$
since $b/T\to\theta>0$. The full rare cost at $s$ exceeds the main one by $(T/105)\log_2 T+O(T)$. This proves the same strictly preferred layers as in the earlier example. Keeping the same tags at any three slots still allows at least $(n_0-T)^3$ or $(n'-T)^3$ replacements. Every omitted triple is wrong throughout the survivor family. The [local test calculation](Boundary.md#6-equality-and-the-unresolved-step) gives
$$
q_s=h_s=26T,\qquad q_{2s}=h_{2s}=52T/5
$$
in each color.

Now take $Z$ to be either full main layer with its $q$ groups as parts. Use three independent uniform draws before conditioning them to be distinct. The conditioning changes probabilities by $O(1/|Z|)$. Three distinct tags in one group give minority density $q^{-2}(1-1/b)(1-2/b)$. All other within-group triples combined have density $O(1/(q^2b))$. A pair in one tag with the third entry in its successor group contributes exactly $3/(q^2 b)$ before conditioning. For an additional crossing minority triple the pair must share a subtag and the third vertex must be in the same batch. The extra density is at most
$$
\frac{3}{q b l}\cdot\frac{2000m(t)}q=o(T^{-3}).
$$
Hence the total minority density is $(196+o(1))/T^2$, and the crossing density is $(3\cdot14^2/\theta+o(1))/T^3$ as claimed. Every deviation from the ideal colors is covered by a same-tag pair, and there are $O(N^2/T^2)$ such pairs.

For the fiber version, every exact main tuple uses fourteen distinct tags in each group. With all other slots fixed, one slot can use any vertex of its group except those in the thirteen tags used by its companions. The other groups cannot be used since all placements are ordinary and the surviving blocks determine their groups. The intersection of the fourteen fibers is precisely the $b-14$ unused tags of that group. All slots are regular since $(b-13)n_0/L\to1$ for $L=N/K$. All vertices of each main layer have positive probability of belonging to their own color's union of intersections and zero for the opposite color. Consequently [the assignment to the two regions](Halves.md#7-making-the-regions-deterministic) retains these intersections. Replacing $b$ by $b-14$ in the density computation makes no change to the leading constants.

**First price alone.** Omit the rare layer, use $\theta=2/3$ in the choice of $b$, and retain the other main-layer rules. Then $N=Pn_0$ and the first comparison gives $z\ge(2/3)T-o(1)$. The same opposite-half estimates leave a diverging number of red-half entries. The score bound at $D=78$ and the vacancy comparison work unchanged. This gives $3\cdot14^2/(2/3)=882$.

## 7. How many separate sets can there be?

Fix $0<\alpha\le1$. The following are equivalent.

1. $R_3(\lceil t^\alpha\rceil,t)\le2^{Ct^2}$ for some constant $C$ and all sufficiently large $t$.
2. For some fixed admissible $a$ and all sufficiently large smaller test sizes $T$, simultaneous complete groups at the first price in both colors are impossible if there are at least $\lceil T^{1-\alpha}\rceil+1$ disjoint vertex sets of size at least $N/T^2$ each, with every triple in their union meeting at least two sets red.

The color red can be exchanged with blue. The equivalence still holds if the exclusion is restricted to simultaneous two-price equality, and even if it requires disjoint families of such sets on both sides in their respective colors.

To see that failure of 1 defeats all these exclusions, use Sections 2–6 with $m(t)=\lceil t^\alpha\rceil$. The batches in the red main layer have entirely red triples between them. There are at least
$$
\frac{q}{2000m(t)}=\frac{T}{28000m(t)}
$$
batches, which divided by $T^{1-\alpha}$ tends to infinity since $T/t\to\infty$. Each contains at least one whole group of size $(1+o(1))N/(2q)>N/T^2$. The other half gives the disjoint blue family. This construction also has (1).

Conversely, assume 1 and increase $C$ to a positive integer. Choose admissible $a>4C$ and put $n_*=2^{CT^2}$, $m_*=\lceil T^\alpha\rceil$. Each set has more than $n_*$ vertices. Sample a uniform ordered list of $n_*$ distinct entries in one such set. It contains either a blue $T$-clique or a red $m_*$-clique. At least one event has probability at least $1/2$. By a union bound over index sets, the uniform probability of a monochromatic tuple of the indicated size $j$ and color in that set is at least $1/(2n_*^j)$.

If some set admits the blue alternative, prescribe all $T$ entries there. Otherwise use the red alternative in $\lceil T/m_*\rceil$ distinct sets, taking $m_*$ entries each except possibly fewer in the last one. There are enough sets since $\lceil T/m_*\rceil\le\lceil T^{1-\alpha}\rceil$. For the shorter length $j$ in the last set the same bound $1/(2n_*^j)$ holds, since whenever the original sample has a red $m_*$-clique it also contains a red $j$-clique. Apply the union bound over the smaller index sets directly. Conditional on the prescribed memberships in disjoint sets the samples are independent uniform injections within them. Red triples spanning sets are automatic.

The probability of the prescribed memberships in the host is at least $(2T^2)^{-T}$. Thus in either color obtained we have a full monochromatic competitor of information at most
$$
CT^3+O(T\log T)<26sT
$$
for large $T$. This contradicts first-price optimality in that color. This implication needs no hypothesis about the second price or the structure of any partition.

## 8. Verification

The construction, counting, asymptotics and equivalence are written proofs. [Lean](Erdos161Batches.lean) verifies the finite transition inequalities for both prices, the bound on a tag's contribution, the strict increase under merging, the cycle summation, a vacancy estimate and the coefficients. After building `Erdos161Sparse.olean`, run

```sh
lake env lean -o Erdos161Batches.olean Erdos161Batches.lean
```

The seven axiom checks use at most `propext`, `Classical.choice` and `Quot.sound`.
