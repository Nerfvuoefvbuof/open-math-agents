# Controlling repeated hits from both directions

The [dispersed-list theorem](Diffuse.md) imposed two second-moment bounds. We can **remove the bound on hits by one pair in a single destination entirely**. Large hits of that kind can be handled by randomly setting aside some destinations. The important remaining count is how often the same endpoint and outside vertex are used together.

We also give a weaker set of hypotheses describing where that second count can matter. They isolate three obstructions involving the weighted graph of pairs across groups. All results here concern a family of groups. A [separate result](CoreRows.md) applies to every sparse covering graph on the full host.

## 1. Statement

Use $m$ groups of size $H\to\infty$, a graph covering all red triples, the 26-vertex test, and $o(mH^2)$ graph edges between groups, as in [Diffuse](Diffuse.md#1-the-two-counts). Assign each red triple to one covering pair. For an internal pair $e$ let $R_e$ be its assigned receivers in other groups. Incidences assigned to crossing graph edges are handled by avoiding those edges. Suppose for a fixed $C$ that
$$
\sum_e |R_e|\le CmH^3. \tag{1}
$$
For $x\in V_i$ and $y$ outside $V_i$ let
$$
d_i(x,y)=|\{x'\in V_i\setminus\{x\}:y\in R_{xx'}\}|.
$$

**Theorem.** If
$$
\sum_{i,x,y}d_i(x,y)^2=o(mH^4), \tag{2}
$$
then for every fixed $h\ge2$ and $\epsilon>0$ we can take $h$ vertices from at least $(1-\epsilon)m$ groups simultaneously, with every triple blue. There is no bound on how many receivers a single pair has in one destination, apart from the size of that group.

For a stronger version set $u_{xy}=d_i(x,y)/H$ for $x\in V_i$, $y\notin V_i$, and zero within each group. Put $v_{xy}=u_{xy}+u_{yx}$, $D_x=\sum_y v_{xy}$ and $P_A=\{x:D_x\le AH\}$. It suffices in place of (2) to have the following three estimates, the last two for every fixed $A>0$.
$$
\sum_{x,j}\left(\sum_{y\in V_j}v_{xy}\right)^2 =o(mH^3), \tag{3}
$$

$$
\sum_{x,y,z\in P_A}v_{xy}v_{yz}v_{zx} =o(mH^3), \tag{4}
$$

$$
\sum_{e:\, |R_e|\le AH}\ \sum_{y,z\in R_e\cap P_A}v_{yz} =o(mH^4). \tag{5}
$$

In words, (3) controls the interaction of one vertex with a single group. Condition (4) counts weighted triangles. Condition (5) counts weighted edges between two receivers of the same pair.

To see that (2) implies these estimates, put $S=\sum_{x,y}v_{xy}^2=o(mH^2)$. The left side of (3) is at most $HS$ by Cauchy–Schwarz. For (4), bound the product of the first two weights by half the sum of their squares, giving at most $AHS$. In (5) each good $y$ occurs in at most $AH^2$ lists, since $H\sum_x u_{xy}$ counts each incoming assignment twice. For each such short list the sum over good $z$ is at most $\sqrt{AH\sum_z v_{yz}^2}$. Summing over $y$ gives at most $AH^2\sqrt{AH\cdot mH\cdot S}=o(mH^4)$.

## 2. Preparing the choices

We prove the stronger version. Fix small $\rho>0$ in terms of $\epsilon$. At each group use internally blue $h$-subsets as choices. At least a fixed positive proportion of all $h$-subsets are available by averaging over subsets of size $R_3(26,h)$. This uses the local test to exclude red 26-cliques. Let $A$ be sufficiently large in terms of $C,h,\rho$. Remove choices containing any vertex outside $P_A$ or any pair with $|R_e|>AH$. By (1), $\sum D_x\le4CmH^2$ and there are at most $CmH^2/A$ such long pairs, so these removals cost at most $O_h(C/A)$ of all $h$-subsets across groups. Also discard vertices with
$$
\max_j\sum_{y\in V_j}v_{xy}>\gamma H
$$
for a sufficiently slowly vanishing $\gamma>0$. By (3) only $o(mH)$ vertices are lost this way. Call the remaining vertices good.

After losing at most $\rho m$ groups we can therefore equalize the number of choices at $N=\lfloor c_0H^h\rfloor$ in every remaining group, for some constant $c_0>0$. As usual take the total loss small enough and discard groups losing more than half of their original choices. Counts use the original $m,H$. Below all constants implicit in $O$ can depend on $A,C,h,\rho,c_0$. We will specify where they can also depend on a later cutoff $\eta$.

A choice $X$ sends to $Y$ in a different group when one of its pairs has a receiver in $Y$. The number of choices containing any specified $s$ distinct vertices of one group is $O(N/H^s)$ for fixed $s\le h$ and zero for $s>h$. Thus $X$ sends to $O(N)$ choices because its pairs together hit at most $\binom h2 AH$ vertices. It receives from $O(N)$ choices by the bound on $D_z$ for $z\in X$. In a single sending group $V_i$, the number of pairs sending to $z$ is
$$
r_i(z)=\tfrac H2\sum_{x\in V_i}u_{xz}\le\gamma H^2/2,
$$
so there are only $O(\gamma N)$ incoming choices from any one group.

Fix a small constant $\eta>0$, independent of $H$. For each $X$ define $B_X$ to be the set of other groups in which some pair in $X$ hits at least $\eta H$ good points. We have $|B_X|\le L=\lceil\binom h2 A/\eta\rceil$. Temporarily retain only arcs $X\to Y$ for which the group of $Y$ is outside $B_X$. Call this directed relation light. In each destination the light outdegree is $O(\eta N)$. Let $\Gamma$ be the undirected graph formed from these arcs. Its maximum degree is $O(N)$.

**Uniform bound with a prescribed point.** Fix a good vertex $y$ and a group $j$. The number of choices $Y$ containing $y$ with $j\in B_Y$ is $o(N/H)$, for fixed $\eta$. Indeed for any good endpoint $x$, the number of its partners whose pair hits $\eta H$ good points in $V_j$ is at most
$$
\frac{1}{\eta H}\sum_{w\in V_j}d_{i(x)}(x,w)\le \gamma H/\eta ,
$$
where the count is zero for $j=i(x)$. Count choices in which the hitting pair uses $y$, then those in which it avoids $y$, using respectively one and two additional prescribed vertices. Both bounds are $O(\gamma N/(\eta H))$. In particular $j$ occurs in the forbidden sets of only $o(N)$ choices of any one group.

For each $X$, among all choices $Y$ it sends to, only $o(N)$ satisfy $B_X\cap B_Y\ne\varnothing$. Sum the prescribed-point bound over the $O(H)$ possible hit points and the at most $L$ forbidden groups of $X$. Thus just $o(mN^2)$ edges of $\Gamma$ have intersecting forbidden sets at their endpoints.

## 3. Counting triangles before discarding destinations

We claim that the number of triangles in $\Gamma$ is at most
$$
O(\eta)mN^3+o(mN^3), \tag{6}
$$
where the first implied constant is independent of $\eta$. The little-oh is for fixed $\eta$.

Orient each triangle by available light directions and choose witnesses to its arcs. On a directed path $X\to Y\to Z$, consider a hit point $y\in Y$ for the first arc. If the sending pair for the second arc does not use $y$, then for fixed adjacent $X,Z$ there are $o(N)$ middle choices of this kind. For each of $O(H)$ possible $y$ there are at most $h\gamma H^2/2$ possible sending pairs to $Z$ in its group and $O(N/H^3)$ choices containing those three prescribed points. The number of adjacent endpoint pairs is $O(mN^2)$.

We may now assume every such middle pair uses its incoming hit point. In a directed cycle, call the three incoming points $x,y,z$ in cyclic order. The number of choices of the three sets for fixed points is at most
$$
O(N^3/H^3)u_{xy}u_{yz}u_{zx}.
$$
For example the set containing $x$ must contain one of $Hu_{xy}$ partners. Summing uses (4).

The remaining orientation is $X\to Y\to Z$ with $X\to Z$. If the hits in $Z$ are distinct, fix $X,Y$. There are $O(H)$ possible hits from $Y$, and in each such destination group at most $\binom h2\eta H$ possible light hits from $X$. Each pair of hits determines at most $O(N/H^2)$ choices for $Z$, giving the first term of (6).

Finally suppose the two hits in $Z$ coincide at $z$. Use $y$ for the hit in $Y$ and $e,f$ for the pairs of $X$ sending respectively to $y,z$. For fixed $y,z$ the middle choice has $O((N/H)u_{yz})$ possibilities, and $Z$ has $O(N/H)$. Count $X$ in three cases.

* If $e=f$ there are $O(N/H^2)$ choices containing this pair. Summing costs at most $O(N^3/H^4)$ times the sum in (5).
* If the pairs share just $x$, their other endpoints have at most $H^2 u_{xy}u_{xz}$ possibilities. Multiply by $O(N/H^3)$ choices per triple of points. The resulting sum is bounded by $O(N^3/H^3)$ times (4).
* If the pairs are disjoint, their counts in row $i$ are at most $r_i(y),r_i(z)$. The resulting sum is at most
$$
O(N^3/H^6)\sum_{i,\,y,z\ \mathrm{good}}r_i(y)r_i(z)u_{yz}=o(mN^3).
$$
Indeed for good points $r_i(y)\le\gamma H^2/2$, $\sum_y u_{yz}\le AH$ and $\sum_{i,z} r_i(z)\le CmH^3$.

This proves (6).

## 4. Setting aside the heavy destinations

The [selection lemma for graphs](Diffuse.md#2-selecting-compatible-choices-in-a-graph) needs a bounded edge count in units of the number of groups times the square of the class size. It also needs small triangle and local degree bounds in the corresponding units. Simply restricting to choices that avoid heavy destinations could shrink the class sizes enough to ruin the estimates. We therefore arrange a common survival probability.

Mark each group independently with probability $p=\rho/20$. For now keep track of choices even in marked groups. Retain $X$ if all groups of $B_X$ are marked and an independent private coin succeeds with probability $p^{L-|B_X|}$. The marginal probability is $\alpha=p^L$, a positive constant for fixed $\eta$. Events for choices with disjoint forbidden sets are independent.

In any fixed subfamily of choices in a single group the survivor count has variance $o(N^2)$ uniformly. Indeed each choice shares a forbidden group with only $o(N)$ choices there by Section 2, and there are at most $N$ diagonal terms. Hence with probability tending to one all but $o(m)$ groups retain at least $\alpha N/2$ choices. This uses Chebyshev's inequality, linearity of expectation and Markov's inequality on the number of failures, with a sufficiently slow tolerance.

For a fixed choice $X$ in the original graph, consider its light out-neighbors in each destination. Their count there is at most $C_1\eta N$ for a fixed $C_1$ independent of $\eta$. There are only $O(1/(\alpha\eta))$ destinations with count greater than $C_1\eta\alpha N$, by the total degree bound. For each such destination the same variance estimate shows that with probability $1-o(1)$ at most $2C_1\eta\alpha N$ neighbors there survive. The other destinations already meet that bound. Thus with high probability we need discard only $o(mN)$ choices for which this simultaneous bound fails. The incoming local degree was $o(N)$ already.

By Section 2, all but $o(mN^2)$ edges have independent survival of their endpoints. The exceptional edges are in $o(mN^3)$ triangles since the maximum degree is $O(N)$. All other triangles survive with probability $\alpha^3$. Consequently the expected numbers of surviving edges and triangles are bounded respectively by
$$
C_2 m(\alpha N)^2+o(mN^2),\qquad
C_3\eta m(\alpha N)^3+o(mN^3)
$$
for constants independent of $\eta$. Markov's inequality, allowing a factor eight on both bounds and on the expected number of marked groups, leaves a positive probability of all three bounds together with the high-probability events above.

Discard all marked groups. Every arc suppressed in defining $\Gamma$ is harmless now, since its destination had to be marked if the source survived. Discard deficient groups and failed choices, dropping any further group with fewer than $\alpha N/4$ choices. This loses only $o(m)$ additional groups beyond the initial and marked groups. Finally forbid crossing graph edges. They add only $o(mN^2)$ adjacencies between choices, as each costs $O(N^2/H^2)$ edges. Drop choices with more than a sufficiently slowly vanishing multiple of $N$ new neighbors. This costs $o(mN)$ choices, and we can again discard $o(m)$ groups and equalize at $N'=\lfloor\alpha N/8\rfloor$. Triangles using an extra edge number $o(mN^3)$ by the total degree bound.

On the remaining $m'\ge(1-2\rho)m$ groups the final graph has at most $D m'(N')^2$ edges, at most $(D'\eta+o(1))m'(N')^3$ triangles and local degrees at most $(D'\eta+o(1))N'$. Here $D,D'$ are independent of $\eta$ for $\rho<1/10$, since the factors $\alpha^2,\alpha^3,\alpha$ cancel. Choose $\rho<\epsilon/5$, then the trimming constants, then the graph lemma's tolerance for error $\epsilon/2$ and edge bound $D$, then $\eta$ small enough, and lastly $H$ sufficiently large. Applying that lemma selects choices from at least $(1-\epsilon)m$ groups. Their union is blue because all crossing graph edges and all remaining mixed red assignments are excluded. This proves the theorem.

## 5. What failure requires

For an arbitrary cover of density at most $K/t$ at $n\ge2^{t^2}$, [the separated group theorem](Separated.md#1-result) gives $m\ge t/(2K)$ groups of any sufficiently large fixed size under the 26-test and absence of a blue $t$-clique. Choose $h>4K$ and $\epsilon=1/2$. For every fixed $C$, if (1) holds on any such family, then the left side of (2) must be at least a positive constant times $mH^4$ for large $H$. Otherwise take a sequence with the ratio tending to zero and apply the theorem. This rules out relying only on long lists concentrated in individual destination groups.

More precisely, at bounded average load and with (3), one needs the weighted triangles in (4) or the within-list interactions in (5) at positive normalized size for some fixed cutoff. The same implications apply to the [near-minimum partition](Diffuse.md#4-consequences-for-the-covering-graph), since the proof permits a vanishing normalized number of crossing edges.

The [six-coordinate construction](SixGrid.md) illustrates simultaneous concentration at a smaller host size. The [large-row result](CoreRows.md) applies at the exponential host size. Its rows can have many crossing graph edges, so one cannot substitute them directly into Section 1. This is one remaining gap for arbitrary covers.

## 6. Verification

[Lean](Erdos161Reciprocal.lean) checks the local square inequality and the probability identity for disjoint sets of heavy destinations. The [earlier Lean file](Erdos161Diffuse.lean) checks finite inequalities in the selection lemma. The graph counts, random restrictions and asymptotic argument are written proofs.

After building Erdos161Diffuse.olean, run

~~~sh
lake env lean -o Erdos161Reciprocal.olean Erdos161Reciprocal.lean
~~~

These are partial results. The unrestricted [local Ramsey assertion](Cover.md#1-statements-and-quantifiers) and the full triples endpoint remain open.
