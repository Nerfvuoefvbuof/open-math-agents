# When concentration of the completion lists forces a blue clique

In the [local Ramsey problem](Cover.md#1-statements-and-quantifiers), large loads can defeat the [numerical criterion](Doubles.md#2-a-sufficient-condition-that-forces-a-blue-t-clique). There is a different test that uses **where the completions lie**. It places no upper bound on a load. Only the 26-vertex local test is needed.

## 1. The overlap condition

Fix constants $K,L>0$ and an integer $r\ge1$. Take $t$ sufficiently large and $n\ge2^{t^2}$. Suppose a graph $G$ of density at most $K/t$ covers every red triple and every 26-set has at least 572 blue triples. Assign every red triple to one of its graph pairs, writing $R_e$ for the assigned completion list at $e$.

**Theorem.** Suppose there is one graph $B$ of density at most $L/t$ on the same vertices such that
$$
\alpha(B[R_e])\le r\qquad(e\in G).
\tag{1}
$$
Then there is a blue $t$-clique. Here $\alpha$ denotes the largest size of an independent set. In fact one may first discard a total of $n^3 2^{-A t}$ list entries, for a constant $A=A(K,L,r)$.

For instance each list can be contained in the union of at most $r$ cliques of $B$. The cliques can differ for every edge and need not come from a prescribed partition. Some consequences follow.

* Put a graph edge between two vertices whenever they occur together in any list. If this graph has density $O(1/t)$, (1) holds with $r=1$. In a sequence with no blue $t$-clique this density must be $\omega(1/t)$ before deletions. More precisely, for every fixed $L$, the density remains above $L/t$ after at most $n^3 2^{-A(K,L,1)t}$ deletions.
* Given any $O(t)$ pools of size $O(n/t)$, form $B$ by completing each pool to a clique. Its density is $O(1/t)$. If each list is covered by a bounded number of pools, with the stated allowance for exceptions, the theorem applies.
* Taking $B=G$ itself, the theorem applies if each list meets only boundedly many parts of a partition into graph cliques. More generally an upper bound on the independence numbers inside the lists suffices.

The [counterexamples to the numerical test](Loads.md) use large lists reaching many different parts. The overlap condition is a sufficient hypothesis. It is not a consequence of the local counts.

## 2. Choosing several vertices per group

Consider any $m$ disjoint groups of vertices, internally blue, with no $G$-edge between groups. For a pair $e$ inside group $i$ call $j\ne i$ a target if some vertex of group $j$ gives red with $e$. Such a red triple must be assigned to $e$ since there is no other graph edge on it.

Put $b=r+1$. Fix $h\ge2$ and let $H=R_2(h,\ldots,h)$ for $b$ colors. Suppose each group has at least $H$ vertices and each internal pair has at most $r$ targets. Then there is a blue clique of size at least
$$
hm/b^2. \tag{2}
$$

Give all groups independent uniform labels in $\{1,\ldots,b\}$. For source $i$ expose the other labels only. Color each internal pair by a label missing from its targets, breaking ties by the least label. There is an $h$-set whose pairs all have the same missing label $c_i$. Make this choice without using the label of $i$.

With probability $1/b$, source $i$ has label $c_i$. The successes need not be independent. Some labeling gives at least $m/b$ successes, of which at least $m/b^2$ have the same label. Take the chosen $h$-sets in that class. Triples within one group are blue by hypothesis and those on three groups are blue by separation. For a triple using two groups, the repeated pair misses the common label, so the third vertex cannot give red. This proves (2).

If the groups are also separated in $B$, then under (1) each internal pair has at most $r$ targets. Otherwise choosing one assigned completion from each target gives an independent set in $B[R_e]$ of size at least $r+1$. Thus the [separated group result](Separated.md#1-result) applied to $G\cup B$ already proves the exact case of the theorem, by taking $h>b^2(K+L)$.

**A local consequence without an auxiliary graph.** Take any family as above, without imposing the target bound. If there is no blue $t$-clique then fewer than $b^2t/h$ groups can contain an $H$-set all of whose pairs have at most $r$ targets in the family. Otherwise restrict to those groups and sets and apply (2). In particular, for any fixed $k$, if the original groups have size at least $R_2(H,k)$, all but fewer than $b^2t/h$ of them contain a $k$-set **every pair of which sends red to at least $r+1$ other groups**. This follows by coloring a pair according to whether it has at most $r$ targets. All parameters here may be chosen before the separated groups are constructed.

## 3. Many pairs must escape simultaneously

Here is a quantitative strengthening of Section 1. There are constants $A,c>0$ depending only on $K,L,r$ such that for every integer
$$
t\le k\le 2^{ct},\qquad D=t\log_2(2+k/t),
$$
the following holds for any assignment and any $B$ as above. For each edge $e$ let $d_e$ be the fewest entries one must delete from $R_e$ to leave independence number at most $r$ in $B$. Suppose there is no blue $t$-clique.

**Even after ignoring pairs in a graph $W\subseteq G$ with no $k$-clique,**
$$
\sum_{e\in G\setminus W} d_e > n^3 2^{-A D}. \tag{3}
$$

In particular there is a graph clique of order $k$ in $G$ on which **every** pair has $d_e>n2^{-A D}$. Otherwise the edges above this threshold could serve as $W$ and the remaining sum would be too small. Each such list contains more than $n2^{-A D}/(r+1)$ vertex-disjoint independent $(r+1)$-sets of $B$ within that list. Indeed the union of a maximal disjoint family meets all such independent sets. There is no assertion of disjointness between different lists.

At $k=t$ this gives a threshold $n2^{-O(t)}$ and proves Section 1 by taking $W$ empty and adjusting the constant. By reducing $c$ one can also take $k=\lfloor 2^{ct}\rfloor$ with threshold at least $\sqrt n$.

### Sampling away the exceptions

Assume the sum in (3) is at most the stated bound. For every pair outside $W$ mark a minimum deletion set of assigned red triples. Sample
$$
M=\lceil2^{aD}\rceil
$$
vertices uniformly without replacement, where $a$ is a sufficiently large fixed constant determined below. Choose $A>4a+4$, then choose $c$ sufficiently small that $A D\le t^2/2$ throughout the range for all large $t$. Thus $M\le n$. The expected number of surviving marks is at most $M^3 2^{-A D}=o(1)$. The expected induced density of $Q=G\cup B$ is at most $(K+L)/t$. Fix a sample with no surviving mark and density at most $P/t$, where $P=2(K+L+1)$. Such a sample exists by Markov's inequality.

Choose $h>3Pb^2$ and $H$ as in Section 2. Call a set eligible if it is internally blue and every pair lies in $G\setminus W$. We will obtain at least $t/(2P)$ separated eligible groups of size $H$ in the sample. Given these, every internal pair has at most $r$ targets because its remaining list satisfies (1) in the sample. Equation (2) gives a contradiction.

### Finding eligible sets

We can request eligible sets of any fixed size $u$ needed in the selection proof. Let $F=R_3(26,u)$, a constant. A set of size $F$ all of whose pairs lie in $G\setminus W$ contains an eligible $u$-set by the 26-test. Color sample pairs according to nonmembership in $G$, membership in $W$, or membership in $G\setminus W$. The first color has no $t$-clique, since it would be blue in triples. The second has no $k$-clique. The elementary multinomial Ramsey bound gives
$$
R_2(t,k,F)\le {t+k+F\choose t+F}2^{t+F}
\le \left(\frac{2\mathrm e(t+k+F)}{t+F}\right)^{t+F}
\le 2^{C D}
$$
for a constant $C$ and large $t$. The first bound follows by induction using the neighbor classes at one vertex and the multinomial recursion, then merging the first and third classes in the count. Thus every subset of size at least $2^{C D}$ supplies an eligible $u$-set. Eligibility passes to subsets.

### Keeping the selection argument valid on the smaller sample

Use [Sections 2–4 of the weighted group proof](Separated.md#2-a-weighted-choice) with the looped graph $Q$, initial uniform mass on the sample, fixed $\epsilon=1/100$ and group size $H$. Here are the size details since $M$ can be only exponential in $t$. The proof uses $p\ge1/(t-1)$ for the looped edge density at every probability distribution, valid since $\alpha(Q)<t$. Its only selection input is an eligible set of a sufficiently large constant size $u=u(H,\epsilon)$ in a cell of positive mass. No optional partition is needed.

At a step let $p_i$ be the initial density, $p_i'$ the density after preliminary pruning and $p_{i+1}$ the density after selecting a group. Each pruning deletion of mass $x$ decreases the density to at most $1-x$ times its old value. Hence pruning inflates any surviving atom by at most $p_i/p_i'$, including the analogous estimate at every prefix. The group selection inflates an atom by at most $2\epsilon^{-(H-1)}$ and gives $p_{i+1}\le p_i'+(1+20\epsilon)(p_i')^2\le 3p_i'$. In particular over any first $j\le t$ completed steps the product of the pruning factors is at most
$$
\prod_{i<j} p_i/p_i'\le 3^j p_0^{\rm init}/p_j\le t\,3^j .
$$
Here $p_0^{\rm init}$ is the starting density. This also bounds a prefix ending during the next pruning by using its current density as denominator. The maximum atom is therefore at most $2^{O(t)}/M$. The estimate is inductive, since it is far below $1/t$ at each prefix, as required for the pruning inequality.

The spectral partition has at most $2^{O(t)}$ cells and the low-score points have mass bounded below by a fixed positive constant. The selected cell therefore has at least $M2^{-O(t)}$ vertices. The constants in these exponents depend on the fixed selection parameters only. Choose $a$ sufficiently large that this exceeds $2^{C D}$ and all the small-atom bounds hold. This justifies the use of the weighted proof. Since the initial density is at most $P/t+1/M$, the reciprocal estimate there produces at least $t/(2P)$ groups for large $t$, unless we already found a blue $t$-clique. This proves (3).

## 4. Scope and verification

[Lean](Erdos161Loads.lean) checks the simultaneous selection in Section 2, given the finite graph Ramsey input and the bound on target counts. It uses a counting injection for each coordinate. The extraction, sampling, Ramsey and asymptotic arguments are written proofs. The [companion note](Loads.md) gives the build command and the limitation of the load-only approach.

The missing step is to handle lists that spread through many separated groups. The fourteen local tests have not been shown to impose (1) or its version with deletions, and the [full triples problem](README.md) remains open.
