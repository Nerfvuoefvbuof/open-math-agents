# A limit on proofs using the first pair of each triple

This note concerns the [22- and 23-point reduction](TwoOrders.md). The result is a lower bound for a **proof strategy**. It leaves open the hypergraph Ramsey bound $R_3(\mathcal P,t)\le 2^{O(t^2)}$.

## 1. The decision tree

An ordered pair-coloring procedure asks for the color of a pair. The answer certifies that color for triples whose two earliest positions are this pair. Unasked pairs certify nothing. In the ordinary reservoir argument this models choosing which fraction of a pool to keep, as in [Conlon, Fox and Sudakov, Section 2](https://arxiv.org/pdf/0808.3760). We isolate the following abstract game.

* Builder may use arbitrarily many vertices and ask previously unasked pairs in any order. At a question Builder chooses $0<p<1$. Painter can answer red at cost $-\log_2 p$ or blue at cost $-\log_2(1-p)$.
* A win requires either all triples of a $t$-set certified blue, or at least $\binom{22}3-439$ or $\binom{23}3-511$ triples certified red on a set of the indicated size. Even choosing the final order after seeing the answers is allowed.
* We also allow a red certificate constructed by recursive substitution, as specified in Section 2, from queried pair graphs on the same board. For blue, use a direct certificate.

**Proposition.** Every finite winning strategy has a path of cost at least
$$
\Omega\left((t/\log^2 t)^{211/71}\right),\qquad 211/71=2.9718\ldots .
$$
Thus any proof which budgets a product of these retention fractions and relies solely on these wins needs more than a quadratic worst-case exponent. The choices of $p$ can depend on the entire transcript. This limitation also holds for the number of bits needed to index the leaves in the worst case, since one may choose each $p$ proportional to the number of leaves on its side.

The adversary is free to choose answers without simultaneously realizing them by fractions in a single coloring. Decisions using relations among different pools or extra triples between copies lie outside this argument. In particular, the [seven-point calculation](Extensions.md#5-when-seven-point-patterns-are-frequent) uses such extra triples.

## 2. Why these two cutoffs matter

Suppose the graph of red answers has no $K_4$. On any $v$ ordered vertices the count certified red is the sum of edge counts in the first $j$ vertices for $0\le j<v$, according to the last point in each triple. By Turán's theorem the number left uncertified in red is at least
$$
\sum_{j=0}^{v-1}\left(\binom j2-\lfloor j^2/3\rfloor\right)
=\begin{cases}441&v=22,\\511&v=23.\end{cases}
$$
The first misses the target by two. In the second, every prefix must be extremal. In particular the first 22 vertices must induce $K_{8,7,7}$ in the red graph. We will forbid this graph too. A blue certificate needs a queried blue clique on the first $t-1$ positions.

**Substitutions.** At any node, replace each ordered role by an ordered block. Require every certified red triple across three distinct blocks on every transversal. Inside any block the rule may be applied recursively. No red requirement on triples meeting exactly two blocks is added by this operation. Each node uses distinct roles from the board. Roles may be reused at different nodes.

For each position the graph on its predecessors certifying red with it remains $K_4$-free. Indeed this graph is the disjoint union of an independent-set blow-up of the graph on strictly earlier roles and the recursive graph inside its own block. This proves the same Turán sum. At equality on 23 points the predecessor graph must be connected whenever it has at least two vertices. Descend past nodes at which the chosen points occupy just one block. At the first split, any repeated block other than the first makes the predecessor graph of its second point disconnected. If the first block repeats, the first point of the second block has an edgeless predecessor graph on at least two points. Thus all blocks here have just one chosen point, requiring $K_{8,7,7}$ as before.

## 3. Charging the adversary

Take a graph $G$ on $M$ vertices with no $K_4$, no $K_{8,7,7}$ and no independent set of size $k=t-2$, with $M/t^2\to\infty$. Sections 4 and 5 construct such graphs. Its maximum degree is less than $\binom{k+1}2$ by the elementary graph Ramsey recursion for $R(3,k)$, since every neighborhood is triangle-free.

Label some board vertices injectively by vertices of $G$. On labeled vertices all answers agree with adjacency, with edges red. Every question involving a vertex still unlabeled has so far been answered blue to a labeled vertex having no unused neighbor in $G$. In particular two still unlabeled vertices have no answer between them. These statements hold initially.

Until the cost reaches $M/4$, answer as follows.

1. For two labeled vertices use $G$.
2. For two unlabeled vertices give the more expensive answer and label both accordingly. The unused set has both an edge and a nonedge.
3. With just one labeled endpoint try the more expensive answer and label its partner accordingly. An unused nonneighbor always exists by the degree bound. If red is preferred but there is no unused neighbor, answer blue and leave the new endpoint unlabeled.

Every step adding labels costs at least one, so before a step fewer than $M/2$ labels have been used. This justifies the choices. Previous answers remain valid because the set of unused labels only shrinks. Unlabeled vertices are isolated in the red graph. A blue clique on $t-1$ vertices would use at least $t-2$ distinct independent labels. Section 2 now excludes every win before the charge reaches $M/4$. It remains to construct $G$.

## 4. A common-neighbor estimate for the Hermitian graph

Use the graph $G_0$ from [Mattheus and Verstraëte, Theorem 3 and Sections 2–3](https://arxiv.org/pdf/2306.04007) for a sufficiently large prime power $q$. It is $K_4$-free on $\Theta(q^4)$ vertices and
$$
e(X)\ge |X|^2/(256q)\quad\text{for } |X|\ge C_0 q^2.
$$
We use their construction as well as the density bound. In the dual plane the vertices are nonisotropic points of a Hermitian space of dimension three over $\mathbb F_{q^2}$. Indeed, their vertices are secants, and we take the poles of those secants. Edges can occur only between points spanning a tangent, since the two secants meet on the unital. On each tangent the graph is bipartite by their random bipartitions.

The common neighborhood of an edge is independent, hence has size at most $C_0 q^2$. Here is a stronger estimate for three points.

**Claim.** Three distinct points $A,B,A'$ with $AB$ an edge have at most $3(q+1)$ common neighbors.

Use unit representatives for all points by surjectivity of the field norm. Write $h$ for the Hermitian form, linear in the second argument. For distinct unit points $P,Z$ the line they span is tangent exactly when $h(P,Z)$ has norm one, by the two by two Gram determinant. Scale a common neighbor $Z$ by a norm-one scalar so $h(A,Z)=1$. Set $u=h(B,Z)$ and $w=h(A',Z)$, both in the group of $q+1$ norm-one elements.

If the three representatives are independent, the column $y=(1,u,w)^{\mathsf T}$ determines $Z$. With Gram matrix $D$ of the ordered basis $A,B,A'$, the unit equation becomes $y^*D^{-1}y=1$. Replace $\bar u,\bar w$ by $1/u,1/w$ and multiply through by $uw$. This is a nonzero polynomial of total degree at most three. Indeed the six off-diagonal terms give six distinct monomials, none equal to $uw$, and $D^{-1}$ cannot be diagonal since $D$ is not. The polynomial zero bound on the product of the two norm-one groups gives at most $3(q+1)$ choices.

Otherwise $A'=aA+bB$ with both coefficients nonzero. Then $w=\bar a+\bar b u$. Substituting in $w\bar w=1$ and multiplying by $u$ gives a quadratic with nonzero leading term. There are at most two choices of $u$. For each one admitting a solution $Z_0$, the two linear equations give $Z_0+\lambda R$, where $R$ spans the radical of the tangent plane $\langle A,B\rangle$ in vector coordinates. The solution $Z_0$ is outside that plane because $A,B,Z_0$ form a triangle and every tangent carries a bipartite graph. Thus $h(Z_0,R)\ne0$ since $R^\perp=\langle A,B\rangle$. As $h(R,R)=0$, the unit equation is a nonconstant trace equation in $\lambda$ and has $q$ solutions. This proves the claim, including in characteristic two.

## 5. Sampling and deleting edges

Set $\gamma=1/70$ and sample vertices of $G_0$ independently with probability $q^{-1+\gamma}$. Denote the induced graph by $G_1$. With high probability it has $\Theta(q^{3+\gamma})$ vertices. By Chernoff bounds, simultaneously every edge has at most $O(q^{1+\gamma})$ common neighbors and every triple from the claim at most $O(q^\gamma)$ in the sample. There are only polynomially many choices.

Through any edge $AB$ in $G_1$ there are consequently at most $O(q^{2+20\gamma})$ copies of $K_{8,7,7}$ using that edge. Allow constant factors for naming the parts. Pick a third-part vertex $C$ via $AB$, then a second first-part vertex $A'$ via $BC$. These are the two choices costing $O(q^{1+\gamma})$ each. Pick another vertex of the second part $B'$ via $A,A',C$. The remaining third-part vertices use $A,A',B$, the remaining first-part vertices use $B,B',C$, and the remaining second-part vertices use $A,A',C$. These last eighteen choices including $B'$ each cost $O(q^\gamma)$.

**Edges in all large sampled sets.** Put
$$
r=\lceil1024q\ln q\rceil,\qquad s=\lceil C q^{1+\gamma}(\ln q)^2\rceil
$$
for a sufficiently large constant $C$. With high probability every $s$-set in $G_1$ spans at least $s^2/(32r)$ edges. Here are details of the counting step.

If a violating set exists, at least half its vertices have degree within it at most $s/(4r)$. Call these vertices $L$. Run a deterministic maximum-degree selection in the ambient $G_0$, with a fixed tie rule. If the chosen vertex is outside $L$, discard it alone. Otherwise record it and delete its closed neighborhood. Stop at size at most $C_0q^2$ or after $r$ records. While above that size each record deletes at least a fraction $1/(128q)$ of the current set by the density bound. Thus after $r$ records the size bound holds too. At least $s/2-r-s/4\ge s/6$ members of $L$ survive since only a record could delete any of them. The remainder is determined by the records, by replaying all selections. There are at most $q^{4r+O(1)}$ possibilities using $|G_0|\le q^4$. For each such fixed remainder the sampled size has expectation at most $C_0q^{1+\gamma}$. The probability it reaches $s/6$ is at most $(6e C_0q^{1+\gamma}/s)^{s/6}$. The union bound tends to zero since $q^\gamma\to\infty$.

**Keeping enough edges.** Fix a sample having all these properties. Retain its edges independently with probability $p=cq^{-\gamma}$ for a sufficiently small fixed $c>0$. Choose the constants for the common-neighborhood bounds first, then $c$, then $C$ sufficiently large. The asymmetric Lovász local lemma will avoid both types of bad event below. Events are neighbors if they share a tested edge.

* A specified $K_{8,7,7}$ survives. It uses 161 edges. Give it weight $2p^{161}$.
* A specified $s$-set $S$ becomes independent. Give it weight $\exp(-p e_{G_1}(S)/2)$.

Through one edge the first weights sum to $O(q^{2+20\gamma}p^{161})\le p/8$ for small $c$, since $2+20\gamma=160\gamma$. Even the sum of **all** second weights is bounded by
$$
\exp\left(4s\ln q-p s^2/(64r)\right)=o(p)
$$
for large $C$. Thus an event testing $d$ edges has neighbor weight sum at most $dp/4$. All weights are at most $1/2$ for large $q$, so the product of one minus the weights of the neighbors is at least $\exp(-dp/2)$. For the first type this is at least $1/2$ for large $q$. For the second type the event probability is at most $\exp(-dp)$. This verifies the local lemma in both cases.

The resulting subgraph remains $K_4$-free. It avoids $K_{8,7,7}$ and has independence number below $s$. For any sufficiently large $k$ take the largest power of two $q$ giving $s\le k$. Then
$$
M=\Omega\left((k/\log^2 k)^{(3+\gamma)/(1+\gamma)}\right)
=\Omega\left((k/\log^2 k)^{211/71}\right).
$$
Together with Section 3 this proves the proposition.

## 6. A separate bound on ordered positions

If vertices are introduced in order and the order is fixed, one can also give a stronger lower bound on the **number of positions** needed, using [Chen's preprint, Theorem 1.1 and Section 2](https://arxiv.org/pdf/2612.25670). This does not increase the cost bound of Section 1.

Take the graph from that construction on $\Omega(t^3/\log^2 t)$ vertices with independence number below $t-1$. Use the depth-first leaf order of its binary tree, breaking ties arbitrarily. Answer successive positions by graph adjacency in that order. The graph is $K_4$-free. The property of the construction we need is this consequence of its availability condition (2.1). For the endpoints of an edge, at most one strict ancestor of their separating node can have a common neighbor of the endpoints in the opposite child. Indeed each such neighbor witnesses a common neighbor of the two endpoint labels at that depth, and edge availability permits at most one such depth.

Suppose an ordered red certificate attains equality for 23 points in Section 2. On the first 22 positions we have a complete tripartite graph with every prefix balanced. In particular the first 21 positions occur in seven consecutive triples each using every part. For any such rainbow triple let $w$ be the lowest common ancestor of its three leaves. Two of the vertices are in one child, the third in the other. The two form an edge whose endpoints have the third as a common neighbor across this split. Thus $w$ contains the entire chosen part of the third vertex. A point of that part outside $w$ would supply a common neighbor at a second ancestor.

The interval of $w$ therefore meets the first and last of the seven triples and contains all five middle triples. In particular the lowest common ancestors of the second and third triples each contain the other triple and hence must be equal. But a single binary split cannot separate two disjoint consecutive triples in the leaf order. This contradicts equality. The substitution argument in Section 2 still applies if every node respects the order.

The vertex bound and the cost bound concern different resources. The former uses a fixed order on all positions. The latter allows reordering and charges only for answers. Neither rules out an argument using more information from the actual hypergraph.

[Lean](Erdos161Extension.lean) checks the two prefix sums, a block inequality for their red counts, and the arithmetic of the exponents. The graph construction, adversary and probability estimates above are written proofs.
