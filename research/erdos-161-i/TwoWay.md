# Completion lists viewed from both ends

A pair may send red triples to arbitrarily many groups. If the outside vertices each receive triples from only a bounded number of mutually separated sources, that spread still forces a blue clique. The same conclusion holds when the two rules are mixed, with an inverse-polynomial allowance for exceptions. This strengthens the [one-direction estimate](Spread.md) in both respects.

## 1. Statement

Fix positive constants $K,L$ and an integer $r\ge1$. Let $t$ be sufficiently large. A graph $G$ of density at most $K/t$ on $n$ vertices covers all red triples and every 26-set has at least 572 blue triples. Assign each red triple to one of its graph pairs. Write $(e,z)$ for the assignment of $e\cup\{z\}$ to $e$. Fix any graph $B$ of density at most $L/t$ on the same vertices.

A set of vertices is separated in $B$ if it is independent. A family of pairs is separated in $B$ if the pairs are disjoint and no $B$-edge joins distinct pairs. There is no restriction within each pair.

Split the assignments into two classes.

* **Forward.** For each pair $e$, the outside vertices $z$ in this class do not include $r+1$ vertices separated in $B$.
* **Reverse.** For each vertex $z$, the source pairs $e$ in this class do not include $r+1$ pairs separated in $B$.

**Theorem.** There are constants $C,c>0$ depending only on $K,L,r$ with the following property. For $t\le k\le n^c$, the split need only be made after ignoring all assignments to the edges of any graph $W\subseteq G$ with no $k$-clique and deleting at most
$$
n^3/(tk)^C \tag{1}
$$
further assignments. If such a split exists, there is a blue $t$-clique.

In particular, with $k=t$ the tolerated fraction is inverse polynomial in $t$, improving the exponential allowance in [Spread](Spread.md#3-many-pairs-must-escape-simultaneously). This applies already for $n\ge t^{1/c}$, including the intended range $n\ge 2^{t^2}$.

For example let $B$ consist of disjoint cliques on $O(t)$ parts of sizes $O(n/t)$. A pair may send to every other part in the reverse class. It suffices that for each receiver $z$ the pairs sending to it in that class all touch a bounded number of designated parts, which can depend on $z$. The forward class can use different destinations for each pair.

## 2. The selection on separated groups

Put $b=3r+1$. Consider $m$ disjoint, internally blue groups of size $H$, with no edges of $G\cup B$ between them and no $W$-edge inside them. Suppose none of the deleted assignments survives on the union. For any fixed $h\ge2$ let $H=R_2(h,\ldots,h)$ with $b$ colors. We claim we can take $h$ vertices from at least $m/b^2$ groups simultaneously and keep all triples blue.

A red triple on the groups must have a repeated group $i$. Its internal pair is the unique possible assignment, since no graph pair crosses groups. For a pair $xy$ in $i$ form the union of three lists of group indices.

1. Take other groups receiving any forward assignment from $xy$.
2. Take other groups sending a reverse assignment to $x$.
3. Take other groups sending a reverse assignment to $y$.

Each list has at most $r$ elements. Indeed choose a receiver in each distinct target group for the first list, or a sending pair in each distinct source group for the other two. The choices are separated in $B$. Thus each pair forbids at most $3r$ groups, excluding its own group.

Label the groups independently and uniformly with $b$ labels. With the label of $i$ unexposed, color each of its pairs by a label absent from its forbidden groups. Choose a monochromatic $h$-set by Ramsey's theorem, using fixed tie breaking. The unexposed label matches that color with probability $1/b$. Some labeling gives at least $m/b$ matches, of which at least $m/b^2$ have the same label. Take their chosen sets. A forward conflict would violate the missing label of its sending pair. A reverse conflict at a receiver would violate the missing label of any chosen pair containing that receiver, which exists since $h\ge2$. This proves the claim.

## 3. Obtaining the groups with only a polynomial sample

We give details of the improvement to the [weighted group selection](Separated.md#2-a-weighted-choice). The old proof permitted a maximum vertex weight growing exponentially in $t$ and used exponentially many cells of directions. We track the sum of squared weights and find one suitable cell using a constant number of samples.

Assume there is no blue $t$-clique. Set $P=2(K+L+1)$, fix $h>5Pb^2$ and use $H$ as in Section 2. Sample
$$
M=\lceil(tk)^a\rceil
$$
vertices without replacement. The constant $a$ will be sufficiently large depending only on the fixed parameters. Take $C>4a+4$ and then $c>0$ so small that $2Cc<1/2$. In particular $M\le n$ for large $t$. By (1) the expected number of surviving deleted assignments is at most $M^3/(tk)^C=o(1)$. The expected density of $Q=G\cup B$ on this sample is at most $(K+L)/t$. Fix a sample where no deletion survives and $Q$ has density at most $P/t$, possible by Markov's inequality.

The selection input for a group is an internally blue set containing no $W$-edge, of any requested **constant** size $u$. In every set of size $(k+F)^F$, where $F=R_3(26,u)$, such a set exists. Indeed $R_2(k,F)\le\binom{k+F-2}{F-1}$ gives an independent $F$-set for $W$, and the local test excludes a red 26-clique there. This also explains why one need not demand a clique of $G$ in the selection input. A nonedge of $G$ within a separated group cannot send any red triple to another group.

### The weights

Use the looped adjacency matrix $D$ of $Q$ and a probability vector $\mu$ on the current support. Set
$$
v_x(i)=D_{xi},\quad (Tf)(i)=\sum_j D_{ij}\mu_j f(j),\quad
d=T1,\quad p=\sum_i\mu_i d_i,\quad Z=\sum_i\mu_i^2.
$$
Use the norm in $L^2(\mu)$. As in [Separated](Separated.md#2-a-weighted-choice), $p\ge1/(t-1)$ because every independent set in $Q$ has fewer than $t$ vertices. Start with uniform mass on the sample. Fix $\epsilon=1/100$.

At each step first prune vertices with $d_i>2p$, renormalizing after each deletion. With atoms at most $p$, deletion of mass $x$ decreases $p$ to at most $(1-x)p$. We verify the atom bound below. For post-pruning $p$ the weighted proof supplies mass at least $\gamma=\epsilon/(5+\epsilon)$ of vertices with score
$$
d_x^2-2(Td)(x)+2pd_x\le(1+\epsilon)p^2.
$$
Further require
$$
\sum_i\mu_i^2 v_x(i)\le 4p Z/\gamma . \tag{2}
$$
The mean of the left side is $\sum_i\mu_i^2d_i\le2pZ$, so mass at least $\gamma/2$ remains.

### A cell found by sampling

For the fixed tolerance $\eta>0$ in [the correlation bound](Separated.md#3-controlling-correlations-inside-the-cell), we need all chosen candidates to satisfy $\|T(v_x-v_y)\|_2\le\eta p^{3/2}$ pairwise. Adjoin a dummy symbol with zero vector. For a candidate $x$ put probabilities $\mu_y D_{xy}/(2p)$ on vertices $y$ and the remaining probability on the dummy. The mean vector is $Tv_x/(2p)$, and every vector has squared norm at most $2p$.

For $l=\lceil128/\eta^2\rceil$ independent samples the mean squared error of $2p$ times their vector average as an approximation to $Tv_x$ is at most $8p^3/l$, by expanding the square and independence. The error in norm is at most $\eta p^{3/2}/2$ with probability at least $1/2$. Now use the same sampling law for all $x$, half on the dummy and half on $\mu$. The original law at every symbol is at most $2/p$ times this common law. Each candidate thus has probability at least $(p/2)^l/2$ of the same accuracy under common sampling.

By averaging there is one center with candidates of mass at least $\gamma(p/2)^l/4$ within the required radius. The triangle inequality gives the required diameter. By Cauchy–Schwarz this cell has at least
$$
\frac{\gamma^2(p/2)^{2l}}{16 Z} \tag{3}
$$
vertices.

### Controlling the second moment through the selections

Request an internally blue $W$-independent set of the fixed size $u$ needed by [Sections 3 and 4 of Separated](Separated.md#3-controlling-correlations-inside-the-cell) in this cell. That argument now selects $H$ distinct members and returns a distribution on their common nonneighbors with new density at most $p+1.2p^2$. We describe the weight estimates explicitly to justify iterating at smaller $M$.

Write $q_i$ for the mean of $v_x(i)$ over the refined candidate set in that argument. All its candidates satisfy (2). The unnormalized point weights $w_i$ are either zero or $\mu_i/(1-q_i)^{H-1}$ with $q_i\le1-\epsilon$. Thus
$$
w_i^2\le\mu_i^2(1+C_H q_i),\qquad
\sum_i w_i^2\le (1+4C_Hp/\gamma)Z,
$$
where the first bound follows from the mean value theorem and the second by averaging (2). The removed mass is at most $2Hp+4p$, from the $H$ neighborhoods and the cutoff. Hence normalization inflates $Z$ by a further factor $1+O_H(p)$.

Write $p_j,p_j'$ for the densities before and after the pruning at step $j$, starting at $j=0$. For the first $\lfloor t/(3P)\rfloor$ steps all densities are at most $2P/t$. Indeed $p_0\le P/t+1/M$ and $1/p_{j+1}\ge1/p_j-1.2$. The product of the pruning inflation factors for point masses through $J$ steps satisfies
$$
\prod_{j<J}p_j/p_j'\le\frac{p_0}{p_J}\prod_{j<J}(1+1.2p_j')=O_P(1).
$$
The same estimate holds within the next pruning with its current density in the denominator. Use the square of this factor for $Z$. Together with $\sum_{j<J} p_j'=O(1)$ this gives $Z=O_{H,P}(1/M)$ throughout.

These estimates justify the induction. The maximum atom is at most $\sqrt Z=o(1/t)$, so each pruning step is valid, including the last one in any prefix. By (3) each required cell has at least a constant times $Mt^{-2l}$ vertices. Take $a$ large enough that this exceeds $(k+F)^F$ for all large $t$ and $k\ge t$. The constants $H,u,F,l$ are fixed before $a$. The small-density requirements from the weighted argument hold since $2P/t\to0$.

We obtain $\lfloor t/(3P)\rfloor$ groups, separated in $Q$. Section 2 gives a blue set of size at least $h\lfloor t/(3P)\rfloor/b^2>t$ for large $t$. This proves the theorem.

## 4. A simultaneous obstruction in every putative counterexample

Fix the assignment, $B$ and $k$ as in Section 1. Suppose the blue $t$-clique is absent. There is a subfamily of the assignments, viewed as a bipartite graph between pairs and their completions, with all the following properties. A pair or vertex is active when it has at least one remaining incidence. Write $\lambda=1/(4(tk)^C)$.

* The active source pairs contain the complete graph on $k$ vertices.
* At every active pair, more than $\lambda n$ of its remaining receivers must be removed before the forward rule holds.
* At every active receiver, more than $\lambda n^2$ of its remaining source pairs must be removed before the reverse rule holds.

To see this, while any active pair fails the second assertion delete up to $\lambda n$ exceptional incidences, classify all of its remaining incidences as forward and remove this pair from the bipartite graph. Likewise process a failing receiver using the reverse rule and up to $\lambda n^2$ exceptions. Stop when neither operation applies. At most $\binom n2\lambda n+n\lambda n^2$ exceptions were deleted, less than (1). Each forward or reverse class satisfies its own rule, since a source is processed forward at most once and a receiver backward at most once. If the remaining sources did not contain a $k$-clique, ignoring them as $W$ would give exactly the split in Section 1. This proves the claim.

In particular each surviving list has more than $\lambda n/(r+1)$ disjoint separated $(r+1)$-sets of receivers. Each surviving receiver has more than $\lambda n/(2(r+1))$ families of $r+1$ separated source pairs, with the families vertex-disjoint from one another. For the latter, take a maximal collection of such families. Deleting the source pairs touching their used vertices costs at most $2(r+1)n$ per family and leaves no separated family. Both conclusions hold **in the same subfamily**. For $k=t$ the counts are $n/t^{O(1)}$ or greater. With $k=\lfloor n^c\rfloor$ they exceed $\sqrt n$ for large $n$ after decreasing $c$ if necessary.

## 5. Scope and checks

The [companion theorem](Diffuse.md) treats incidence spread in both directions by second moments in the groups. Neither result excludes all possible subfamilies from Section 4. In particular, the moment hypotheses have not been established for every sparse cover.

[Lean](Erdos161Diffuse.lean) verifies the label selection given the pair Ramsey input, the cell diameter and size inequalities, and the unnormalized second moment estimate. The sampling argument, use of the inherited weighted proof and the peeling argument are written proofs. Build instructions appear in [the companion note](Diffuse.md#6-verification).
