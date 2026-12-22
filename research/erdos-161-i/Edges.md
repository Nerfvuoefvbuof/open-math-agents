# Which covering edges have to carry red triples?

Let $G$ be a graph of edge density at most $K/t$ on $n\ge2^{t^2}$ vertices, with fixed $K\ge1$. Color every triple red or blue, with a graph edge in every red triple. Assume every 26-set has at least 572 blue triples. This is one of the [three remaining tests](Routing.md). The results below apply for all sufficiently large $t$.

**If there is no blue $t$-clique, the exceptional edges must contain many cliques of their own, even after edges that do little work are removed.** The argument leaves open whether all these requirements can hold at once.

## 1. What is forced

As in [the earlier estimate](Completions.md), let $F$ consist of graph edges with at least $13n/14$ red completions, and let $J=G\setminus F$. A completion of a pair is a third vertex, distinct from its endpoints. Call a red triple residual if it contains no edge of $F$.

First set aside every red triple covered by $F$. Assign each residual red triple to **any one** of its edges in $J$. Write $w(e)$ for the number assigned to $e$. This convention ignores redundant coverage and counts each residual triple just once. All the conclusions hold for every assignment, although the resulting cliques may depend on the assignment.

Suppose there is no blue $t$-clique. Put
$$
b=\left\lfloor K(602/95)^2\right\rfloor,\qquad B=41b<1647K.
$$
There are positive constants depending only on $K$ for which the following hold.

* **Many edges carry red triples.** At least $c_K n^2/t^B$ edges of $J$ each have $w(e)\ge c_K n/t^{2B-1}$. The earlier sufficient condition used a density exponent greater than $125000000 K$ and counted every edge of $J$, including unused edges.
* **A clique on $t$ vertices.** Some $t$ vertices have every pair in $J$, each with at least $n\,2^{-O_K(t\log t)}$ assigned red completions and at least $n/14-2$ blue completions. In particular, if $J$ contains no graph clique of size $t$, a blue $t$-clique in the triple coloring follows. This works even if $J$ has density of order $1/t$.
* **A larger graph clique.** For some $\gamma_K>0$ there is a set of $\lfloor\gamma_K t^2/\log_2 t\rfloor$ vertices on which each pair lies in $J$ and has at least $\sqrt n$ assigned red completions. Section 4 gives a bound on the number of edge-disjoint cliques for each intermediate size.

A separate estimate uses a different cutoff. For $1<K<2$ fix any
$$
0<\delta<\frac{1-\sqrt{K/2}}{1014}.
$$
Define $F$ using $(1-\delta)n$ red completions in place of $13n/14$, redefine $J$ accordingly, and assign the new residual triples. Then **at least $c_{K,\delta} n^2/t^2$ edges each carry at least $c_{K,\delta} n/t^3$ residual triples**. Each such edge also has at least $\delta n-2$ blue completions. The larger set of exceptions at this cutoff is essential to this particular estimate.

## 2. Finding a large set with no large clique of heavy pairs

We handle the two cutoffs by one calculation. Call edges in $F$ heavy. We will use that every $M$-set contains thirteen vertices with at least $d$ red triples, for the following choices. Here $C$ is a sufficiently large absolute integer.

| Red threshold | $d$ | $M$ | $\beta=1-1014\delta/d$ | $b=\lfloor K/\beta^2\rfloor$ |
| --- | ---: | ---: | ---: | ---: |
| $1-\delta=13/14$ | 86 | $Ct^{40}$ | $95/602$ | $\lfloor K(602/95)^2\rfloor$ |
| $1-\delta$ as in the last paragraph of Section 1 | 1 | $t$ | $1-1014\delta$ | 1 |

The second row follows from the absence of a blue $t$-clique. We prove the first row in Section 5.

Pack disjoint 13-sets which are cliques of $F$ and have at least $d$ red triples each, stopping when no further one fits. With $r$ packed sets, each pair of sets requires at least $2d$ mixed blue triples. Indeed the two internal blue counts sum to at most $572-2d$. Each mixed triple uses one of the 78 pairs in one packed set, and each such pair has at most $\delta n$ blue completions. Hence
$$
2d\binom r2\le78r\delta n.
$$
The leftover set $W$ has size at least $\beta n-13$. By maximality $F[W]$ contains no $M$-clique. We may take $W$ of size exactly $\lceil\beta n-13\rceil$ by further restriction. The graph density of $G[W]$ is at most $(K/\beta^2+o(1))/t$. Notice the strict gap $K/\beta^2<b+1$, even when $K/\beta^2$ is an integer.

## 3. Keeping the degree estimate during deletion

We need a graph lemma. Fix an integer $b\ge1$ and a real $D_0$ with $0<D_0<b+1$. Let a graph $Q$ on $m$ vertices have density at most $D_0/t$ and independence number below $t$. Suppose its edges are split into two graphs, one without a clique of order $M$ and one without a clique of order $k$, where $k,M\ge2$. Then
$$
m\le L\big(tM^{k-1}\big)^b. \tag{1}
$$
The constant $L$ depends only on $D_0,b$ and is uniform in $k,M$. We can assume $m$ is at least a sufficiently large constant times $t$ by increasing $L$.

Pick $D_0<D_1<D_2<b+1$. At current size $v$ delete any vertex of degree greater than $D_1(v-1)/t$. If $e$ is the number of remaining edges, each deletion decreases
$$
2te-D_1v(v-1).
$$
At the start this is at most $-(D_1-D_0)m(m-1)$. Hence at termination
$$
D_1v(v-1)\ge(D_1-D_0)m(m-1).
$$
In particular $v$ is a fixed positive fraction of $m$. Lowering the degree threshold as the graph shrinks avoids a fixed factor loss in the average label size below.

Take a maximum independent set $S$ in the remaining graph. Give each remaining vertex $x$ the label $I(x)=S\cap N[x]$ using the closed neighborhood. Maximality makes the label nonempty, and
$$
\sum_x |I(x)|\le |S|\big(1+D_1(v-1)/t\big)\le D_2 v
$$
for $m/t$ sufficiently large. At least $(1-D_2/(b+1))v$ vertices therefore have labels of size at most $b$. There are at most $t^b$ such labels by listing in fixed order with padding, since $|S|<t$.

Each class of a common short label $I$ has independence number at most $|I|\le b$. An independent subset of the class could otherwise replace $I$ in $S$, because its members are disjoint from $S\setminus I$ and have no neighbors there.

Use the graph Ramsey estimate $R_2(a,j)\le\binom{a+j-2}{j-1}\le a^{j-1}$. The first inequality follows from Pascal's recurrence at a vertex. The second counts nondecreasing words among all words of length $j-1$ over $a$ letters. Each clique of $Q$ has size below $R_2(M,k)\le M^{k-1}$ by the edge split. Each short-label class thus has size at most $(M^{k-1})^b$ by the same estimate with the independence bound. Counting the positive fraction in short classes proves (1).

## 4. Edges carrying substantial assignments

Fix a cutoff from the table. Constants in this section may depend on $K$ and the cutoff, uniformly in $k$. For $k\ge2$ put
$$
R=(tM^{k-1})^b.
$$
We prove that whenever $R\le n^{1/5}$, the graph on $W$ formed by edges in $J$ with
$$
w(e)\ge c\,nt/R^2 \tag{2}
$$
contains at least $c' n^2/(\binom k2 R)$ edge-disjoint $k$-cliques. The constants $c,c'>0$ do not depend on the assignment. In fact as many assignments as in (2) can be required from triples entirely inside $W$.

### A bound allowing both deleted edges and missed triples

Choose $K/\beta^2<D_0<b+1$ and use $L$ from (1). For any graph $D\subseteq J[W]$ containing no $k$-clique, let $E$ be an arbitrary set of extra pairs inside $W$. Let $u$ count red triples inside $W$ missed by all of $F,D,E$, meaning none of their pairs belong to these three sets. We claim that for some constant $\eta>0$,
$$
R\frac{|E|}{n^2}+R^2\frac{u}{n^3}\ge\eta. \tag{3}
$$

Take $s=\lceil 3LR\rceil$ uniform distinct vertices from $W$, increasing $L$ to at least one if necessary. Suppose (3) fails. The expected number of sampled pairs from $E$ plus the expected number of sampled missed triples is at most
$$
|E|\left(\frac{s}{|W|}\right)^2+u\left(\frac{s}{|W|}\right)^3
\le C_0\eta s
$$
for a constant $C_0$ independent of $k$. The expected induced density of $G$ is at most $(K/\beta^2+o(1))/t$.

Choose $D_*$ strictly between $K/\beta^2$ and $D_0$. By Markov's inequality the sample has graph density at most $D_*/t$ with probability bounded below by a positive constant. Choose $\epsilon\in(0,1/2)$ small enough that $D_* /(1-\epsilon)^2<D_0$, then choose $\eta$ sufficiently small. Markov's inequality on the first expectation gives a sample simultaneously satisfying that density bound and having at most $\epsilon s$ counted pairs and triples.

Delete one vertex per counted pair or triple. More than $LR$ vertices remain, with $G$-density at most $D_0/t$ for large $t$. Every remaining red triple has an edge in $F\cup D$. Thus the restricted graph $Q=F\cup D$ has independence number below $t$. Its two parts avoid an $M$-clique and a $k$-clique respectively. This contradicts (1) and proves (3).

### Applying the bound to assigned triples

Count only assignments from residual triples inside $W$, and form $P$ from edges of $J[W]$ meeting (2) for this count. Consider any set $E$ of edges of $P$ whose deletion destroys all its $k$-cliques. Apply (3) to $D=P\setminus E$. Every missed triple is residual and assigned to an edge below threshold. Hence
$$
u\le |E(G)|\frac{cnt}{R^2}\le \frac{cK n^3}{2R^2}.
$$
Take $c=\eta/K$. It follows that $|E|\ge\eta n^2/(2R)$. In particular the union of the edge sets of a maximal family of edge-disjoint $k$-cliques must have at least this many edges, proving the claim. Here edge-disjoint cliques may share vertices.

For $k=2$ the two rows of the table have $R=C^b t^{41b}$ and $R=t^2$ respectively. These give the two bounds on the number of edges. For $k=t$ in the first row, $\log_2 R=O_K(t\log t)$. For $k=\lfloor\gamma_K t^2/\log_2 t\rfloor$ a sufficiently small fixed $\gamma_K>0$ gives $R\le2^{t^2/5}\le n^{1/5}$. The bound (2) is then at least $\sqrt n$ for large $t$. All assigned completions of a fixed pair are distinct. The lower bound on blue completions follows from the definition of $J$.

For each of the large graph cliques just described one may choose **two distinct outside witnesses per pair**, one red and one blue, with no vertex used twice as a witness anywhere in this clique. Greedily exclude the vertices of the clique and all earlier witnesses. The excluded count is at most $k+2\binom k2$, smaller than both color bounds for large $t$.

## 5. Eighty-six red triples on thirteen vertices

We prove the first row of Section 2. The following counts use absolute positive constants. We may choose the constant $C$ in $M=Ct^{40}$ last.

In any set of size $m\ge2t$ the red density is at least $c_0/t^2$. Indeed any $2t$ vertices have more than $t$ red triples, since deleting one point per red triple would otherwise leave a blue $t$-clique. Average over the $2t$-subsets. We will also use the elementary inequality $\sum_i a_i^j\ge N(\sum_i a_i/N)^j$ for nonnegative entries and $j=2,4$ over $N$ terms.

**Four vertices and a common graph.** Work on $m=M$ vertices. For each pair $y,z$ count the number of red completions in this set. The average count is at least $c_1m/t^2$. By the fourth moment inequality, summing their fourth powers gives at least $c_2 m^6/t^8$ choices of a pair and an ordered four-tuple $X$ making all four triples red. Repeated entries in $X$ cost only $O(m^5)$ choices. Fix a distinct $X$ for which the graph $Q$ on the remaining vertices, joining $y,z$ when all four triples are red, has at least $c_3m^2/t^8$ edges.

**Four more vertices with two internal red triples.** For a vertex $z$ of $Q$ write $a_z$ for its degree. Retain the terms with $a_z\ge c_4m/t^8$, choosing $c_4$ small enough that their degree sum is at least $c_3m^2/t^8$. Inside its neighborhood of size $a_z$, the mean internal red completion count of a pair is at least $c_5 a_z/t^2$. Summing the squares gives at least $c_6 a_z^4/t^4$ ordered choices of $Y=(y_1,y_2,y_3,y_4)$ there with both $y_1y_2y_3$ and $y_1y_2y_4$ red. We have decreased the constant to remove the $O(a_z^3)$ choices with collisions, using $a_z\gg t^2$.

Sum over these $z$. The fourth moment inequality gives at least $c_7m^5/t^{36}$ pairs $(z,Y)$. Fix one distinct $Y$ with at least $c_7m/t^{36}$ common neighbors in $Q$. Call their set $U$. It is disjoint from $X,Y$.

**Five vertices with four internal red triples.** The size of $U$ is at least $c_7 Ct^4$. Averaging the red density inside $U$ over a first vertex gives a vertex whose red link graph has edge density at least $c_0/t^2$ on the other vertices. In a graph of this density on $h$ vertices the average number of common neighbors of a pair is at least a positive constant times $h/t^4$ for $h$ sufficiently large compared to $t^4$. Indeed the sum over pairs is $\sum_v\binom{\deg v}2$, and the second moment inequality gives the estimate. Taking $C$ large enough, some pair has two distinct common neighbors. The resulting four-cycle together with the first vertex gives five vertices $Z$ with at least four red triples.

The $4\cdot4\cdot5=80$ triples meeting $X,Y,Z$ once each are red by construction. Adding two in $Y$ and four in $Z$ gives 86 as required.

## 6. Why a graph count alone has limits

The following graph example separates the graph argument from the triple-coloring question. Take $t-1$ equal groups, each divided into $M-1$ equal cells. Make $G$ the union of the group cliques, $J$ the union of the cell cliques and $F=G\setminus J$. Take $n$ divisible by $(t-1)(M-1)$ and as large as needed.

Then $\alpha(G)=t-1$, the density of $G$ is below $1/(t-1)$, and $\omega(F)=M-1$. Yet the density of $J$ is asymptotic to $1/((t-1)(M-1))$ when the cells grow. For $M=t$ this attains the order $t^{-2}$ of the second graph bound. For $M=Ct^{40}$ it has order $t^{-41}$. Thus just the independence and clique restrictions after packing cannot force order $t^{-2}$ in the latter case. There is no triple coloring specified in this example.

In the [conditional tournament example](Completions.md#5-why-the-edge-count-alone-is-difficult) all graph pairs have roughly half the host as red completions. Each pair's red triples with a third vertex outside its tag have only that pair in $G$, so their assignment is forced. A [different conditional construction](EdgeExample.md) gives exceptional density $O(t^{-2+\epsilon})$ for arbitrarily small fixed $\epsilon>0$ if the quadratic-exponent bound for red four-cliques against blue cliques fails.

## 7. Scope and verification

The [Lean file](Erdos161Edges.lean) checks the fourth moment inequality, packing and threshold arithmetic, degree deletion, short labels, the exchange count, the graph Ramsey exponent calculation, the low-load estimate and the conversion from a bound on edge deletions to a packing bound. The graph constructions, sampling and asymptotic estimates are written proofs. After building Erdos161Routing.olean, run

~~~sh
lake env lean -o Erdos161Edges.olean Erdos161Edges.lean
~~~

The large cliques here are in the **graph of pairs**. Two different pairs can have completely different sets of red completions. In particular the argument does not provide many vertices simultaneously completing every pair of a clique in red or in blue. This is why it leaves the [local Ramsey assertion](Cover.md) and the full triples case open.
