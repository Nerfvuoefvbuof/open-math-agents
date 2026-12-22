# Common red and blue completions on the same clique

Use the [covering graph](Edges.md#1-what-is-forced) on $n\ge 2^{t^2}$ vertices with edge density at most $K/t$, for fixed $K\ge1$ and sufficiently large $t$. Every red triple contains a graph edge. Assume every 26-set has at least 572 blue triples. We ask what happens if there is **no blue $t$-clique**.

Write $F$ for the edges with at least $13n/14$ red completions, and $J=G\setminus F$. Assign each red triple with no edge in $F$ to any one of its edges in $J$. Keep the graph
$$
P=\{e\in J:\text{at least }\sqrt n\text{ triples are assigned to }e\}.
$$
All statements hold for any fixed assignment.

## 1. Results

**A common completion for every pair.** There is a clique $Y$ in $P$ on $\lfloor c_K\sqrt{t/\log_2 t}\rfloor$ vertices and there are disjoint sets $R,B$ outside $Y$, each of size at least $n^{89/100}$, such that

* every vertex of $R\cup B$ is joined in $P$ to every vertex of $Y$,
* every pair in $Y$ gives red with **every** vertex of $R$, and
* every pair in $Y$ gives blue with **every** vertex of $B$.

In particular the red triples here have all three pairs in $J$. Their actual colors are specified. The assignment may give credit to a different pair in the same triple. [Section 4](#4-what-the-assignment-can-do) controls this distinction. A [companion result](Assigned.md) obtains large intersections of the assigned sets for all pairs across a bipartition.

**Repeated choices.** There is a fixed set $W$ of size $\Omega(n)$ such that the same conclusion holds inside every $V\subseteq W$ with $|V|\ge n^{9/10}$, with both witness sets in $V$. In particular one can pack disjoint such cliques covering all but fewer than $n^{9/10}$ vertices of $W$. The witnesses for different cliques may be reused. [Section 3](#iterating-the-intersections) also gives nested choices for either color at each step.

If one witness per color suffices, the clique $Y$ can be taken of size $\lfloor c'_K t/\log_2 t\rfloor$, with the two witnesses adjacent in $P$.

**Reversing the repeated side.** There are also disjoint $A,Z$ whose union is a clique in $P$, of sizes at least
$$
|A|\ge c''_K(t/\log_2 t)^{1/13},\qquad
|Z|\ge c'''_K t^2/\log_2 t .
$$
Every triple with two entries in $A$ and one in $Z$ is red. Every triple with one entry in $A$ and two in $Z$ is blue. We may take $A\subseteq Y$, with $Z$ in the common red neighborhood of $Y$, and still have at least $n^{89/100}$ common blue witnesses for $Y$.

These are necessary conditions and give exclusion criteria for the [local Ramsey question](Cover.md). They do not exclude the general case. The sets of pairs forming cliques here are graph cliques. No single triple color is asserted inside those sets.

## 2. Preparing a sample in any large subset

By [the 13-set packing](Edges.md#2-finding-a-large-set-with-no-large-clique-of-heavy-pairs), some set $W$ of size $\Omega(n)$ has no clique of $F$ of order $M=Ct^{40}$ for an absolute integer $C$. We will only use this property of $W$. In particular the estimates below can have absolute constants, and the argument in this note works even without the density bound on $G$. The [assigned-pair result](Assigned.md) separately uses that bound.

Fix any $V\subseteq W$ of size at least $n^{9/10}$. Call a sample clean if every red triple inside it has a pair in $Q=F\cup P$. Every red triple missed by $Q$ is assigned to an edge of load less than $\sqrt n$. Hence there are at most $n^{5/2}$ such triples in the entire host. For a uniform sample of $s\le n^{1/100}$ distinct vertices of $V$ their expected count is at most
$$
n^{5/2}(s/|V|)^3\le n^{-17/100}.
$$
Thus at least half of all $s$-sets in $V$ are clean, uniformly for every such $V$. This statement involves no simultaneous random choices among different $V$.

Two graph facts hold on each clean sample.

* Let $E$ consist of all pairs outside $F$, including pairs outside $G$. In every subset $U$ of size at least $D=2M$ some vertex has at least $|U|/D$ neighbors in $E[U]$. Otherwise the greedy bound $|U|/(\Delta+1)$ for the independence number, with $\Delta$ the maximum degree, would give an independent set of size at least $M$ in $E$, hence a clique in $F$.
* The graph $H$ of pairs outside $Q$ has clique number below $t$. Any such clique of order $t$ would be blue in triples by cleanliness. We have $P=E\setminus H$. We keep $H$ among the graphs to be avoided throughout the selection. This costs fewer than $t$ extra restrictions in total, even if the pool changes many times.

## 3. Comparing the colors given by two vertices

Fix $2\le k\le t$. Put $q=t+26$, $L=D(6q+3)$ and
$$
s=L^{t+1+q(6k+1)}.
$$
We claim that every clean $s$-set in $W$ contains a $k$-clique $Y$ in $P$ with a common red witness and a common blue witness. All pairs on these $k+2$ vertices belong to $P$.

First, whenever the current pool $U$ has a vertex of degree greater than $|U|/L$ in $H[U]$, restrict the pool to its neighborhood in $H[U]$. Each such step drops the clique number of $H$ by at least one. When no such step is possible, choose a reference vertex $a$ with at least $|U|/D$ neighbors in $E[U]$. Keep those neighbors, discarding its neighbors in $H$. At least $|U|/L$ vertices remain and all are joined to $a$ in $P$.

For a pair $x,y$ in the pool let $f(x,y)$ be the color of $axy$. For each vertex $z$ selected later, put two graphs on the pool remaining immediately after its selection. They consist of pairs $xy$ in $P$ with
$$
f(x,y)\ne c(z,x,y)
$$
where $c$ is the triple coloring. Split the disagreements according to the value of $f$. If either graph has a clique of order $k$, the two vertices $a,z$ give the desired opposite common witnesses.

The construction also works if we divide each of these two graphs into three graphs according to which pair receives the red triple. To label the pairs, order the two leaves $x,y$ by a fixed host order. The three possibilities are the pair of leaves, the red witness with the smaller leaf, and the red witness with the larger leaf. All three pairs of the red triple are in $P$, so it has an assignment. We use these six graphs to include this extra conclusion.

Suppose no such clique occurs in a single graph. We keep a list of the selected vertices, called pivots. The pool is always adjacent in $P$ to $a$ and to all pivots. The potential is the sum of the clique numbers of $H$ and all the disagreement graphs restricted to the current pool.

1. If $H$ or some disagreement graph on the pool $U$ has a vertex of degree greater than $|U|/L$, restrict to its neighborhood in that graph. Its clique number drops by at least one, since the vertex would extend any clique in its neighborhood. No other clique number increases. Repeat until every graph has maximum degree at most $|U|/L$.
2. Choose a pivot $x$ with at least $|U|/D$ neighbors in $E[U]$. Keep those neighbors and discard every neighbor of $x$ in $H$ or in any old disagreement graph. There are at most $6q+1$ graphs to avoid. All retained vertices are joined to $x$ in $P$. Among what remains keep the more frequent value of $f(x,y)$, breaking ties arbitrarily, and the vertices giving it. Label $x$ by this common value. At least $|U|/L$ vertices remain since $L/D=6q+3$.
3. Add the graphs for $x$ and return to step 1 until there are $q$ pivots.

At most $6k$ units of potential are added by a pivot. The graph $H$ contributes fewer than $t$ units initially, including its use before choosing $a$. Thus the total number of restrictions, counting the reference and pivot choices, is at most $t+1+q(6k+1)$. The starting size $s$ suffices. Before any required step the pool has at least $L\ge D$ vertices, by the same budget with one step still to pay for.

Take three pivots $z,x,y$ in selection order. At the step choosing $x$, every disagreement with $z$ was discarded on pairs $xy$ retained for later use. Hence
$$
c(z,x,y)=f(x,y)=\text{the label of }x.
$$
Every triple has the color of its middle pivot. There are at least 26 red-labeled pivots or at least $t$ blue-labeled pivots. The former gives a red 26-clique, violating the 26-test, and the latter a blue $t$-clique. This proves the claim, including the three-way assignment refinement.

Since $\log_2 s=O(kt\log_2 t)$, taking $k=\lfloor c'_Kt/\log_2 t\rfloor$ with sufficiently small constant gives $s\le n^{1/100}$. A clean sample in $V$ now gives the one-witness conclusion.

### Counting common witnesses

Write $v=|V|$ and suppose $s\le n^{1/100}$. At least half of the $s$-sets contain a configuration consisting of $Y$, a red witness and a blue witness. Each configuration belongs to $\binom{v-k-2}{s-k-2}$ such sets at most. Thus the number of configurations in $V$ is at least
$$
\frac12\frac{\binom{v}{k+2}}{\binom{s}{k+2}}\ge\frac12(v/s)^{k+2}.
$$
There are at most $3v^k$ choices for $Y$ and its assignment type. Thus one choice occurs with at least $v^2/(6s^{k+2})$ ordered witness pairs. Since either witness has at most $v$ choices, both witness sets have size at least
$$
\frac{v}{6s^{k+2}}\ge v\,2^{-C_0 k^2t\log_2 t}
$$
for an absolute constant $C_0$. Each red witness counted here has the specified assignment type on all pairs of $Y$.

For $k=\lfloor c_K\sqrt{t/\log_2 t}\rfloor$ with $c_K$ sufficiently small, $6s^{k+2}\le n^{1/100}$. This gives at least $n^{89/100}$ witnesses of each color, proving the first statement as claimed. Repeatedly applying the result after removing only the selected $k$-clique proves the packing claim.

### Iterating the intersections

For any $2\le k\le c_K\sqrt{t/\log_2 t}$ we can make a binary tree of choices of depth at least
$$
\left\lfloor c_0\,\frac{\log_2 n}{k^2t\log_2 t}\right\rfloor
$$
for an absolute $c_0>0$. Start with $W$. At each internal node put the selected $k$-clique, then use the common red and common blue witness sets inside the current set as the two child sets. Siblings are disjoint, and the vertices of the clique are excluded from both. By the last estimate a node at depth $j$ has at least $|W|2^{-C_0jk^2t\log_2 t}$ available vertices. Taking $C_0c_0<1/20$ suffices to keep every set above $n^{9/10}$ up to the displayed depth.

All cliques along any path together form a clique of $P$. For each earlier clique, every pair in it gives the chosen branch color with **every** later vertex on that path, including every vertex of the final set. This allows either color at each step. It leaves open the colors of triples meeting three different cliques.

## 4. What the assignment can do

For the chosen $Y$, the common red witnesses of one assignment type either credit every pair of $Y$, or they all credit the pair joining the witness to the smaller leaf, or they all credit the pair joining the witness to the larger leaf. In the last two cases split $Y$ into an initial and a final half. Every pair between the red witnesses and the credited half receives a triple with every vertex of the other half.

One cannot infer that a common red witness will always credit the leaf pairs. For example, fix a total order and assign a red triple with all three pairs in $J$ to its two extremes. For a fixed witness, the pairs credited in this way must straddle it. They form a bipartite graph, which contains no triangle. This assignment can be extended arbitrarily on the other residual triples. It explains the distinction even for cliques with very many common witnesses and all pairs to the witnesses in $J$.

## 5. Reverse triples

Let $R$ be the set of at least $n^{89/100}$ common red witnesses inside $V$ from Section 3. Take a clean sample $U_0$ of $\lfloor n^{1/25}\rfloor$ vertices from $R$. One exists since the expected number of missed triples is at most $n^{5/2}(n^{1/25}/n^{89/100})^3=n^{-1/20}$. Thus both graph facts of Section 2 apply. Take $Y_0\subseteq Y$ of size
$$
r=\lfloor c_1(t/\log_2 t)^{1/13}\rfloor
$$
for a sufficiently small positive constant $c_1$ depending on $K$. For each 13-subset $T$ of $Y_0$ define a graph on $U_0$ by joining $u,v$ whenever $c(y,u,v)$ is red for every $y\in T$.

**Each such graph has clique number below $t$.** Indeed in a $t$-clique of the graph take any 13 vertices $S$. All mixed triples between $S$ and $T$ are red, using the common-witness property in the other direction. Since $2\binom{13}3=572$, the 26-test forces every internal triple on each side to be blue. As $S$ was arbitrary, the graph clique would be a blue $t$-clique of triples.

Include $H$ from Section 2 as one further graph, making $g=1+\binom r{13}$ graphs. Put $L'=4D(g+1)(r+1)^{12}$. Starting with $U_0$, perform the same neighborhood restrictions as in Section 3 whenever a graph has a vertex of degree greater than the current pool size divided by $L'$. There are at most $gt$ such restrictions over the entire procedure, since the graphs are fixed and their total clique number never increases.

When all the graphs have low degree in the current pool $U$, choose a pivot $x$ with at least $|U|/D$ neighbors in $E[U]$. Keep these neighbors, deleting its neighbors in every one of the $g$ graphs. The survivors are joined to $x$ in $P$. At least $|U|/(2D)$ points survive. For each surviving $v$ record the set of all $y\in Y_0$ making $yxv$ red. It has size at most twelve by the deletion. There are at most $(r+1)^{12}$ records. Keep a largest class, retaining at least $|U|/L'$ points. Label $x$ by its record and continue. Every later pivot gives this same record with $x$.

We can take $m=\lfloor c_2 t^2/\log_2 t\rfloor$ pivots. Indeed $\log_2 L'=O_K(\log t)$ and $gt\le t+c_1^{13} t^2/\log_2 t$, so choosing $c_1,c_2$ small gives $(L')^{gt+m}\le n^{1/25}$. The pivots form a clique in $P$ and all its vertices belong to $U_0$.

Finally take a uniform $A\subset Y_0$ of size $\lfloor r/2\rfloor$. For large $t$, every pivot record is disjoint from $A$ with probability at least $4^{-12}$, by exposing whether each of at most twelve elements lies in the complement. Fix $A$ avoiding at least $4^{-12}m$ records and let $Z$ be those pivots. For any pair in $Z$ use the earlier pivot's record. It misses $A$, so every reverse triple is blue. The forward triples are all red by $Z\subseteq U_0$, proving the claim.

## 6. Verification and the gap

The [Lean proof](Erdos161Common.lean) checks the finite selection argument. The theorem **common_tagged** takes the degree property for $E$, a size budget depending on the clique number of $H$, and absence of the two monochromatic cliques as hypotheses. In that theorem the usable relation called $J$ in Lean is $P$ here. For any symmetric reference coloring and any three-way labeling symmetric in the two leaves, it produces a clique of usable pairs on which the reference color is constant, one common witness gives the opposite color, and all labels coincide. The theorem **common** gives the simpler version without the extra graph or labels.

The file checks the neighborhood restriction step, the potential bound, selection of a chain and conversion to monochromatic subsets. It also checks the numerical implication about two internal blue counts bounded by 286. The initial choice of a reference vertex, the application to actual assignments, sampling, incidence counting, iteration and reverse selection are written proofs.

After building Erdos161Edges.olean, run

~~~sh
lake env lean -o Erdos161Common.olean Erdos161Common.lean
~~~

The new intersections hold on a suitably selected clique. They control triples with two entries in the clique. A [conditional construction](Assigned.md#4-a-conditional-limit-for-a-prescribed-clique) illustrates the difficulty of prescribing the clique in advance. The argument does not force color agreement on the triples internal to the common neighborhoods. The [local Ramsey assertion](Cover.md) and the full triples question remain open.
