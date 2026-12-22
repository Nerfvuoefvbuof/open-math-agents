# A common subset for the two colors

**Partial result for Erdős 161(i).** Suppose a coloring avoids a monochromatic $k$-set of triples. The [Lean proof](Erdos161Pivots.lean) finds one set of vertices on which every link has large cliques in **both** colors, even after restricting its vertices. Almost every pair in that same set belongs to such cliques from both endpoints.

Two companion arguments show how to [put opposite biases on the same pairs](Sweeps.md) and [test these conclusions against a construction](Scales.md#6-what-the-same-coloring-can-also-do). The question about the [sum across scales](Local.md#4-an-equivalent-bound-across-scales) remains open.

## 1. What holds on the common set

The link of a vertex $x$ is the graph on the other vertices in which the color of $yz$ is the triple color of $\{x,y,z\}$. A clique in this link specifies all triples made from $x$ and two members of the clique. It imposes no conditions on triples entirely inside the clique.

**Theorem.** Let $k,r,D,N$ be positive integers. If a coloring on

$$
n\ge N(4kD)^{2kr}
$$

vertices has no monochromatic $k$-set, then there is one set $S$ of size at least $N$ with the following property. For every $x\in S$ and every $T\subseteq S\setminus\{x\}$ of size at least $|S|/D$, the link of $x$ on $T$ contains both a red $r$-clique and a blue $r$-clique. This is `Pivot161.common_links`.

Call an ordered pair $(x,y)$ of distinct members of $S$ **supported** if the link at $x$ on $S\setminus\{x\}$ has both a red $r$-clique containing $y$ and a blue $r$-clique containing $y$. Then

* for each $x$, fewer than $2|S|/D$ choices of $y$ are unsupported,
* fewer than $4|S|^2/D$ ordered pairs are unsupported in at least one of the two directions.

These are `Pivot161.Rich.unsupported` and `Pivot161.Rich.unsupported_both`. The four cliques attached to a pair can have different vertex sets.

**Quadratic scale.** For $k\ge3$ take $D=64k^2$ and $r=\lfloor k/\log_2 k\rfloor$. The size cost is at most $2^{22k^2}$, since $\log_2(4kD)=8+3\log_2 k\le11\log_2 k$. Thus if $n\ge N2^{22k^2}$ we can take $|S|\ge N$ with fewer than $|S|^2/(16k^2)$ exceptional ordered pairs. This substitution is a written consequence of the formal theorem.

## 2. Proof by successive choices of vertices

We plan to choose $2k$ vertices, called pivots. Each pivot $p$ receives a preferred color $b_p$. Our aim is to make each triple have the preferred color of its earliest pivot. At least $k$ pivots then have the same preferred color.

Let $U$ be the current set of candidates. For each previously chosen pivot $p$ draw a graph on $U$ where $yz$ is an edge when the triple $pyz$ has color different from $b_p$. Let $h_p$ be its clique number, including isolated singletons when $U$ is nonempty. This number cannot increase when we restrict $U$. Set $Q=4kD$.

Suppose $|U|\ge N$ and $U$ fails the conclusion of the theorem. We can choose $x\in U$, a set $T\subseteq U\setminus\{x\}$ with $|T|\ge |U|/D$ and a preferred color $b_x$ such that the opposite color has no $r$-clique in the link at $x$ on $T$.

There are two possible steps.

1. **Reduce an old clique number.** If $x$ has more than $|U|/Q$ neighbors in one old graph, restrict $U$ to those neighbors. Leave $x$ out of the list of pivots. The clique number of that graph drops by at least one, since $x$ could be added to any clique on the retained vertices.
2. **Choose a new pivot.** Otherwise remove from $T$ all neighbors of $x$ in all old graphs. At most $2k|U|/Q=|U|/(2D)$ vertices are removed. Record $x$ with color $b_x$ and use the remaining set as $U$. All earlier pivots now give their required colors on triples with $x$ and any future pivot. The new graph has clique number at most $r-1$.

If $m$ more pivots are required, track the nonnegative integer

$$
mr+\sum_p h_p.
$$

It starts at $2kr$ and drops by at least one at every step. Each step keeps at least a $1/Q$ fraction of $U$. Hence the initial size condition keeps $|U|\ge N$ until we have either found the required common subset or completed the list of pivots. The latter outcome gives a forbidden monochromatic set.

The formal recursion `Pivot161.search` records two monochromatic sets, one per color, with total size at least the number of pivots required. It checks the conditions from the earlier pivots within each of the two sets, which suffices for the conclusion.

To prove the pair estimates, fix $x$ and one color. The set of vertices belonging to no $r$-clique in that color in the link at $x$ must have size less than $|S|/D$. Otherwise it would itself contain such a clique. Add the two exceptional counts, sum over $x$, then include the reversed pairs.

## 3. Keeping the support after removing pairs

Here is a written strengthening. There is a graph $G$ on $S$ missing fewer than $2|S|^2/D$ unordered pairs, in which each ordered edge $(x,y)$ is supported using only vertices in the **current neighborhood of $x$ in $G$**. The condition is about the spokes from $x$. The other pairs in a link clique need not be edges of $G$.

Start with all pairs. If at some ordered edge $(x,y)$ there is a color $b$ for which no $r$-clique of color $b$ through $y$ exists in the link of $x$ on its current neighbors, remove the edge and record $(x,b)$. Stop when no further removal is possible. For each fixed record $(x,b)$, let $T$ consist of the other endpoints of its removed pairs. If $|T|\ge |S|/D$, choose a color-$b$ link clique of size $r$ inside $T$. At the first removal among its spokes from $x$, all members are still neighbors of $x$. This contradicts the record for that removal. Summing over the $2|S|$ possible records proves the claim.

**Combining the two tests on one graph.** A [separate argument](Core.md) interleaves the link calculation with a count of possible extensions of ordered graph cliques. It keeps the quadratic exponent for $r$ of order $k/\log k$ while getting opposite biases and both colors of link cliques at every retained edge.

## Verification

Use the [pinned Lean project](README.md#verification-and-sources) after building the threshold definition. Run

```sh
lake env lean -o Erdos161Multiplicity.olean Erdos161Multiplicity.lean
lake env lean -o Erdos161Structure.olean Erdos161Structure.lean
lake env lean Erdos161Pivots.lean
```

All four axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The numerical choices and Section 3 are written arguments.
