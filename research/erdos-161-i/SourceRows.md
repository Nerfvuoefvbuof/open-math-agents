# How many distinct receivers must a blue set reach?

The full problem concerns [arbitrary sparse covers](Cover.md#1-statements-and-quantifiers). This argument controls the union of the red lists even when one point belongs to many of them. In particular it gives a restriction on concentrated one-way interactions with no hypothesis on red triples in the reverse direction.

## 1. Statement

Fix $K>0$, $L\ge0$. Assume $n\ge 2^{t^2}$ for sufficiently large $t$, all red triples are covered by a graph of density at most $K/t$, and the 26- and 27-tests hold. Use the rows from [CoreRows](CoreRows.md#2-partitioning-by-graph-neighborhoods) with the smaller profile tolerance chosen in Section 2 below and without the optional deletion for the second version. They depend only on the graph and fixed constants. There are $t^2\le m\le t^{O_K(1)}$ rows of equal size $H$ covering at least $n/4$ points.

For each point $z$ of these rows one may set aside any $Lm/t$ other rows, rounding down. For $x,y$ in the same row let $R_{xy}$ contain the points $z$ in other rows such that

* $xyz$ is red and neither $xz$ nor $yz$ is a graph edge,
* $z$ did not set aside the row of $x,y$.

Write $R(X)=\bigcup_{xy\in\binom X2} R_{xy}$. Use the same choices of rows set aside for all $X$.

**Theorem.** If there is no blue $t$-clique, there are constants $\beta,c>0$ and an integer $h_0$ depending only on $K,L$ with the following property for **every** choice of rows set aside. In at least half of the rows there is a set $V$ of size at least $H/2$ such that
$$
|R(X)|>\beta |X| n/t \tag{1}
$$
for **every** internally blue $X\subseteq V$ with $h_0\le |X|\le t$. All sizes use the same $V$. Each such $V$ contains a graph clique $A$ of size at least $n^c$ where every individual pair has $|R_{xy}|\ge c n/t$. One can repeat this clique extraction disjointly until less than $H/4$ of $V$ remains.

**One-way consequence.** Write $N=|A|$, $M=\lceil 2^{D t\log_2(2t)}\rceil$ with $D$ sufficiently large as in [OneWay](OneWay.md#2-the-tree-and-the-counts). If all but at most $N^{-1/10}\binom N{23}$ of the 23-sets in $A$ having at most 510 blue triples have at least $M$ common red receivers, then a blue set in $A$ reaches more than
$$
\beta h n/t,\qquad h=\left\lfloor c_1(t^2/\log_2 t)^{1/3}\right\rfloor. \tag{2}
$$
Here $c_1>0$ is a sufficiently small fixed constant. The common receivers can be anywhere outside the 23-set and may vary from set to set. They need not meet the restrictions defining $R_{xy}$. This follows from [Section 1 of OneWay](OneWay.md#1-what-counts-as-a-layer) and (1). If instead the two-layer condition there holds on $A$, the same conclusion works with $h=\lfloor c_1 t/\sqrt{\log_2 t}\rfloor$. The three-layer condition is impossible.

For instance, suppose a set $A$ from this extraction sends all its remaining lists into one pool of size at most $\beta h n/t$. Then **more than** $N^{-1/10}\binom N{23}$ source sets must have at most 510 blue triples and fewer than $M$ common red receivers, even though each of their 253 pairs individually has at least $cn/t$ forced receivers. A concrete sufficient condition for a blue $t$-clique is that every possible such large graph clique with these individual loads both meets the common-receiver condition and has union size at most $\beta h n/t$. The proof does not require the same pool for different cliques.

### A common pool with outliers

Here is a direct exclusion that allows variation across pairs. A clique $A$ supplied by the theorem **cannot** have a pool $B$ disjoint from $A$ with
$$
254M\le |B|\le \beta h n/(2t)
$$
such that every pair in $A$ gives red with at least $253|B|/254$ points of $B$ and has at most $\beta n/(ht)$ remaining receivers outside $B$ in its list $R_{xy}$. Indeed, at most $253|B|/254$ points are missed by the union of the exceptions for the 253 pairs of a 23-set. At least $M$ common receivers remain. But for every $h$-set $X$ in $A$,
$$
|R(X)|\le |B|+\binom h2\frac{\beta n}{ht}<\beta h n/t,
$$
contradicting (2) for the blue $X$ given there. Thus if such pools are available on every candidate large clique in the rows, the original coloring has a blue $t$-clique.

In fact the first argument can use a different pool of size at least $254M$ for each 23-set. The second can use a different pool of size at most $\beta h n/(2t)$ for each internally blue $h$-set. These two kinds of pools need not agree.

## 2. Sampling disjoint blue sets of different sizes

After removing the high graph degrees as in CoreRows, write $n_0\ge n/2$, $D_0=\lceil16(K+1)\rceil$ and $C=2^{2^{18}D_0}$. Choose the row tolerance $\eta$ and the heavy-row cutoff $\theta$ small enough that
$$
64 C^2(\sqrt{D_0}\eta+D_0^2\theta)\le1/32.
$$
Choose $h_0\ge 64 C(2D_0/\theta+L+1)$ and $\beta=1/(512C)$. Call an internally blue set $X$ in one row cheap if $h_0\le |X|\le t$ and $|R(X)|\le \beta|X|n/t$.

Suppose that in at least $m/2$ rows we can pack disjoint cheap sets covering at least half the row. Use these packings and empty packings elsewhere. In each row choose at most one packed set, giving **each set**, regardless of size, probability
$$
p=Ct/(mH).
$$
Assign the remaining probability to choosing none. Indeed there are at most $H/h_0$ packed sets per row and $pH/h_0<1$ for large $t$. Choose independently between rows. The expected number of selected vertices is between $Ct/4$ and $Ct$. A particular vertex is selected with probability at most $p\le 2Ct/n_0\le4Ct/n$.

Use the [crossing graph estimates](CoreRows.md#the-crossing-graph) of CoreRows. All deletion costs below are bounded on the original selection, which permits overlapping charges.

* A point has at most $2D_0m/(t\theta)$ heavy rows. Drop each selected point if a heavy row or one of its set-aside rows was used. Conditional on selecting the point this has probability at most $(2D_0/\theta+L)C/h_0\le1/64$. The expected cost is at most $Ct/64$.
* For each selected set $X$ discard every selected point of $R(X)$. Conditional on choosing $X$, the expected charge is at most $p\beta|X|n/t\le4C\beta |X|$. This counts each receiver only once per source set. Summing gives at most $Ct/128$ in expectation. Equivalently one can use the looser $8Ct/n$ point bound at cost $Ct/64$.
* Remove one point from each selected light triangle. Each uses three distinct rows, so the expected cost is at most $64 C^3 t(\sqrt{D_0}\eta+D_0^2\theta)\le Ct/32$.
* The expected number of selected light crossing edges is at most $8D_0 C^2t$ by the graph degree bound and independence between rows. Removing vertices with initial light crossing degree above $\Delta=512D_0 C$ costs at most $Ct/32$ in expectation by summing degrees.

Some outcome leaves at least $Ct/8$ points. The remaining crossing graph is triangle-free with maximum degree at most $\Delta$. The [independent-set estimate](CoreRows.md#4-finishing-the-constant-size-case) gives more than $t$ independent points since
$$
\frac{Ct\log_2\Delta}{128\Delta}>t.
$$
They are blue. Each row was internally blue. A red triple on three rows would need a crossing edge. For two rows the outside vertex would have appeared either in a set-aside deletion or in $R(X)$. This contradiction proves the packing is impossible.

Take a maximal packing in each row. In at least half the rows, the uncovered set $V$ has size at least $H/2$ and contains no cheap set. This proves (1).

## 3. Forcing high individual loads on the same vertices

On $V$ join two points when $|R_{xy}|\ge\beta n/(h_0 t)$. This implies $xy$ is a covering edge. The graph has independence number smaller than the constant $f=R_3(26,h_0)$. Otherwise there would be an internally blue $h_0$-set on which the sum of all list sizes is at most
$$
\binom{h_0}2\frac{\beta n}{h_0 t}<\beta h_0 n/t,
$$
contradicting (1). Since $H=n^{1-o(1)}$, the bound $R_2(k,f)\le(k+f)^f$ supplies a clique of size at least $n^c$ for any sufficiently small fixed $c>0$, also chosen below $\beta/h_0$. This applies in every remaining subset of size at least $H/4$, proving the disjoint extraction.

This argument does not settle a large common destination of size comparable with $n$ or an unrestricted distribution of lists with small intersections. See [TwoOrders](TwoOrders.md) for the remaining Ramsey question even for very strong one-way concentration.

