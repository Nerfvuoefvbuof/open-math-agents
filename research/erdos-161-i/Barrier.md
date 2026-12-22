# A limit on choosing a reference coloring

**Written result for Erdős 161(i).** One approach to the [transfer theorem](Structure.md#3-transferring-a-count-through-a-change-of-colors) is to pass to a large subset and look for a binary tree or another reference coloring described by a small number of pair tests. We give an example where this search must fail on every large subset, even though every prescribed pattern occurs.

Call a set of ordered triples of distinct vertices a **triad** if membership is given by three pair tests, one for each pair of positions. We allow ordered pair tests. Write $g_b$ for the ordered triples of color $b$ in a reference coloring $g$.

**Theorem.** For each integer $k\ge100$ there is a two-coloring $c$ of triples on $N=2^{k^3}$ vertices with the following properties.

1. Every subset of size at least $2^{60k^2}$ contains a copy of every two-coloring of triples on $k$ vertices.
2. On every subset $W$ of size $m\ge 2^{90k^2}$, no choice of $g$ and $b$ has all three properties below.
   * There are at least $m^{2k}2^{-48k^3}$ unordered $2k$-cliques of color $b$ in $g$.
   * For every triad $T$ on $W$,
     $$
     |T\cap g_b|\le 4|T\cap g_b\cap c_b|+2^{-(291k^2+2)}m^3.
     $$
   * $g_b$ is a union of at most $2^{k^2}$ triads. They may overlap.

The first two requirements on $g$ are precisely the hypotheses of the transfer theorem with $A=6$. The restriction on the number of triads applies only to the reference color.

## 1. Pair labels with a random color table

Give every unordered pair an independent uniform label from $q=2^{32k^2}$ possibilities. Color each triple by a table indexed by the unordered multiset of its three pair labels. Initially choose the entries as independent fair signs. Write $f(x,y,z)$ for the resulting sign, with value zero if two vertices coincide.

For a vertex set $U$ of size $s$, define the average

$$
H(U)=\mathbb E_{x_0,x_1,y_0,y_1,z_0,z_1\in U}
\prod_{i,j,\ell\in\{0,1\}} f(x_i,y_j,z_\ell),
$$

where all six choices are independent and uniform. On six fixed distinct vertices, if the twelve pair labels used in this product are all different, its eight table entries are distinct. The product then has expectation zero over the table. The probability of a label collision is at most $66/q$. Fix a single table for which the expectation of the product over pair labels on six distinct vertices is at most $66/q$. This expectation is the same for every ordered choice of six distinct vertices. Thus

$$
\mathbb E H(U)\le 66/q+15/s.
$$

Changing one pair label changes $H(U)$ by at most $48/s^2$. There are twelve pair positions, two orientations of the changed pair, at most $s^4$ completions and a change of at most two per product. For $s\ge2^{60k^2}$ the mean is at most $2^{-29k^2}/2$. McDiarmid's bounded differences inequality gives

$$
\Pr[H(U)>2^{-29k^2}]
\le \exp\left(-s^2 2^{-58k^2}/2304\right).
$$

Indeed the sum of the squared change bounds is at most $\binom s2(48/s^2)^2\le1152/s^2$, and the upper tail at distance $a$ from the mean is at most $\exp(-2a^2/(1152/s^2))$. There are at most $N^s$ choices of $U$ of size $s$. Since $s\cdot 2^{-58k^2}/2304\ge 2^{2k^2}/2304>\ln N+1$, the sum of the failure probabilities is at most $\sum_{s\ge1}e^{-s}<1$. Fix labels making the bound hold simultaneously.

For any three pair indicators $P(x,y),Q(x,z),R(y,z)$, Cauchy–Schwarz gives

$$
\left|\mathbb E_{x,y,z\in U} f(x,y,z)P(x,y)Q(x,z)R(y,z)\right|^8\le H(U).
$$

First square and discard $R$ by averaging over $y,z$ outside the inner average over $x$. This duplicates $x$. Repeat with $y$ to discard both copies of $Q$, then with $z$ to discard the four copies of $P$. Let $L$ be the set of triples satisfying the three pair tests, now **allowing repetitions**. For either color $b$ we obtain

$$
\left| |L\cap c_b|-\tfrac12|L|\right|
\le \tfrac12\left(2^{-29k^2/8}+3/s\right)s^3
\le \lambda s^3,\qquad \lambda=2^{-7k^2/2}. \tag{1}
$$

Here $c_b$ contains only distinct triples. At most $3s^2$ triples have a repeated vertex.

## 2. Every prescribed pattern occurs

Fix a coloring on $k$ positions and a set $U$ as above. For a family $F$ of triples of positions, let $p(F)$ be the probability that a uniformly random map to $U$ respects every prescribed color in $F$, including distinctness on each tested triple.

We show by induction on $|F|$ that adding any new triple $e$ gives $p(F\cup\{e\})\ge p(F)/4$. Let $F_0$ consist of the triples in $F$ disjoint from $e$. Fix the entries outside $e$ satisfying $F_0$. Every remaining test from $F$ involves at most two positions of $e$, so together they give three pair tests. Applying (1) and averaging yields

$$
p(F\cup\{e\})\ge \tfrac12 p(F)-\lambda p(F_0).
$$

By adding the removed constraints back one at a time, the induction hypothesis gives $p(F_0)\le 4^{3\binom{k-1}{2}}p(F)$. When $F$ is empty this holds directly. Since $\lambda 4^{3\binom{k-1}{2}}\le 1/4$, the induction closes. Starting with $p(\varnothing)=1$ gives positive probability for the full pattern, whose maps are injective.

## 3. The comparison forces the reference color to be sparse

Suppose the comparison and the union condition hold on $W$. Test the three exact pair labels in a fixed order. For any label choice whose table entry is opposite to $b$, the intersection with $c_b$ is empty. Summing over at most $q^3$ tests gives

$$
|g_b\setminus c_b|\le q^3 2^{-(291k^2+2)}m^3
=2^{-(195k^2+2)}m^3.
$$

Put $h=2^{-30k^2}m$. For every $U\subseteq W$ of size $s\ge h$, the last bound is at most $2^{-(105k^2+2)}s^3$. Also $s\ge2^{60k^2}$, so (1) applies. Restrict each triad in the union to $U$. Each resulting triad $T$ lies in $g_b$, so by (1) in the opposite color,

$$
\tfrac12 |T|\le |T\setminus c_b|+\lambda s^3\le (2^{-(105k^2+2)}+\lambda)s^3.
$$

Sum this over the union, allowing overcounting. With $\alpha=2^{-k^2}$ we have proved

$$
|g_b\cap U^3|\le \alpha^2 s^3\qquad (|U|\ge h). \tag{2}
$$

## 4. Counting cliques by deleting pairs

On any $u$ vertices of $W$, start with all pairs active. An active triangle is a triple in $g_b$ whose three pairs are still active. As long as some pair remains active, we can remove one with at most $\max(\alpha u,h)$ third vertices completing an active triangle.

Indeed, otherwise let $V$ be the set of endpoints of active pairs and put $v=|V|$. Each endpoint has degree greater than $\max(\alpha u,h)$, so $v>h$. There are more than $v\alpha u$ ordered active pairs and each has more than $\alpha u$ completions. This gives more than $v(\alpha u)^2\ge\alpha^2 v^3$ ordered triples in $g_b\cap V^3$, contradicting (2).

Count each $2k$-clique by its first removed pair. Every other vertex of the clique completes an active triangle at that moment. Recurse on this set of possible third vertices, starting again with all pairs active. At depth $i$ the available size is at most $m\alpha^{\min(i,30)}$, since $h=m\alpha^{30}$. On $u$ available vertices there are at most $u^2$ choices of pair. After $k$ steps all vertices are determined. The number of cliques is at most

$$
m^{2k}2^{-2k^2\sum_{i=0}^{k-1}\min(i,30)}
=m^{2k}2^{-2k^2(30k-465)}
<m^{2k}2^{-48k^3}.
$$

This excludes the required count.

## 5. Binary trees and pair labels

For a tree on $m$ leaves as in [Section 2](Structure.md#2-a-binary-tree-with-arbitrary-colors-on-pairs-of-branch-points), mark the edge leading to the smaller child at each split, breaking ties arbitrarily. Each root-to-leaf path has at most $\lfloor\log_2m\rfloor$ marked edges, since each reduces the number of possible leaves by at least half.

In an ordered triple assign roles $x,y,z$ to the three positions. Use $x$ for the singleton at the upper split. At the lower split of $y,z$, let $y$ lie in the marked child. Fix an index $j$ and let $v$ be the parent of marked edge number $j$ on the path to $y$, counting from the root. If there is no such edge, reject $(y,z)$. Otherwise use the following tests.

* On $(y,z)$ require that their lowest common ancestor is $v$.
* On $(x,y)$ require that their lowest common ancestor is a strict ancestor of $v$ and that these two split nodes, upper then lower, give color $b$.
* On $(x,z)$ impose no further condition.

The node $v$ is determined by $y$ and $j$ alone. These tests give a triad, and the six assignments of roles and all possible indices cover exactly $g_b$. In fact the assignment and index are unique. Hence there are at most $6\lfloor\log_2m\rfloor\le 6k^3\le2^{k^2}$ triads. For the reference color used in the [pair-label application](Structure.md#4-pair-labels-give-a-different-application), the three labels must all equal one specified label, which needs just one triad.

Thus neither application of the transfer theorem covers this example on any of the indicated large subsets. The coloring itself has all the patterns in the first conclusion. The unrestricted Ramsey bound remains open.

## 6. The local tests cover the example

The same coloring passes the hypotheses of [Theorem 2 on mixed triples](Mixed.md#1-tests-and-the-two-criteria) for $k\ge12288$, when $N$ reaches that theorem's cutoff. This illustrates the effect of changing the scale at which the additive error is measured.

In any set of size $m\ge 2^{4096(k^2+a^2+b^2)}$ choose parts of sizes $\lfloor m/2\rfloor$ and $\lceil m/2\rceil$. Every coordinate set in a required subbox has size at least $m\,2^{-32k^2}/3\ge 2^{60k^2}$. Write $s$ for the smallest of the three sizes. First restrict each coordinate set to $s$ elements. Their union has size between $s$ and $3s$. Apply (1) on the union, incorporating the coordinate restrictions and all pair tests into the three pair indicators. Excluding repeated vertices, the count $M$ of tested triples and the count $J$ of either desired color satisfy

$$
\tfrac12 M-J\le 27\lambda s^3.
$$

Choose the three restrictions independently and uniformly. Every ordered triple in the original subbox has the same probability of retention, even if the coordinate sets overlap. Averaging therefore gives the following bound on the original coordinate sets $A_i$.

$$
M\le 2J+54\lambda |A_1||A_2||A_3|
\le 4J+2^{-16k}|A_1||A_2||A_3|.
$$

Thus both mixed boxes pass in either color, whereas the reference comparisons of Section 5 fail.
