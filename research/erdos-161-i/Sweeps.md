# Opposite biases on the same pairs

**Partial result for Erdős 161(i).** Suppose the triples of an $n$-element set $V$ are colored red and blue with no monochromatic $k$-set, where $k\ge3$. We find a graph containing many $2k$-cliques in which **every pair** has two large sets of completions with opposite biases. The tests defining these sets come from a fixed family of intersections of links and graph conditions. We also find four fixed tests in which one test shares many good pairs on each of its three axes with a test of the opposite bias.

This is a written argument using the maximization method of [the local obstruction theorem](Local.md). The two completion sets at a pair can differ. A separate construction in Section 5 puts the two biases in a single replacement experiment with a common central vertex.

## 1. The tests and the result

Write $c$ for the coloring. Set

$$
t=2k,\qquad B=2^{10},\qquad R=2^{24k^2},\qquad
\delta=(4R^3)^{-1}=2^{-72k^2-2}.
$$

A test has a target color $b$, a simple graph $H$ on $V$, and a clique $A$ of at most $t-3$ anchors in $H$. For an ordered triple $(u_1,u_2,u_3)$ impose the following conditions.

1. The entries form a triangle of $H$ and are adjacent in $H$ to every anchor.
2. For each $i$, require $c(\{u_i,a,a'\})=b$ for a specified set of pairs $\{a,a'\}$ from $A$.
3. For each $i<j$, require $c(\{u_i,u_j,a\})=b$ for a specified set of anchors $a$ from $A$.

The sets in the last two conditions may be empty and are fixed for the test. Let $U$ count triples passing conditions 1 and 2, $L$ count those passing all three, and $J$ count the latter triples of color $b$. Call a test **large and biased** if

$$
L\ge\delta n^3,\qquad U\le 4B^{3t}L,\qquad J\le L/256. \tag{1}
$$

On an axis $ij$ with $i<j$, an ordered pair is **good** if fixing it at these two positions leaves at least $\delta n/8$ completions passing the test and at most $1/16$ of these have color $b$.

**Two sweeps.** Suppose $n\ge3^{6k}$. There is a graph $G$ with at least $2^{-20k^2}n^{2k}$ ordered $2k$-cliques. Each edge, in a suitable order for each test, is good on axis $12$ of a red-target test and a blue-target test satisfying (1). At most $2/\delta$ tests of each target color suffice for the entire graph.

**Four fixed tests.** Under the same hypotheses there is one blue-target test $Q$ and three red-target tests $P_{12},P_{13},P_{23}$, all satisfying (1), with at least

$$
\frac{\delta^4}{256}n^3
$$

ordered red triples passing $Q$ for which every pair $ij$ is good both on axis $ij$ of $Q$ and on axis $12$ of $P_{ij}$, with a fixed choice of orientation for each $ij$. In particular each shared projection contains at least $\delta^4 n^2/256$ pairs. The three red-target tests need not be distinct. All fractions in (1) and in the definition of good refer to the original tests, before selecting the common triples.

## 2. A test inside any graph with many cliques

Let $H$ have at least $2^{-9k^3}n^t$ ordered $t$-cliques. Fix either target color $b$. For $S\subseteq[t]$ and $F\subseteq\binom S3$, let $Z(S,F)$ count maps $[t]\to V$ sending all pairs in $S$ to edges of $H$ and all triples in $F$ to triples of color $b$. Entries outside $S$ are free. Maximize

$$
R^{|S|}B^{-m}Z(S,F),\qquad m=\binom{|S|}3-|F|.
$$

At $S=[t]$, $F=\varnothing$, the score is at least

$$
2^{(48-40/3-9)k^3}n^t>R^k n^t,
$$

since $\binom{2k}3\le4k^3/3$. Thus $|S|>k$ and some $e\in\binom S3$ is omitted from $F$. Otherwise any surviving map gives a $k$-clique of color $b$.

Fix the entries outside $e$ in a surviving map. The images of $S\setminus e$ are the anchors. The constraints meeting $e$ in one or two positions give exactly conditions 2 and 3 of a test on $H$. For a uniformly random surviving map, the following bounds hold.

$$
\mathbb E[J/L]\le B^{-1},\qquad
\mathbb E[U/L]\le B^{3t},\qquad
\mathbb E[n^3/L]\le R^3.
$$

Indeed, group the maps by their outside entries. Each group contributes $L$ maps. Adding $e$ to $F$ reduces the total to at most $Z(S,F)/B$ by maximality. Deleting the at most $3(t-3)$ constraints meeting $e$ twice increases the total by a factor of at most $B^{3t}$. Removing the positions of $e$ from $S$ and discarding all incident constraints increases the total by a factor of at most $R^3$, because the number of omissions cannot increase. In this last count all $n^3$ replacements are allowed for each original group. The relaxed counts can include additional outside choices, which only helps the bounds.

By Markov's inequality there is a group with all three ratios at most four times their respective bounds. This proves (1).

## 3. Sweeping out good pairs

On any one axis of a test satisfying (1), pairs with too few completions account for at most $\delta n^3/8\le L/8$ passing triples. Pairs with excessive target fraction account for at most $16J\le L/16$. Thus at most $3L/16$ passing triples fail goodness on a given axis.

Start with any graph and choose a target color. While a test satisfying (1) exists on the current graph, record it and delete every edge good on axis $12$ in either orientation. Store a witnessing orientation for each deleted edge. At least $L/2$ triples use good ordered pairs on this axis, with at most $n$ triples per ordered pair. Hence each step deletes at least $\delta n^2/4$ edges and there are at most $2/\delta$ steps. By Section 2 the residual graph has fewer than $2^{-9k^3}n^t$ ordered $t$-cliques.

First sweep the complete graph with red target. Then sweep the graph of edges deleted in the first sweep with blue target. Let $G$ consist of the edges deleted in the second sweep. Its edges have the asserted certificates. The two residual graphs and $G$ partition all pairs.

To count cliques, more generally let $r\ge 2$ and $s=r^{rt}$. Every $r$-coloring of the pairs of an $s$-set has a monochromatic $t$-clique. Successively choose a vertex and retain its largest single-color neighborhood among the remaining vertices. After $j$ choices at least $s/r^j-\sum_{i=1}^j r^{-i}$ vertices remain, enough for $r(t-1)+1$ choices, of which $t$ have the same retained color. Counting all $s$-subsets for $n\ge s$, one class has at least

$$
\frac{(n)_t}{r\binom{s}{t}}
$$

ordered $t$-cliques, where $(n)_t=n(n-1)\cdots(n-t+1)$. We have $(n)_t\ge n^t/2$ by the union bound on repeated entries. For $r=3$ the count is at least $n^t/(6\cdot3^{12k^2})\ge 2^{-20k^2}n^t$, using $3^5<2^8$ and $k\ge3$. This exceeds $2^{-9k^3}n^t$, so only $G$ can be this class.

The same argument permits $r-1$ successive sweeps with any prescribed target colors if $2\le r\le k$, $r\log_2 r\le2k$ and $n\ge r^{2kr}$. Each sweep starts on the edges deleted by the previous one. There are $r-1$ residual graphs and the final deleted graph. Since $s\le2^{4k^2}$ and $2r\le2^{k^3}$, the final graph has at least $2^{-9k^3}n^t$ ordered $t$-cliques. Every edge of that graph has a certificate at every stage.

## 4. Keeping the tests fixed

Choose any recorded test $Q$ of the second sweep. At least

$$
\left(1-3\cdot\frac3{16}-\frac1{256}\right)L>L/4
$$

of its passing triples are red and good on all axes. Every pair of each such triple was deleted in the first sweep. On each axis record the earlier test and the stored orientation relative to the axis. There are at most $(4/\delta)^3$ lists of these data. A single list therefore works for at least $\delta^4 n^3/256$ triples, as required. For just one shared axis the same argument gives at least $\delta^2 n^2/16$ common good pairs.

## 5. Two biases in one replacement experiment

Here we use only $n\ge8k$. Let $d=4k$ and use a $d$ by $d$ grid of positions. Take all maps into $V$ injective within each row and within each column. Such maps exist, for example by assigning the sum of the two indices modulo $d$. Row triples have red target and column triples blue target. Choose a family $F$ of these constraints maximizing $B^{|F|}Z(F)$, where $Z(F)$ counts maps satisfying $F$.

In each row take a maximal matching of omitted triples. It covers more than $d-k$ positions, since otherwise the uncovered positions would give a red $k$-clique. Do the same in each column. More than $d^2/2$ positions are covered by both matchings. Each such center specifies a cross $K=e\cup f$ of five positions, where $e$ is the matched row triple and $f$ the matched column triple.

Fix one cross and the entries outside it in a surviving map. In the following counts always retain row and column injectivity. Let $V_K$ count all replacements on the cross, $U_K$ those satisfying the constraints meeting it at most once, $L_K$ those satisfying all of $F$, and $J_K$ those counted by $L_K$ satisfying at least one of $e,f$. We have $V_K\ge(n-2d+2)^5$ by assigning the five entries in sequence.

For a uniformly chosen survivor, with probability at least $3/4$ both original triples miss their targets and

$$
J_K\le(32/B)L_K,\qquad
U_K\le16 B^{6(d-3)}L_K,\qquad
V_K\le16 B^{10\binom{d-1}2}L_K. \tag{2}
$$

Indeed, each omitted constraint holds with probability at most $1/B$ by maximality. No member of $F$ lies entirely in $K$, since the only candidates are $e$ and $f$. At most $6(d-3)$ constraints meet $K$ twice, by choosing a pair of $e$ or $f$ and one outside entry. At most $10\binom{d-1}2$ constraints meet $K$ at all. The same grouping and deletion argument as in Section 2 gives expected ratios bounded by $2/B$, $B^{6(d-3)}$ and $B^{10\binom{d-1}2}$, respectively. The total exceptional probability is at most $2/B+3/16<1/4$.

Consequently at least half the surviving maps have more than $d^2/4$ centers with these properties. In each such map we can select more than $d/72=k/18$ crosses sharing no rows or columns between crosses. Each greedy selection rules out at most $18d$ centers. Indeed, for one specified row and any column, at most the three centers in the matched column triple meeting that row can have a cross touching it. A center in that row is itself covered by its column matching. Thus each row rules out at most $3d$ centers, and each column likewise. A cross uses three rows and three columns. No constraint or injectivity condition touches two selected crosses, so after fixing everything else, the allowed replacements form the product of their individual families.

Within a cross satisfying (2), fix the central value $v$ and write $L_v,J_v$ for the corresponding counts. The row and column arms now vary independently since no condition joins a row leaf to a column leaf. Values with $L_v<L_K/(4n)$ or $J_v>(128/B)L_v$ account for at most half of $L_K$ in total. Hence at least $L_K/(2n^4)$ central values allow at least $L_K/(4n^3)$ ordered pairs on **each** arm, with at least $7/8$ of the row pairs giving blue triples through $v$ and at least $7/8$ of the column pairs giving red triples through $v$. This supplies a common center and a joint replacement law. The two arms still have different allowed pairs.
