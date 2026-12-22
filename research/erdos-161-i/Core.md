# One graph supporting both colors at every edge

**Written partial result for ErdÅ‘s 161(i).** This note combines the [link theorem](Pivots.md) with the [tests on pairs](Sweeps.md). We find one graph in which every edge has both red and blue witnesses. All three edges of every tested triple remain in that graph. The graph exists under the hypothesis of a counterexample to the desired Ramsey bound. [Section 4](#4-direct-implication-from-large-sums-in-both-colors) gives the same conclusion directly from large sums in both colors, even allowing some monochromatic sets. Section 5 explains the remaining gap.

## 1. Statement

Suppose $k\ge3$ and a red-blue coloring on $n\ge2^{52k^2}$ vertices has no monochromatic $k$-set. Put

$$
t=2k,\quad r=\lfloor k/\log_2 k\rfloor,\quad
\gamma=2^{-110k^3},\quad B=2^{10},\quad R=2^{128k^2},\quad
\delta=(4R^3)^{-1}.
$$

Use [the tests defined here](Sweeps.md#1-the-tests-and-the-result) with an auxiliary graph $H$ and at most $t-3$ anchors. Thus $L$ counts the ordered triples passing the graph and link conditions, $J$ counts those of the target color, and $U$ drops just the link conditions on pairs of entries.

For an unordered pair $p$ let $L_p$ and $J_p$ count the corresponding triples containing that pair, over all positions and orders. Call $p$ a support edge of the test if $L_p>0$. We require

$$
L\ge\delta n^3/2,\qquad J\le L/128,\qquad U\le8 B^{3t}L,\tag{1}
$$

and, **at every support edge**,

$$
L_p\ge\delta n/8,\qquad J_p\le L_p/16. \tag{2}
$$

**Theorem.** There is a graph $G$ on the vertices of the coloring with at least $\gamma n^t/2$ ordered $t$-cliques. For every edge $xy$ of $G$ all three statements hold.

* At least $\gamma n^{t-2}/2$ ordered $t$-cliques in $G$ contain $xy$.
* For each target color there is a test satisfying (1)â€“(2) whose support contains $xy$ and is entirely inside $G$. Thus at least $15/16$ of its tested completions there have the opposite color. This is a fraction of ordered triples. There are at least $\delta n/48$ distinct completing vertices in total, since each gives at most six orders. The auxiliary edges to anchors need not be in $G$.
* In the link at $x$ restricted to its neighbors in $G$, the vertex $y$ lies in both a red $r$-clique and a blue $r$-clique. The same holds with $x,y$ interchanged.

The two link cliques concern triples through the center. The triples on the other vertices are unrestricted. For an optional simultaneous application, first use [the common subset theorem](Pivots.md#1-what-holds-on-the-common-set) with $D=64k^2$ on $2^{74k^2}$ or more vertices. It gives a set of size at least $2^{52k^2}$ where every link contains both colors of clique on every subset of the indicated size. Apply the result above inside that set.

## 2. Obtaining a test with no weak support edges

Any graph $H$ containing at least $\gamma n^t$ ordered $t$-cliques admits a test of either prescribed target color satisfying (1)â€“(2), with support in $H$.

Indeed repeat [the test extraction](Sweeps.md#2-a-test-inside-any-graph-with-many-cliques) with the present $R,\gamma$. Its initial score is at least $2^{(256-40/3-110)k^3}n^t>R^k n^t$. The three expectation bounds are unchanged in form, giving an initial test with

$$
L_0\ge\delta n^3,\qquad U_0\le4 B^{3t}L_0,\qquad J_0\le L_0/256.
$$

As long as a support edge violates (2), delete that unordered pair from the test graph. This deletes all current passing triples containing it. A support edge has two nonanchor endpoints, so no anchor requirement changes. Deletions for insufficient $L_p$ lose at most $n^2\delta n/8\le L_0/8$ triples in total. For the others the lost count is at most $16$ times the number of newly lost target triples, so the total loss of this type is at most $16J_0$. We retain at least $L_0/2$, while $U$ and $J$ can only decrease. This gives (1)â€“(2).

## 3. Removing pairs and counting cliques

Start with the complete graph. Repeatedly remove one edge failing a requirement of the theorem in the current graph. For each deletion choose just one reason and keep its record.

1. For a missing test, put the edge in $E_1$ or $E_2$ according to the target color.
2. For an insufficient count of ordered $t$-cliques through the edge, put it in $E_3$.
3. For a missing link clique through $y$ at $x$, direct the edge from $x$ to $y$ and record the missing color.

At termination write $G$ for the remaining graph. Each of $E_1,E_2$ contains fewer than $\gamma n^t$ ordered $t$-cliques. Otherwise Section 2 would give a test supported there. Just before its first support edge was removed, its entire support was present. This contradicts the recorded reason for removing that edge. Here it is essential that (2) holds on every support edge and that we only require the support to be present.

Suppose $G$ has fewer than $\gamma n^t/2$ ordered $t$-cliques. Then $E_3\cup G$ has fewer than $\gamma n^t$. Count a clique using an edge of $E_3$ at the first deletion of such an edge. At each deletion fewer than $\gamma n^{t-2}/2$ such cliques are lost, with fewer than $n^2$ deletions.

For any fixed vertex $x$ and recorded color $b$, the out-neighbors recorded with $b$ contain no $r$-clique of that color in the link at $x$. Otherwise consider the first removal of a spoke from $x$ to this clique. Every spoke to the clique was still present. This contradicts its record.

We now have three pair classes, each containing fewer than $\gamma n^t$ ordered $t$-cliques, and a remaining class of directed pairs with the preceding link property. We prove this impossible.

### Simultaneous descent in the three classes

Run the [pivot procedure](Pivots.md#2-proof-by-successive-choices-of-vertices) with $D=8$ and $Q=32k$. Begin with all vertices as the candidate set $V$. For each of the three classes $E_1,E_2,E_3\cup G$, also keep a separate ordered list, initially empty, and the count of ordered $t$-cliques of that class starting with this list. The count is on the original vertex set. All candidates are joined in that class to every vertex of its list.

Whenever a class has at least $|V|^2/16$ unordered pairs inside $V$, at least $|V|/16$ vertices there have degree at least $|V|/16$ in it. Otherwise the degree sum would be less than $|V|^2/8$. Among those vertices append one minimizing the new count for this class. This reduces the count by a factor of at least $|V|/16$ in the sense that the new count is at most $16/|V|$ times the previous count. Indeed the possible next vertices partition the ordered completions. Keep its neighbors in this class inside $V$ as the next candidate set. This step preserves all earlier requirements on candidates.

If no class is that dense and $|V|\ge8$, more than $|V|^2/4$ directed edges remain inside $V$ because $\binom{|V|}2-3|V|^2/16\ge|V|^2/4$. Some vertex $x$ has at least $|V|/8$ out-neighbors in one recorded color. Use $x$ and this set in the pivot procedure, taking the opposite color as preferred. The link property proved above supplies the required absence of an $r$-clique. The procedure either spends a unit of an earlier clique number or accepts $x$ as a pivot.

Until some class list reaches $t$ entries or the sequence reaches $2k$ pivots, at most $2kr+3t$ moves can occur. Indeed the pivot budget starts at $2kr$ and drops at each pivot step, while a class step only restricts its candidate set and cannot raise the budget. Each move retains at least a $1/Q$ fraction, and for $k\ge3$

$$
(2kr+3t)\log_2 Q
=2k(r+3)(5+\log_2 k)\le48k^2.
$$

It follows that $|V|\ge n2^{-48k^2}\ge8$ throughout. A list reaching length $t$ would give a $t$-clique while its count is bounded above by

$$
\gamma n^t (16\cdot 2^{48k^2}/n)^t
=2^{-14k^3+8k}<1.
$$

Hence the sequence reaches $2k$ pivots, giving a monochromatic $k$-set. The contradiction proves the required count for $G$. All per-edge assertions follow from the stopping rule.

## 4. Direct implication from large sums in both colors

The hypothesis of no monochromatic $k$-set can be relaxed. Write $p_b$ for the fraction of all $k$-sets monochromatic in color $b$. Under the same size condition $n\ge2^{52k^2}$, the theorem still holds if

$$
p_{\rm red},p_{\rm blue}\le 2^{-128k^3}. \tag{3}
$$

**Relation to the endpoint.** In the [scale criterion](Local.md#4-an-equivalent-bound-across-scales) take the number of positions there to be $k$ even, and $a\ge2048$. Here the auxiliary graphs of Sections 1–3 still use $t=2k$. If the sum exceeds $ak^3/8$ in each color, then (3) holds. Indeed, for a color with $p_b>0$, taking every position and every constraint shows that the cost at every scale is at most $\log_2(1/p_b)$. Telescoping the right inequality of (5) in the scale criterion gives

$$
\sum_s s q_s\le 2\log_2(1/p_b).
$$

Thus the graph must exist on the original vertex set in any such failure of the criterion.

**Proof under (3).** Only two parts of the proof used the absence of a monochromatic $k$-set.

First, in Section 2 the maximum score exceeds $R^k n^t$, so more than $k$ active positions are present. If every triple there were required, fix any $k$ active positions. The number of ways to fill them is at most $p_b n^k$, as their values are distinct. Even allowing the remaining entries to be arbitrary, the score is at most $R^{2k}p_b n^t\le R^k n^t$. Hence an omitted triple still exists.

Second, in Section 3 randomize the vertex choices at pivot steps. If no class is dense, there are at least $|V|/8$ vertices with at least $|V|/16$ outgoing neighbors in a single recorded color. Otherwise fewer than $|V|/8$ vertices could contribute up to $|V|$ outgoing edges each, with every other vertex contributing fewer than $|V|/8$ in total. This contradicts the count of directed edges. Choose uniformly among eligible vertices and use $D=16$, $Q=64k$ in the pivot procedure. A choice is made even if we subsequently restrict to an old neighborhood and discard the chosen vertex. The same budget and size estimates continue to hold, since for $k\ge3$

$$
(2kr+3t)\log_2(64k)\le 48k^2.
$$

If the claimed graph count fails, every possible run therefore reaches $2k$ pivots. Its total number of moves is at most $M=2kr+3t\le8k^2$. Specify $k$ move indices in increasing order and $k$ distinct prescribed vertices in order. The probability that these moves accept exactly these respective pivots is at most $(8\cdot2^{48k^2}/n)^k$. This follows by conditioning on the past at each specified move. If the move is a class step or is never reached, the required event fails.

There are at most $2^M$ choices of indices and at most $2\cdot2^{-128k^3}n^k$ ordered monochromatic $k$-tuples. By a union bound, the probability that some $k$ accepted pivots form a monochromatic set is at most

$$
2^{8k^2+1-128k^3+48k^3+3k}<1.
$$

But every run reaching $2k$ pivots has such a set. This contradiction proves the theorem under (3).

**Sampling consequence.** Even without the randomized pivot argument, when $a\ge2368$ and $n\ge 2^{74k^2}$, the large sums force both conclusions on almost every $2^{74k^2}$-subset. The expected number of monochromatic $k$-sets in such a sample is at most $2^{1-74k^3}$, since $p_b\le2^{-148k^3}$. Outside that exceptional probability, the common subset theorem and the graph theorem apply together as in Section 1.

## 5. The remaining gap

At any edge, the two target tests can concentrate on different sets of third vertices. The link cliques also need not use a common supply of vertices. The [construction across scales](Scales.md#6-what-the-same-coloring-can-also-do) admits a graph satisfying all three conclusions while the coloring itself contains many monochromatic sets. An argument from the three conclusions alone cannot give a contradiction. No general estimate proving or refuting [the weighted bound](Local.md#4-an-equivalent-bound-across-scales) follows here.
