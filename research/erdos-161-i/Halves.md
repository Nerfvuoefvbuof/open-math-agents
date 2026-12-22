# How sparse must the errors be inside the two halves?

This is a written stability result for the complete 14-point case at the [smaller size](Boundary.md). Only the first-price optimizers are needed. It strengthens the earlier [near-half conclusion](Host.md).

## 1. Result

Take the [setup of the complete-group argument](Fibers.md#1-statement), including $K=T/7+c$ with $c$ fixed. Suppose both colors have an optimum whose omitted triples form disjoint complete groups of fourteen covering every position. There are **disjoint sets of vertices** $Z_R,Z_B$, each of size
$$
N/2+O(N/\sqrt T),
$$
leaving only $O(N/T)$ vertices outside their union, such that
$$
\frac{\#\{\text{blue triples in }Z_R\}}{\binom{|Z_R|}3}
+
\frac{\#\{\text{red triples in }Z_B\}}{\binom{|Z_B|}3}
=O(T^{-2}).
\tag{1}
$$
In particular, simultaneous complete groups are impossible on a sequence of hosts where every subset of at least $0.49N$ vertices has both color densities $\omega(T^{-2})$ uniformly.

The order in (1) is significant. The [conditional construction](Boundary.md) has the same order on its two main layers. On one such layer, three distinct tags in a single group have probability $\Theta(T^{-2})$. A repeated tag also has probability $O(T^{-2})$. The proof below does not restrict triples spanning the two sets in (1).

Write $L=N/K$ **in this note**. A block is one of the groups of 14 positions. Let $X$ and $Y$ denote uniform exact survivors in red and blue respectively. We use both joint laws and independent copies. All uses of a single tuple alone refer to its uniform marginal. Constants in the $O$ estimates are uniform over colorings, with the parameters fixed as above.

## 2. Nearly all vertices admit every position of some block

For a red tuple $x$ let $A_i(x)$ be the possible exact replacements at $i$, including $x_i$. Use the same notation for blue. Write
$$
C_J(x)=\bigcap_{i\in J}A_i(x)
$$
for each block $J$. At a fixed state all possible positions for one vertex belong to a single block, by the [twin argument](Capacity.md#3-updating-one-position). Call a position regular if $\rho_i=|A_i|/L$ is in $[1/2,2]$. A block is regular if all its positions are regular. Define $C(x)$ as the union of $C_J(x)$ **only over regular blocks**. A block with a very large fiber can have large volume even if such blocks are few.

For a fixed $x$, let $f_x$ be the probability distribution of a new vertex when a uniformly random position is refreshed uniformly in its fiber. Let $g_y$ be its blue counterpart. Each operation preserves the uniform law. Couple $X,Y$ maximizing their expected number of common vertices. They have at most 14 in common by [the block intersection argument](Fibers.md#6-how-much-the-two-laws-can-overlap). Couple the two refreshes to draw the same vertex with probability $\sum_v\min(f_x(v),g_y(v))$. An agreement adds one common vertex beyond those whose positions are untouched, and the expected number of old common positions chosen across the two colors is at most $28/T$. As the marginals are preserved, maximality gives
$$
\mathbb E\sum_v\min(f_X(v),g_Y(v))\le28/T.
$$

For this pair of states assign each vertex to the color with larger proposal probability, breaking ties consistently. Let $t_i$ be the size of the part of $A_i$ assigned to its own color, divided by $L$. In the next display sum over both colors. By the limit of 14 possible positions per vertex on each side, the [projection estimate](Capacity.md#3-updating-one-position), and the agreement bound respectively,
$$
\sum_i t_i\le14K=2T+O(1),\quad
\mathbb E\sum_i 1/\rho_i\le2T+o(1),\quad
\mathbb E\sum_i(1-t_i/\rho_i)\le28.
$$
Put $D_i=t_i+1/\rho_i-2t_i/\rho_i$. This is nonnegative since
$$
D_i=t_i(1-1/\rho_i)^2+(\rho_i-t_i)/\rho_i^2.
$$
It follows by addition that $\mathbb E\sum_i D_i=O(1)$ and $\mathbb E(14K-\sum_i t_i)=O(1)$.

We record three details of the resulting estimates.

1. There are $O(1)$ irregular positions in expectation, since $D_i+1-t_i/\rho_i\ge1/2$ there by minimizing the affine expression in $0\le t_i\le\rho_i$. The expected sum of $t_i$ on irregular positions is also bounded, using $D_i\ge t_i/2$ for $\rho_i\ge4$.
2. On regular positions $\rho_i-t_i\le4D_i$ and $(\rho_i-1)^2\le 2D_i+4(\rho_i-t_i)$. Thus the expected squared deviations sum to $O(1)$. On either side $\sum_i t_i=T+O(\sqrt T)$ in expected absolute deviation by Cauchy–Schwarz.
3. The expected number of vertices missing even one of the 14 possible positions in their assigned color is at most $L\mathbb E(14K-\sum_i t_i)=O(N/T)$. Blocks with an irregular position account for only $O(N/T)$ further assigned vertices in expectation, by item 1 and the bounded size of their regular fibers. Conversely any vertex of $C(x)$ has $1/N\le f_x(v)\le5/N$ for large $T$, by summing the 14 regular contributions. Thus the expected number of vertices of $C(X)$ assigned to blue is $O(N/T)$ by the agreement bound. The same holds with colors reversed.

Define deterministic functions
$$
p(v)=\Pr(v\in C(X)),\quad q(v)=\Pr(v\in C(Y)),\quad
r_R(v)=\frac NT\Pr(v\in X),\quad r_B(v)=\frac NT\Pr(v\in Y),
$$
where membership in a tuple means membership in its image. The estimates give
$$
\sum_v|p(v)+q(v)-1|=O(N/T),\qquad
\mathbb E\left||C(X)|-N/2\right|=O(N/\sqrt T),
\tag{2}
$$
also for blue. Indeed the assigned sets differ from the corresponding regular unions by $O(N/T)$ vertices in expectation and their sizes differ from $L\sum t_i/14$ on the respective sides by the same order. Also there exists $e\ge0$ with $\sum_v e(v)=O(N/T)$ and
$$
p\le r_R\le5p+e,\qquad q\le r_B\le5q+e.
\tag{3}
$$
For example $r_R=N\mathbb E f_X$ by stationarity. The proposal mass outside $C(X)$ has expectation $O(1/T)$. Indeed proposals on irregular positions have this bound, regular positions give at most $28/(TL)$ probability per vertex, and the proposal mass assigned to the other side has expectation $O(1/T)$.

## 3. How a single change can repair an illegal replacement

At a fixed exact tuple $x$, fix a vertex $v$. Consider pairs of positions $(i,j)$ such that changing slot $i$ to some value, keeping the tuple exact, could turn $v\notin A_j$ into $v\in A_j$. There are at most 28 such pairs.

First, all possible $j$ lie in one block. If two alleged repairs involve distinct blocks, take a pair in the first block avoiding both changed slots and both proposed slots. With $v$ their values would have to give opposite colors in the two repairs. For fixed $j$, changing $j$ itself has no effect on $A_j$. If the failure is a collision with another entry, that slot must be changed. Otherwise some pair off $j$ has the wrong color with $v$ for the prescribed pattern. One of its two slots must be changed. Moreover a vertex already in some $C_J(x)$ cannot gain a new slot. It already has all fourteen possible positions.

For a fixed host subset $U$, set $A_j^U=A_j\cap U$. Use the following symmetric transition weights at slot $i$, with $h$ a fixed positive constant:
$$
D_i^h(x;v)=L^{-1}\mathbf1\{x_i\in U,\ v\in A_i^U(x),\ |A_i^U(x)|\le hL\}.
$$
The total weight is at most $h$. Symmetry under swapping old and new values follows since $A_i$ does not change. Denote the updated state by $X'$. If $\mathbb E|U\setminus C(X)|\le\alpha N$, then
$$
\frac1{T^2}\mathbb E\sum_{i,j}\sum_v D_i^h(X;v)
\frac{|A_j^U(X')\triangle A_j^U(X)|}{L}
=O_h(\alpha/T).
\tag{4}
$$
By symmetry gains and losses have equal total weight under the uniform law. For gains each vertex in $U\setminus C(X)$ has at most 28 possible pairs, each of weight at most $h$. Thus the left side is at most $56h\alpha N/(T^2L)$.

## 4. Vertices often covered by both sides

For each fixed $\eta>0$,
$$
|W|=O_\eta(N/T),\qquad W=\{v:p(v)\ge\eta,\ q(v)\ge\eta\}.
\tag{5}
$$
Put $u=|W|/N$. Suppose along a subsequence $uT\to\infty$. Start with **independent** exact tuples. The expected number of vertices of $W$ in both regular unions is at least $\eta^2uN$.

Use a chain of single-slot moves in each color. Write $H=\lceil C_1uT\rceil+1$. Give each legal pair $(i,v)$ of a position and an exact replacement probability $1/(C uTL)$ if all of the following hold.

* $|A_i|\le2L$.
* At least one of the old and new entries lies in $W$.
* The numbers of entries in $W$ before and after the move are both at most $H$.

Use any remaining probability to hold. The probabilities are symmetric and give a stationary uniform marginal. Their sum is at most one for large fixed $C$ depending on $C_1$, since there are at most $2LH+14|W|$ eligible pairs when the old occupancy is at most $H$. The conditional probability of updating any given slot is at most $2/(CuT)$. By (3) the expected occupancy of $W$ is at most $5uT+O(1)$. Choose $C_1$ large enough that the probability of exceeding $H-1$ in either color is less than $\eta^2/8$ in total.

Couple the chains to agree on proposed vertices with the maximum possible probability among active moves, keeping the stated transition law on each side conditional on the paired state. Over any fixed number of steps, the expected number of originally common vertices of $W$ lost from either regular union is $O(N/T)$, with constant depending on the number of steps. Indeed, in one step the expected sum over $j$ of gains in $A_j\cap W$ is at most $28|W|\cdot2/(CuT)$ by the repair count. By stationarity the losses have the same bound. Compare the initial and final regular blocks. Each initially regular block ending irregular loses at most $2L$ original vertices, and only $O(1)$ blocks are irregular in expectation at the end. All other losses are covered by the intervening changes of the individual fibers.

Thus at each of any fixed number of steps we still have at least $\eta^2uN/2$ expected vertices of $W$ in both regular unions on states with both occupancies at most $H-1$, for large $T$. Each such vertex admits fourteen active proposals on each side. This gives a positive constant lower bound on the expected agreement probability, independent of the fixed number of steps once $T$ is sufficiently large. The expected loss of old common tuple entries is at most $28\cdot2/(CuT)=o(1)$ per step. Taking sufficiently many fixed steps contradicts the cap of 14 on common entries. This proves (5).

## 5. Weighted count of wrong triples

We need a bound on vertices that belong to one side only *occasionally*. First we prove a counting estimate. Work in red and assume that $1/T\le\alpha\le 2$ and
$$
\mathbb E|U\setminus C(X)|=O(\alpha N),\qquad
\mathbb E|\{i:X_i\notin U\}|=O(\alpha T).
$$
For any $V\subseteq U$, let $Z(X)$ consist of the vertices in $V\cap C(X)$ whose block has at least three positions with $X_i\in U$. Then
$$
\mathbb E|V\setminus Z(X)|=O(\alpha N).
\tag{6}
$$
Indeed a regular block contributes at most $2L$ vertices and there are only $O(\alpha T)$ discarded regular blocks in expectation.

Let $a(v)\in[0,1]$ vanish off $V$, with $\sum_v a(v)\le bN$, $1/T\le b\le 2$. Fix a constant $C_2$ and restrict the initial states to the event $P=\{\sum_i a(X_i)\le C_2 bT\}$. Count ordered distinct triples. Then
$$
\frac1{N^3}\mathbb E\left[\mathbf1_P
\sum_{\substack{v,w,z\in Z(X)\\\text{blue triple}}}
\min(a(v),a(w),a(z))\right]=O_{C_2}(\alpha b/T).
\tag{7}
$$

Assign each such triple to distinct eligible slots $i,j,k$ in its respective blocks. This is possible even when all three are in the same block. To upper bound the count sum instead over every distinct $i,j,k$ and three proposals with weights $D_i^2(X;v)D_j^2(X;w)D_k^2(X;z)$, all taken at the initial state. Each counted triple receives weight at least $1/L^3$. We may therefore use the average over slot choices with denominator $T^3$ and multiply by $(TL/N)^3=O(1)$.

Make the proposals sequentially to check their legality. We use the bound, uniform in the state,
$$
\frac1T\sum_{k,z}D_k^2(X;z)a(z)\le\frac{14}{TL}\sum_z a(z)=O(b).
\tag{8}
$$

* After the first move, losing the proposed value at $j$ or at $k$ has average weight $O(\alpha/T)$ by (4), since the weight of lost proposals at a slot is bounded by the size of the lost set divided by $L$. In either case the unused proposal contributes a further $O(b)$ by bounding the minimum by its weight $a$ and using (8). The case $|A_j^U(X')|>4L$ is charged identically. For a nonzero initial proposal at $j$ its restricted fiber then gained more than $2L$, which covers the entire initial proposal mass.
* The remaining second moves are dominated by $D_j^4(X';w)$, because $X'_j=X_j\in U$. If the third value is lost from $X'$ to $X''$, use the factor $a(v)$ from the first move. Reverse that move under the uniform measure by symmetry. Now $v=X'_i$. **Keep the initial restriction $P$** until using $\sum_i a(X'_i)\le C_2 bT+1$. Summing over the reverse proposal and averaging over $i$ therefore contributes at most $2(C_2b+1/T)=O_{C_2}(b)$. The remaining average over $X',j,k$ is bounded by (4) with $h=4$. This gives $O_{C_2}(b\alpha/T)$.
* After three legal moves the resulting tuple is exact, so the three values are red unless their slots are in one block. This last case costs $O(b/T^2)$. Apply (8) to the first proposal and use that both remaining indices must lie in its block, with at most fourteen choices each and bounded proposal masses.

These cover the weighted count and establish (7).

## 6. A lower bound from blue tuples

For a deterministic set $Z$, write $\beta=N^{-1}\sum_{v\in Z}r_B(v)$ and $t=\beta T$. When $t$ is sufficiently large,
$$
\frac1{N^3}\sum_{\substack{v,w,z\in Z\\\text{blue triple}}}
\min(r_B(v),r_B(w),r_B(z))\ \ge\ c_3\beta^3
\tag{9}
$$
for a fixed $c_3>0$.

Put $m=|Y\cap Z|$, so $\mathbb E m=t$. Bias the law of the blue tuple by the factor $m/t$. For $m\ge3$ draw three distinct slots uniformly without replacement among its entries in $Z$. Stop early if necessary. The first vertex has law $r_B(v)/(\beta N)$ on $Z$. Under the biased law the probability of $m<4$ is at most $3/t$. Except with probability $O(1/t)$ the drawn triple exists and is blue. Indeed for $m\ge4$ the proportion of wrong triples inside those slots is at most $26m/\binom m3=O(1/m^2)$. By exchangeability the first vertex has smallest $r_B$ among the three, including ties, on at least one third of the successful blue draws.

We bound the next two conditional probabilities, retaining a positive probability of these blue draws with the least density first. A history includes the labels of positions as well as their vertices. After $j=1,2$ observed draws the posterior weight on a tuple with those observations, relative to its original law, is proportional to
$$
m/(m)_j,\qquad (m)_j=m(m-1)\cdots(m-j+1).
$$
Here the candidates are restricted to tuples consistent with the specified labels and values. Call the next transition good if $m\ge4$ and the next slot is regular. The total probability of an attempted transition failing these conditions is $O(1/t)$. Indeed the expected number of irregular slots before biasing is $O(1)$, and sampling one of them among $m$ candidates cancels the factor $m$ from the bias.

For each vertex $v$, the conditional probability of drawing it next **and** having a good transition is at most
$$
\frac{C_4}{L}\,\mathbb E[1/m\mid\text{history}].
\tag{10}
$$
To see this, sum over unobserved slots $i$. For one such slot condition on all its other entries. On a fiber allowing a good outcome the possible counts $m$ differ by at most one and are at least three. The displayed posterior weights therefore differ by at most a constant factor. The conditional probability of $Y_i=v$ is bounded by a constant times $\mathbf1_{\{v\in A_i\}}/L$ for a regular slot. Its probability of next selection is at most a constant times $1/m$ on good outcomes. Across that fiber $1/m$ varies by a bounded factor, and $A_i$ is fixed. Average back and use that $v$ belongs to at most 14 fibers at any state. This gives (10).

At each stage discard histories where the conditional expectation in (10) exceeds $100/t$. This costs at most $1/100$ per stage since $\mathbb E[1/m]\le1/t$ under the biased law, with the event of reaching the history included. Also discard the labeled next outcomes for which the posterior probability of a good transition is below $1/2$. Their total probability is $O(1/t)$, at most twice the bad probability. On retained outcomes the full transition probability is bounded by twice its good contribution. These restrictions use only observed histories. Summing the retained labeled transition probabilities over indices at a fixed vertex gives at most $O(1/(Lt))=O(1/(\beta N))$ at each of the last two stages.

A positive probability remains on blue triples with the first density least. Each such ordered triple $(v,w,z)$ has retained probability at most $O(r_B(v)/(\beta N)^3)$ by successive conditioning, summing over all allowed labels. This proves (9).

## 7. Making the regions deterministic

Take $U=\{v:p(v)\ge q(v)\}$ and set
$$
\alpha=\frac1T+\frac1N\left(\sum_{v\in U}q(v)+\sum_{v\notin U}p(v)\right).
$$
By (2)–(3), $\mathbb E|U\triangle C(X)|=O(\alpha N)$ and the expected number of red entries outside $U$ is $O(\alpha T)$. The same statement holds for blue with $U^c$.

We prove $\alpha=O(1/T)$. Suppose along a subsequence $\alpha T\to\infty$. Exchange the two labeled regions if necessary so that $\sum_U q$ is the larger contribution. The proof only needs $p\ge q$ on $U$ and $p\le q$ off it, so ties do not matter. Fix a small constant $\eta>0$, to be specified. Let
$$
V=\{v\in U:r_B(v)\le\eta\},\qquad a(v)=r_B(v)\mathbf1_V(v).
$$
By (3) and (5), the excluded part of $U$ has $r_B$-mass $O_\eta(N/T)$. Indeed there either $e>\eta/2$ or $p\ge q>\eta/10$, and $r_B\le5+e$. Hence for large $T$
$$
\alpha N/3\le\sum_v a(v)\le 6\alpha N.
$$
The upper estimate uses $\sum e=O(N/T)=o(\alpha N)$. Also $\alpha=o(1)$ by (5), since $\min(p,q)\le1$ and every fixed positive level has vanishing relative size.

Apply Section 5 with $b=6\alpha$ and this $V$. The expected lost $a$-mass in passing from $V$ to $Z(X)$ is at most $O(\eta\alpha N)$ by (6), with a constant independent of $\eta$. Choose $\eta$ small enough that with probability at least $3/4$ the remaining mass is at least $\alpha N/6$. Also
$$
\mathbb E\sum_i a(X_i)=\frac TN\sum_v r_R(v)a(v)=O(\alpha T)
$$
by (3). Thus for a fixed sufficiently large $C_2$ the restriction $P$ has probability at least $3/4$. By (7), we can now select a single $x$ with both properties and weighted blue density $O(\alpha^2/T)$ on $Z(x)$, normalized by $N^3$. The set $Z(x)$ is deterministic for purposes of (9), and $a=r_B$ there. Since $\beta\ge\alpha/6$, (9) implies $\alpha^3=O(\alpha^2/T)$, contrary to the subsequence assumption.

We conclude that $\alpha=O(1/T)$. The deterministic sets $U,U^c$ have sizes $N/2+O(N/\sqrt T)$ by (2). Repeat (6)–(7) in red with $V=U$, $a=\mathbf1_U$, $b=1$, $C_2=1$. The initial event is automatic. The expected loss of vertices is $O(N/T)$ and the expected number of blue triples in the retained set is $O(N^3/T^2)$. By Markov's inequality we can keep both estimates within constant factors at once. Do the same in blue inside $U^c$. The resulting two sets are disjoint and satisfy (1).

## 8. Locating the minority triples

The same proof detects the complete groups within the large sets. Each $Z_R,Z_B$ in (1) can be partitioned into $T/14$ parts, allowing empty parts. For the red set, each part has size at most $2L$, and
$$
\sum_J \#\{\text{red triples within part }J\}=O(N^3/T^3).
\tag{11}
$$
For the blue set exchange the colors. This locates a positive fraction of the rare triples, without assuming anything about triples spanning the two large sets.

Indeed, in the final unweighted use of Section 5 partition $Z(X)$ by its contributing blocks $J$. In one block all triples of distinct vertices admitting the three successive legal moves must be blue. To bound the red exceptions, run the calculation of (7) with all three slots in that block. The last same-block error term is now absent. For loss at either of the two other slots after the first move, or for an oversized second fiber, the unused slot has at most fourteen choices in the block of the first slot. This replaces the factor $O(b)$ from (8) by $O(1/T)$. For loss at the last move reverse the first move as in Section 5. Its index is restricted to the block of the second slot, again costing $O(1/T)$ including the reverse proposal mass. In both cases (4) gives the other factor $O(1/T^2)$. Hence the expected sum in (11) is $O(N^3/T^3)$. Choose states giving this estimate, (1) and the size estimate simultaneously by Markov's inequality.

In particular, **every** $W\subseteq Z_R$ of size at least $\delta N$, for any fixed $\delta>0$, has blue density at least
$$
\frac{196-o(1)}{T^2}.
$$
Write $n_J$ for its sizes in the parts. By convexity $\sum_J n_J^3\ge |W|^3/(T/14)^2$. Pass from ordered triples with repetition to distinct ones at cost $O(N^2)$, then use (11). Both errors are $o(N^3/T^2)$. Exchanging colors proves the companion result inside $Z_B$. Thus on these sets the order $T^{-2}$ is forced from both sides.

A second consequence is an exclusion for vertex-transitive hosts. If the group of color-preserving permutations acts transitively on vertices, both $p$ and $q$ of Section 2 are constant since the exact laws, fibers and regularity are preserved. By (2) they both tend to $1/2$, contradicting (5) with $\eta=1/3$. More generally (3) and Section 7 give $\sum_{U^c}r_R+\sum_U r_B=O(N/T)$, so the distributions of a uniformly chosen entry of each exact tuple must be nearly disjoint.

This is a written proof. It uses the [formalized projection inequality](Erdos161Bands.lean) and the [coupling method](Capacity.md). The stability argument itself has not been verified in Lean.
