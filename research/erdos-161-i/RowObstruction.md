# An obstruction that survives changes of the covering graph

In [the crossing theorem](Crossing.md#1-the-theorem), could we obtain small red moments just by choosing another sparse cover and rebuilding the rows? This example shows that **the local tests alone do not guarantee that strategy works**, even when all red lists are short. It has large blue cliques, so it leaves open a proof using the absence of such cliques.

## 1. Statement

Take $t=2a$ with $a\to\infty$, $L=2^{t^2}$ and $n=aL$. There is a sequence of colorings with all fourteen [local blue lower bounds](Cover.md#1-statements-and-quantifiers), admitting a cover of density below $2/t$. Every pair has red degree at most $2L$. Each coloring has a blue clique of size $L$.

For **every fixed** $D\ge1$ the following holds for all sufficiently large $a$.

* Take any subset $U$ of $n_0\ge n/2$ points and **any** graph $G$ covering the induced red triples there, of maximum degree at most $DL$. Put $s=n_0/t$, so $L/4\le s\le L/2$.
* Take any disjoint rows in $U$ covering at least $n/4$ vertices, with common size $(\log n)^3\le H\le n/t^2$, satisfying the profile bound (1) in [Crossing](Crossing.md#1-the-theorem) for sufficiently small fixed $\eta=\eta(D)>0$. This range includes the polynomial number of rows produced by that construction.
* Form the forced lists and weights for these rows and this graph.

Then $\sum_e |R_e|\le nHL$, but for $B\ge512$ the left sides of (3), (4), (5) in [Crossing](Crossing.md#1-the-theorem) are respectively
$$
\Omega_D(nHL),\qquad \Omega_D(nL^2),\qquad \Omega_D(nHL^2).
$$
In particular $\sum d(x,z)^2=\Omega_D(nH^2L)$ by (3) and Cauchy. These lower bounds are positive fractions of the scales in the theorem for each fixed $D$. They need not be uniform as $D$ increases. This statement concerns attempts to make the normalized moments arbitrarily small. It does not compare the constants with every possible sufficient threshold.

## 2. A random choice of two destinations

Use $a$ base classes $C_i$ of $L$ points. Enumerate the unordered pairs of distinct nonzero integer offsets $\{r,s'\}$ in increasing order of $\max(|r|,|s'|)$ with a fixed tie rule. Each unordered pair $xy$ in $C_i$ independently draws a type, choosing rank $j\ge1$ with probability $2^{-j}$. It sends red triples to **all** points in the two classes $C_{i+r},C_{i+s'}$ that exist. All other triples are blue.

Every red triple meets exactly two base classes. Thus the [two-class count](Loads.md#2-almost-all-vertices-can-complete-every-covering-edge-in-red) verifies all fourteen tests, and the union of base cliques covers red. Within each base class all triples are blue. An internal pair has at most two destination classes. For a pair spanning two classes the third point must be in one of those two. This proves the red degree bound, irrespective of the graph used to form the lists.

We can fix a single sequence of type assignments having the following property for each fixed integer $R$ and all sufficiently large $a$. Put $k=\lceil(\log n)^2\rceil$, and let $p_R$ be the smallest type probability for offsets of absolute value at most $R$. For all disjoint $X,Y$ in one base class with $|X|,|Y|\ge k$, the number of pairs across $X,Y$ of **each** such type is at least $p_R|X||Y|/2$.

Indeed for sizes $u,v$ the failure probability for one type and two fixed sets is at most $\exp(-p_Ruv/8)$ by the binomial lower-tail bound. There are at most $n^{u+v}$ choices of the sets and $uv\ge k(u+v)/2$. Summing over sizes and the finitely many types gives a vanishing failure probability. Choose thresholds increasing with $R$ and at each $a$ realize the largest $R$ reached so far. Its property at the smaller radii can be ensured simultaneously by the same finite union bound, using each type's own probability in the estimate.

We use the following consequence repeatedly. For any $Y$ within a base class of size at least $2k$, fewer than $k$ of its points have fewer than $p_R |Y|/4$ partners of a specified type inside $Y$. Otherwise use $k$ of those points against the remainder of $Y$.

## 3. A replacement cover still has dense pieces

Fix $D$ and choose an integer $R\ge2^{20}(D+1)$. Split the base classes into consecutive blocks of $R$ classes, allowing a shorter final block. Write $U_i=U\cap C_i$. Ignore classes with $|U_i|<L/64$, and blocks containing fewer than $RL/64$ points of $U$. The first loss is at most $n/64$ and the second at most $n/32$ since there are at most $2a/R$ blocks. Ignoring points here means we will not count them as final witnesses. All cover and row conditions still refer to the original $U$ and rows.

For each remaining $i$, some $z\in U$ in a different class of the same block has at most $L/512$ neighbors in $U_i$. Indeed there are at least $(R/64-1)L$ candidate points and at most $DL^2$ edges from $U_i$ to them. Choose a type containing the offset from $i$ to the class of $z$ and one other distinct nonzero offset bounded in absolute value by $R$. In $Y=U_i\setminus N_G(z)$, every pair of that type **must** belong to $G$, since it sends a red triple to $z$. We have $|Y|\ge L/128$. Remove from $Y$ the fewer than $k$ atypical points of Section 2. The remaining $Q_i$ has induced minimum degree at least $\lambda L$, with $\lambda=p_R/1024$ for large $a$. The additional loss over all classes is at most $n/256$.

For $x\in Q_i$ there are at least $\lambda^2L^2$ walks of length two from $x$ staying in $Q_i$. For every $y$ in the same row as $x$,
$$
\sum_{z\in Q_i}(G^2)_{yz}
\ \ge\ \lambda^2 L^2-\sqrt L\,\eta s^{3/2}
\ \ge\ \lambda^2 L^2/2
$$
by choosing $\eta\le\lambda^2/2$. The full row sum of $G^2$ at $y$ is at most $D^2L^2$. Thus each row meets at most $b_0=\lceil2D^2/\lambda^2\rceil$ of the sets $Q_i$.

Intersect each row with all $Q_i$, keeping pieces $W$ of size at least $\kappa H$, where $\kappa=1/(64b_0)$. This costs at most $n/64$ further points. Write $W_x$ for the piece of a point in one of these pieces. We have $\sum_xD_x\le4nL$ by the red degree bound, so ignore as witnesses the at most $n/32$ points with $D_x>128L$. Leave the pieces themselves unchanged for counting partners. At least $n/8$ points remain as witnesses, all in $P_B$.

## 4. Many choices with a common source pair

Exclude ordered witness pairs $(x,z)$ for any of the following reasons.

* They lie in the same base class or the same row.
* They are adjacent in $G$.
* The point $z$ has at least $|W_x|/4$ neighbors in $W_x$.

At most $(2+5D)nL$ ordered pairs are excluded. The first two items cost at most $nL+nH+nDL$. For the last item, for each piece $W$ there are at most $4DL$ such $z$ by summing the degrees of its points. Count at most $|W|$ choices of $x$ per such $z$.

By convexity the number of ordered triples of witnesses in one block, allowing repetitions for now, is at least
$$
\frac{(n/8)^3}{(2a/R)^2}=\frac{R^2 nL^2}{2048}.
$$
Triples with any of their six ordered pairs excluded cost at most $6(2+5D)R nL^2$. By the choice of $R$ there remain $\Omega_D(nL^2)$ triples $(x,z,w)$, necessarily in three different classes and rows.

For a remaining triple take the type with the two offsets from the class of $x$ to those of $z,w$. Let
$$
Y=W_x\setminus(N_G(z)\cup N_G(w)).
$$
Then $x\in Y$ and $|Y|\ge |W_x|/2\ge\kappa H/2$. For fixed $W_x,z,w$ this set and type are fixed. Except for fewer than $k$ possible $x$, Section 2 gives at least
$$
p_R\kappa H/8=\beta H
$$
partners $y\in Y$ of that type. Here $\beta>0$ depends only on $D$. The total number of exceptions is bounded by
$$
\frac{n}{\kappa H}(RL)^2 k=o(nL^2),
$$
since there are at most $n/(\kappa H)$ pieces and $H\ge(\log n)^3$. Discard these exceptions in all three cyclic roles. For each surviving triple and partner $y$, **both** $z$ and $w$ are in $R_{xy}$, since neither is adjacent to $x$ or $y$. In particular all three weights $v_{xz},v_{xw},v_{zw}$ are at least $\beta$.

Summing the triangle products proves the lower bound for (4). For (5) count at least $\beta H$ choices of $y$ per triple and weight $v_{zw}\ge\beta$. Every list has size at most $2L\le Bs$ and the ordered receivers are good. A fixed $(\{x,y\},z,w)$ has at most two ways to distinguish the source endpoint, so this proves the lower bound for (5).

Finally at least $\Omega_D(nL)$ distinct ordered pairs $(x,z)$ occur, since each has at most $RL$ extensions. Each $x$ meets at most $RL/(\kappa H)$ destination rows this way, as each such row contributes an entire piece of size at least $\kappa H$ in the block. Thus a total weight $\Omega_D(nL)$ occupies at most $nRL/(\kappa H)$ entries indexed by a point and a row. Cauchy gives the claimed $\Omega_D(nHL)$ bound for (3).

The construction proves persistent concentration on large rows of the host. Within a single base class the forced lists disappear and a blue clique is immediate. A method allowed to focus on a smaller part of the host can therefore succeed here.

