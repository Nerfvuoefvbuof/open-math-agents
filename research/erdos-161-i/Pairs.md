# More compatible pairs

We can increase the number of groups in the [nested construction](Nested.md) by specializing to pairs. This also removes the previous loss in the size of the final blue clique. A separate use of sparsity gives a linear number of groups if we require only blue triples on three different groups.

## 1. Ordered pairs with all mixed colors specified

Suppose $n\ge 2^{t^2}$ for sufficiently large $t$. Color triples red and blue with at least 572 blue triples on every 26 vertices. Suppose there is no blue $t$-clique. Let $G$ cover every red triple by at least one of its pairs. Set aside triples containing an edge of $G$ with at least $13n/14$ red completions. Assign each remaining red triple to any of its edges in $G$. Let $P$ be the graph of edges with at least $\sqrt n$ assignments.

**Theorem.** For absolute $c>0$ and integers $2\le m\le a\le t$, the sufficient size condition is
$$
(t m^4+a^5)\log_2 t\le c\log_2 n. \tag{1}
$$
There are $m$ disjoint ordered groups $A_1,\dots,A_m$ of size two, followed by a set $Z$ of $a$ vertices, whose union is a clique in the graph $P$. **A triple in the union is red exactly when it consists of a whole pair $A_i$ and a point in a later group.** Thus $Z$ is blue and any one point per pair can join it simultaneously.

There are at least $n^{89/100}$ further points adjacent in $P$ to the union, each giving red with the $m$ specified pairs and blue with every other pair of the union. One more such point can join any of the $2^m$ blue cliques above. At each stage $j$ there are also at least $n^{89/100}$ alternative points adjacent in $P$ to the prefix through $A_j$. They give red with $A_i$ for $i<j$, blue with $A_j$ and blue with all pairs crossing two groups of the prefix.

At the quadratic exponent we may therefore take, simultaneously,
$$
m=\left\lfloor c_1(t/\log_2 t)^{1/4}\right\rfloor,\qquad
a=\left\lfloor c_1(t^2/\log_2 t)^{1/5}\right\rfloor
$$
for sufficiently small absolute $c_1>0$. The previous estimates gave exponent $1/14$ for the number of fixed-size groups and divided the expression inside the fifth root by $m$.

No density assumption is needed here. [Section 6](#6-linearly-many-groups-using-the-sparse-cover) uses the bound on the density and gives a different conclusion.

## 2. Preparing the choices

Use the [starting sample](Nested.md#2-starting-sample-and-the-graphs-to-avoid) $U$ of size $N=\lfloor n^{1/5000}\rfloor$. We record what we use.

* On $U$ there are graphs $E,H$ with $P=E\setminus H$. Every pool of size $u\ge D=2Ct^{40}$ has a vertex of $E$-degree at least $u/D$ in it. The graph $H$ has clique number below $t$.
* There cannot be five distinct points and twelve further distinct points with every triple meeting the five red. We call the five points the core. This follows by tripling the five roles, using eleven other roles and observing that only $515<572$ triples are left unrestricted, as in the sample proof.
* For any list of at most $t^2$ host vertices and prescribed colors on its pairs, if at least $t^4$ sample points outside the list are adjacent in $P$ to it and realize all the prescribed colors, then at least $2n^{89/100}$ host points do so.

We maintain one decreasing pool, initially $U$. Selected vertices are called arrivals. Before taking an arrival, first remove a small number of exceptional choices specified in Section 4. If the maximum degree of $H$ exceeds $u/(2D)$ in the current pool, restrict to the neighborhood of such a vertex in $H$. Repeat until this no longer happens. Each restriction decreases its clique number, so fewer than $t$ of these steps occur in total. Now take an arrival $y$ of $E$-degree at least $u/D$ and retain its $P$-neighbors, at least $u/(2D)$ points. All arrivals are consequently pairwise adjacent in $P$.

Throughout, testing a former arrival $x$ against the new $y$ means the following. If at least a fraction $p=1/(10t)$ of the current pool gives red with $xy$, restrict to those points and record red. Otherwise restrict to the blue points and record blue. This color holds for $xy$ with **every subsequent arrival and every point of the final pool**. The rule is applied successively, always using the present pool.

## 3. A tree with pairs and single vertices

We adapt [the earlier binary tree procedure](Routing.md#2-a-bound-from-just-the-27-vertex-test). Each arrival starts at the root. A pair node begins with a waiting list. Once active it stores just two points and has three children.

**Waiting for a pair.** On reaching a waiting list, test its members in order against the new arrival $y$. A member $x$ is eligible if some earlier member $w$ on this list had a blue test with $x$ when $x$ arrived. At the first red response from an eligible $x$, activate the node with pair $xy$, keeping the red restriction and ending this insertion. The earlier $w$ gives $wxy$ blue. Keep track of $w$ as an alternative witness. If there is no activation, append $y$ to the waiting list and end this insertion.

There are at most 25 ineligible members, since any two of them had a red test, so they form a red clique in triples. Any two eligible members had a blue test, since the earlier was already eligible when the later arrived. They form a blue clique and number less than $t$. Eligibility is determined by earlier members only. Thus a node consumes at most $t+26$ arrivals before passing subsequent arrivals to its children. There are at most 26 red tests in a single waiting-list insertion.

**Passing an active pair.** Test the first endpoint against the arrival. On red, descend to the first red child. Otherwise test the second endpoint, descending to its own red child on red and to the common blue child on blue. A red decision marks just the endpoint responsible. A blue decision marks the entire pair. In a child subtree, every pair of arrivals gives the branch color with each marked point for that branch. Indeed the earlier arrival imposed the requirement on the pool before the later one was selected.

**Two switches.** We keep track of the number of red decisions and the number of common blue decisions on the path.

* Upon four red decisions, switch to a tree of single vertices aimed at $t$ blue decisions, allowing just one more red decision. This is the early switch.
* Upon $m$ common blue decisions, with $j\le3$ red decisions already taken, switch to a tree of single vertices aimed at $a$ blue decisions, allowing $5-j$ more red decisions.

In a singleton tree, install an arrival at an empty node, or test the node's one vertex and take the corresponding child. When the total red count reaches five, store arrivals at that terminal location without further tests. Twelve at one location would contradict the core prohibition. The earliest of the five red ancestors in any required triple gives its red color. The same argument applies to marked endpoints of pair nodes even when some intervening decisions were blue.

Reaching $t$ singleton blue decisions at the early switch is impossible. Their ancestors would form a blue $t$-clique. Reaching $a$ singleton blue decisions at the second switch gives $Z$. Take the $m$ marked pairs on that path as the groups $A_i$ in order. Both members of each later pair passed the blue child of every earlier selected pair. An entire pair gives red with every later point by activation. For a triple whose earliest group contributes just one vertex, that vertex gives blue with the two later points by the common blue decision. The analogous argument for singleton ancestors gives the color inside $Z$. The last remaining pool has precisely the asserted profile against the selected union, since all tests continue to hold there.

## 4. Turning one alternative into many

At activation, the earlier waiting member $w$ witnesses more than $wxy$ blue. Write $Q$ for the ordered list of pairs marked by blue decisions on the path to the waiting node. All of $w,x,y$ passed those blue branches. Each pair of $Q$ gives red with $w$ by its activation, and any two points from distinct groups of $Q$ give blue with $w$. Also any one point of $Q$ gives blue with $wx$ and with $wy$. This is exactly the alternative profile for the prefix $Q,xy$.

Here is the additional deletion promised in Section 2. It ensures that one such witness implies many. For each possible prefix $Q$ let $T_Q$ be the set of ordered triples $(w,x,y)$ in $U$ in which $w$ has the indicated alternative profile, including adjacency, but **fewer than $t^4$ points of $U$** have this profile for $Q,xy$. Use distinct points outside the prefix. For each fixed $x,y$ there are fewer than $t^4$ such $w$, so $|T_Q|\le N^2t^4$.

For a waiting node the prefix is fixed before its first arrival. Declare the root in advance, and declare the children as soon as a pair is activated. Before each new arrival exclude the following choices for each existing waiting node.

1. Exclude possible first entries $w$ with at least $N^{17/10}$ ordered completions in $T_Q$. This removes at most $t^4N^{3/10}$ choices per node.
2. For each earlier waiting member $w$, exclude second entries $x$ with at least $N^{17/20}$ third entries in $T_Q$. This removes at most $N^{17/20}$ choices per $w$, since the first exclusion was in force at its arrival.
3. For every ordered pair $w,x$ in arrival order already on the waiting list, exclude all completing $y$ in $T_Q$. There are at most $N^{17/20}$ per pair by the second exclusion.

The exclusions are made before routing, so the route of the next arrival need not be known. Section 5 bounds all numbers of nodes and insertions by a polynomial in $t$. Consequently the total removed in this step per insertion is at most $N^{9/10}$ for large $t$. No witnessed alternative at activation belongs to $T_Q$. The sampling property now gives at least $2n^{89/100}$ host alternatives, more than enough to exclude the final selected vertices. It also lifts the final pool. All profiles use at most $2m+a\le t^2$ specified points.

## 5. How many arrivals are needed?

Let $B(i,j)$ bound the capacity of the ordinary singleton tree with $i$ red and $j$ blue decisions left, before success. The [earlier recurrence](Routing.md#2-a-bound-from-just-the-27-vertex-test) gives
$$
B(i,j)+1\le12\binom{i+j}{i}.
$$
Let $d$ be the number of additional red decisions before the early switch, and $b$ the number of additional common blue decisions required. Before success the number of arrivals in the subtree is at most $S(d,b)$ given by
$$
\begin{aligned}
S(0,b)&=B(1,t),\\
S(d+1,0)&=B(d+2,a),\\
S(d+1,b+1)&=t+26+2S(d,b+1)+S(d+1,b).
\end{aligned}
$$
The two red children account for the factor two. The switches cannot be reached simultaneously. Each decision reduces just one of the two counters.

Induction with Pascal's identity gives
$$
S(d,b)\le 3^d\left(12(t+26)\binom{d+b}{d}
      +12\binom{d+1+a+b}{d+1}\right).
$$
Indeed the difference between this bound at $(d+1,b+1)$ and at $(d+1,b)$ equals three times the bound at $(d,b+1)$. The extra copy covers $t+26$. The two base cases follow from the singleton bound. In particular $S(4,m)+1=O(tm^4+a^5)$ since $m\le a$.

A single arrival has at most five red routing decisions and at most 26 additional red tests on a waiting list. There are at most $2m+4+t+(t+24)\le10t$ blue tests, counting also a blue test of the first endpoint before a red test of the second. Thus the testing retains at least
$$
(10t)^{-31}(1-1/(10t))^{10t}\ge (10t)^{-31}/4 .
$$
The additional cost per arrival from choosing a $P$-neighborhood and from the exceptional choices in Section 4 is at most a factor $4D$ as long as the pool starts the insertion with at least $N^{19/20}$ points. The fewer than $t$ extra restrictions in $H$ each cost at most $2D$ and are accounted for separately.

The total loss in base-two logarithm up to $S(4,m)+1$ arrivals is $O((tm^4+a^5)\log_2 t)$. Choose $c$ in (1) sufficiently small so that this is below $(\log_2 N)/20$, including rounding. The same bound on each prefix keeps the pool above $N^{19/20}$ throughout, validating the deletions and leaving more than $t^4$ final points. This proves the theorem.

## 6. Linearly many groups using the sparse cover

Here we retain the condition that **every transversal is blue**. We do not prescribe triples using two points of the same group. The groups will be separated in $G$ and each will be a clique in the graph of retained pairs. Their union is no longer required to be such a clique.

Assume additionally that $G$ has edge density at most $K/t$ for fixed $K\ge1$. Let $F_\delta$ be the graph of edges with at least $(1-\delta)n$ red completions, where $0<\delta<1/1014$. Set aside triples meeting $F_\delta$, assign each residual red triple to any one of its graph edges and retain pairs with at least $\sqrt n$ assignments as $P_\delta$.

**Claim.** For fixed group size $h\ge2$ and $\delta=t^{-2}$ one can select at least
$$
\frac{t}{hK}-O_K(1/t)
$$
pairwise disjoint groups of size $h$, each a clique of $P_\delta$, with no edge of $G$ between distinct groups. For the original $13n/14$ cutoff and $P$ the same method gives at least
$$
\left(\frac{95}{602}\right)^2\frac{t}{hK}-O_K(1/t)
$$
such groups. The second claim uses the original packing calculation directly, outside the small-$\delta$ range of the first. In particular both counts are linear for pairs. All triples on three distinct groups are blue, since such a triple has no covering edge.

### Finding a group in any large remainder

Use [the packing calculation](Edges.md#2-finding-a-large-set-with-no-large-clique-of-heavy-pairs). For the first cutoff any $t$ vertices contain a red triple and hence a 13-set with at least one red triple. The packing gives $W$ with $|W|\ge(1-1014/t^2)n-13$ and no $t$-clique of $F_\delta$. This use of the packing is uniform in $\delta$, directly from its displayed counting inequality. For the original cutoff take $|W|\ge (95/602)n-13$ and the heavy clique bound $M=Ct^{40}$.

In either case every subset $V$ of $W$ of size at least $n^{9/10}$ contains a retained $h$-clique. Indeed a uniform sample of $\lfloor n^{1/20}\rfloor$ points has expected number of red triples missed by the heavy and retained pairs at most $n^{-1/20}$. This uses the same $n^{5/2}$ count of missed triples. Fix a sample with none. Color pairs heavy, retained or neither. A clique of size $t$ in the last class gives a blue $t$-clique of triples. The [multinomial Ramsey bound](Assigned.md#2-finding-cliques-inside-large-sets) with targets $M,h,t$ is at most $(M+h+t)^{h+t}$, smaller than the sample size. Here $M=t$ in the first case.

### A budget for disjoint neighborhoods

For $S\subseteq W$ let $N_S[x]$ denote the closed neighborhood in $G[S]$. Put $\lambda=n^{97/100}$ and define
$$
w_S(x)=\frac1{\lambda+|N_S[x]|},\qquad
\Psi(S)=\sum_{x\in S} w_S(x).
$$
Charge a point $x$ the amount $q(x)=\sum_{y\in N_S[x]}w_S(y)$. By symmetry of adjacency,
$$
\sum_{x\in S}q(x)=\sum_{y\in S}|N_S[y]|w_S(y)\le |S|.
$$
At least $|S|/(t^2+1)$ points therefore have charge at most $1+t^{-2}$. As long as $|S|\ge n^{93/100}$ this gives at least $n^{9/10}$ points, so choose a retained $h$-clique among them. Remove its closed neighborhoods from $S$. All remaining weights can only increase, so the drop in $\Psi$ is at most $h(1+t^{-2})$. This enforces the absence of covering edges between the chosen groups.

Start at $W$ and stop below $n^{93/100}$ points. The remaining potential is at most $n^{-4/100}$. Initially Cauchy–Schwarz gives
$$
\Psi(W)\ge
\frac{|W|^2}{(\lambda+1)|W|+2|E(G[W])|}
\ge\frac{|W|^2}{(\lambda+1)n+Kn^2/t}.
$$
Substitution of the two estimates on $|W|$, followed by division of the potential difference by $h(1+t^{-2})$, proves the two counts.

For $h=2$ this supplies linearly many independent binary choices of representatives. The gain here is flexibility. The usual independence bound applied to $G$ alone already yields a single blue set of size at least $n/(1+K(n-1)/t)$, which is larger than the size guaranteed for these transversals.

## 7. Verification and remaining gap

The [Lean file](Erdos161Pairs.lean) checks the waiting-list decomposition and earlier blue witness, the capacity recurrence bound, the double counting and exceptional-set estimate for the alternative witnesses, and the sum of charges for the sparse graph. The tree construction, probability and asymptotic arguments, and their combination are written proofs. After building Erdos161Nested.olean, run

~~~sh
lake env lean -o Erdos161Pairs.olean Erdos161Pairs.lean
~~~

For the fully specified pairs the result guarantees a blue set of size $m+a+1$. Taking $m$ comparable to $t$ in (1) still costs order $t^5\log t$ in the logarithm of the host. For the linear collection with $h=2$, the lower bound is approximately $t/(2K)$ even at the more permissive cutoff. Taking both endpoints from some pairs would require control of the triples left unspecified in that argument. Neither estimate proves the [local Ramsey assertion](Cover.md#1-statements-and-quantifiers) or settles the full triples case.
