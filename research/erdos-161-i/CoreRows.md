# Simultaneous spread on large rows in every sparse cover

A red completion list belongs to a source pair. A single vertex can also receive triples from many different sources. Here we obtain **both lower bounds on the same family of assignments**, at the scale $n/t$ on the source side. The result uses arbitrary sparse covering graphs. No approximation by a union of cliques is assumed.

## 1. Statement

Fix $K>0$ and let $t$ be sufficiently large. There are $n\ge2^{t^2}$ vertices. Suppose every 26-set has at least 572 blue triples and a graph $G$ of density at most $K/t$ covers every red triple. Assign each red triple to any one of its graph pairs. Write $(xy,z)$ for an assignment to $xy$ with third vertex $z$.

Suppose **there is no blue $t$-clique**. There are constants $c,\delta>0$ and a partition of at least $n/4$ vertices into $m$ equal rows of size $H$, with $t^2\le m\le t^{O_K(1)}$, giving the following conclusion. Some subfamily of assignments has all the properties below. Call pairs and receivers active when they occur in this subfamily.

* Every active pair lies within a row. Every receiver lies in a different row from its source pair, and has **no graph edge to either endpoint**. Its assignment is forced.
* Each active pair has at least $\delta n/t$ distinct receivers. Each active receiver gets assignments from at least $\delta m/t$ different source rows.
* In at least $m/2$ rows the active pairs contain a complete graph on $\lfloor n^c\rfloor$ vertices. In each such row they also have positive density bounded below in terms of $K$ alone.

There is a second version. One can require **every active pair to have at least $n/10000-2$ blue completions as well**. In this version replace the last bullet by a complete graph on $\lfloor 2^{ct}\rfloor$ vertices in at least $m/2$ rows. Constants may change. The two versions need not use the same rows.

The assertions remain valid if the receiver must avoid edges to both endpoints in an additional prescribed graph of density $O(1/t)$, by including that graph in $G$ and adjusting $K$. The proof gives a further tradeoff in Section 5. These are necessary conditions, and the [companion argument](Reciprocal.md) gives sufficient conditions ruling out some kinds of overlap.

## 2. Partitioning by graph neighborhoods

For the second version, first set aside the graph $F$ of pairs of $G$ with at least $(1-1/10000)n$ red completions. Pack disjoint 13-sets which are cliques in $F$ and have at least one red triple, maximally. If there are $a$ such sets, any two need at least two mixed blue triples by the 26-test. Counting the 78 pairs in each gives
$$
2\binom a2\le 78a n/10000.
$$
Thus we remove at most $13+1014n/10000$ vertices by discarding the packed sets. On the remainder $F$ has no $t$-clique, as every $t$-set contains a red triple. In the first version take $F$ empty and make no such deletion.

Discard also all vertices of original graph degree above $8(K+1)n/t$. This costs at most $n/8$ vertices. Let $n_0\ge n/2$ be the number left and use uniform probability measure on these vertices. The remaining graph has maximum degree at most $Dn_0/t$, with $D=\lceil16(K+1)\rceil$. Let $v_y$ be the indicator of the neighbors of $y$ and let $Tf(x)=\mathbb E_y v_x(y)f(y)$. Use the corresponding inner product and norm.

For a sufficiently small constant $\eta>0$ we construct disjoint rows $V_i$ such that
$$
\|Tv_x-Tv_y\|_2\le\eta t^{-3/2}\qquad(x,y\in V_i). \tag{1}
$$
In any remaining subset of mass at least $1/2$, a subset of mass at least $c_0t^{-l}$ satisfies (1), for constants $c_0,l$ depending on $D,\eta$. To see this take the distribution giving each neighbor of $x$ mass $t/(Dn_0)$ and putting the rest on a dummy zero vector. The mean of the sampled vectors $v_y$ is $(t/D)Tv_x$. For $l$ independent samples, multiply their average by $D/t$. Its expected squared error from $Tv_x$ is at most $D^3/(lt^3)$, since $\|v_y\|^2\le D/t$. Fix $l\ge 8D^3/\eta^2$. At least half the probability lies within $\eta t^{-3/2}/2$ of $Tv_x$.

Under the common distribution giving half its mass to the dummy and half to the uniform measure, the same success probability is at least $(2t)^{-l}/2$, by comparing the probabilities symbol by symbol. Averaging over $x$ in the remaining subset gives one common center with the claimed mass. This is the sampling argument of [TwoWay](TwoWay.md#3-obtaining-the-groups-with-only-a-polynomial-sample).

Peel rows of size $H=\lfloor n_0/t^{l+3}\rfloor$ from such subsets until $N=mH\ge n_0/2$. This gives the stated range for $m$. For each row write $q_i$ for the average of $v_y$ over $y\in V_i$.

### The crossing graph

For a vertex $x$ call a different row $i$ heavy for $x$ if $q_i(x)\ge\theta$. Each $x$ has at most $Dn_0/(tH\theta)\le2Dm/(t\theta)$ such rows. A crossing graph edge is light if neither endpoint sees the other row as heavy.

We claim the light crossing graph has at most
$$
(\sqrt D\,\eta+D^2\theta)n_0^3/t^2 \tag{2}
$$
triangles. For $y\in V_i$ put $f_y=v_y\mathbf 1_{\{q_i<\theta\}}$. The number of ordered neighbor pairs at $y$ making a light triangle, divided by $n_0^2$, is at most $\langle f_y,Tv_y\rangle$, since we have kept just one of the lightness conditions. By (1) and $\|f_y\|\le\sqrt{D/t}$, replacing $Tv_y$ by $Tq_i$ costs at most $\sqrt D\,\eta/t^2$. Averaged over $y$ in this row the remaining term is
$$
\langle q_i\mathbf 1_{\{q_i<\theta\}},Tq_i\rangle
\le\theta\langle T1,q_i\rangle\le\theta D^2/t^2.
$$
Sum over the rows to obtain (2).

## 3. Removing low-incidence pairs and receivers

Keep only assignments from pairs within a row, outside $F$, to receivers in other rows having no graph edge to either endpoint. Choose fixed constants as follows. Take $C=2^{20000D}$ and choose positive $\theta,\eta$ so small that
$$
64C^2(\sqrt D\,\eta+D^2\theta)\le1/32 .
$$
Take $h$ an integer at least $128DC/\theta$, initially constant, and $0<\beta\le1/(192C)$.

Repeatedly remove any nonempty pair list of size at most $\beta n/(th)$, recording its remaining assignments as forward. Also remove any receiver getting assignments from at most $\beta mh/t$ distinct source rows, recording its remaining incidences as reverse. Ignore isolated vertices and stop when neither operation applies. No incidence is recorded twice. Write $W_i$ for the graph on row $i$ of surviving source pairs. The remaining assignments give the two lower bounds
$$
\#\{\text{receivers per active pair}\}>\beta n/(th),\qquad
\#\{\text{source rows per active receiver}\}>\beta mh/t .
\tag{3}
$$
For constant $h$ these imply Section 1 with $\delta=\beta/h$. It remains to show that enough pairs survive.

**Packing claim.** In at least $m/2$ rows there exists a subset of size at least $H/2$ containing no blue $h$-set independent in $F\cup W_i$.

If the claim fails, in at least $m/2$ rows we can greedily pack disjoint such $h$-sets covering at least half the row. In each of these rows independently activate it with probability $p=Ct/(mh)$ and if active take a uniform member of its packing. The expected number of selected vertices is at least $Ct/2$. Each vertex has selection probability at most $2hp/H=2Ct/N\le4Ct/n_0$. Only selections in distinct rows are independent.

We will delete vertices to make a blue clique. All charges below are on the original selection so overlapping losses cause no problem.

* **Heavy crossings.** Drop a selected vertex if any heavy row for it is active. The expected cost is at most $2Ct\cdot 2Dm p/(t\theta)=4DC^2t/(\theta h)\le Ct/32$.
* **Reverse assignments.** Drop a selected receiver if any of its recorded reverse source rows is active. This costs in expectation at most $2Ct\cdot \beta mh p/t=2\beta C^2t$.
* **Forward assignments.** Drop one vertex per surviving recorded forward triple. Conditional on a row's selected set, each of its at most $h^2/2$ pairs has at most $\beta n/(th)$ recorded receivers outside, each selected with probability at most $8Ct/n$. With at most $Ct/h$ expected active rows, the cost is at most $4\beta C^2 t$. The two assignment costs together are at most $Ct/32$.
* **Light triangles.** Delete one vertex per selected light triangle. Its vertices are in distinct rows, so by (2) the expected loss is at most $64C^3t(\sqrt D\,\eta+D^2\theta)\le Ct/32$.
* **Light degrees.** The expected selected light edge count is at most $(Dn_0^2/(2t))(4Ct/n_0)^2=8DC^2t$. Dropping every vertex of light degree above $\Delta=128DC$ costs at most $Ct/8$ in expectation by the degree sum.

Some outcome leaves at least $Ct/4$ vertices and a triangle-free crossing graph of maximum degree at most $\Delta$. Section 4 gives an independent set of size greater than $t$ in this crossing graph. It is blue. Indeed each row was internally blue. An external red triple without any crossing edge must be assigned to the pair in its repeated row. Such a pair belongs to neither $F$ nor $W_i$ by the packing, so the triple was handled by one of the two assignment deletions. This contradiction proves the claim.

## 4. Finishing the constant-size case

For clarity, here is the independent-set bound used above. In a triangle-free graph on $a$ vertices with maximum degree at most $\Delta\ge16$, choose an independent set $I$ uniformly from all independent sets. Condition on its part outside the closed neighborhood of a vertex $v$. If $j$ neighbors of $v$ remain available then the conditional possibilities are $v$ alone or any subset of the $j$ neighbors. Put $L=\log_2\Delta$. Then
$$
\Delta\Pr(v\in I)+\mathbb E|I\cap N(v)|
=\frac{\Delta+j2^{j-1}}{1+2^j}\ge L/8
$$
under this conditioning. For $j\ge L/2$ use the second term. Otherwise use $2^j\le\sqrt\Delta$ and $L\le\sqrt\Delta$. Average and sum over $v$ to obtain $\mathbb E|I|\ge aL/(16\Delta)$. With $a\ge Ct/4$ and $L\ge10000D$ this is greater than $t$.

Return to each row in the packing claim, with its subset $U$ of size at least $H/2$. Let $f=R_3(26,h)$, a constant. Every $f$-set contains a blue $h$-set, so $\alpha((F\cup W_i)[U])<f$.

* For $F$ empty this gives edge density at least $1/(2f)$ on $U$ for large $t$, by the graph independence bound. More explicitly the bound $|U|/(1+\bar d)< f$ gives $\bar d>|U|/f-1$. The graph Ramsey estimate $R_2(k,f)\le(k+f)^f$ also gives a clique of order $\lfloor n^c\rfloor$ in $W_i$ for sufficiently small $c>0$, since $H\ge n^{1-o(1)}$.
* For the second version $F$ has no $t$-clique. The graph bound $R_2(t,s)\le(t+s)^t$ gives an $F$-independent subset of $U$ of size $s=\lfloor2^{t/3}\rfloor$, using $n\ge2^{t^2}$. On it $W_i$ has independence number below $f$, so $R_2(k,f)\le(k+f)^f$ gives a clique of order $\lfloor2^{ct}\rfloor$ for some $c>0$. Since active pairs lie outside $F$, each has the stated blue completion bound.

The cliques can be found disjointly until less than $H/4$ of $U$ remains, by applying the same estimates to the remainder.

## 5. Increasing the reverse requirement

With $F$ empty one can take
$$
h=\left\lfloor c_1(t^2/\log_2 t)^{1/5}\right\rfloor
$$
in (3), still with a clique of order $\lfloor c_2 t^2\rfloor$ in each of at least $m/2$ of the graphs $W_i$, for small absolute $c_1,c_2>0$. Thus one can increase the number of required source rows per receiver by a growing factor, at a corresponding loss in the lower bound for the length of each active pair list. The sampling proof of the packing claim did not require $h$ constant.

Here is the needed extension of [the routing estimate](Routing.md#2-a-bound-from-just-the-27-vertex-test). Suppose a graph $W$ on $u$ vertices has no $k$-clique and the triple coloring satisfies the 26-test. There is a blue $W$-independent $h$-set if
$$
\log_2 u\ge A\left(k+h^5\log_2(2h)\right)
\tag{4}
$$
for a sufficiently large absolute constant $A$.

First take a subset of $\lfloor u^{1/5000}\rfloor$ vertices with no 16-set consisting of five core points and eleven others in which all triples meeting the core are red. To justify this, triple the five core positions in the independent sampling experiment of [Routing](Routing.md#duplicating-positions). At most $5(3\cdot23+1)+\binom{11}3=515<572$ triples are unrestricted. Thus a successful enlarged placement must have a collision, and the probability of a given ordered witness before enlargement is at most $(325/u)^{1/243}$ by successive conditional power means. The expected number in the subset is $O(u^{16/5000-1/243})=o(1)$.

Use a binary tree on the remaining pool. Before every insertion, while some vertex has $W$-degree greater than half the pool size, restrict the pool to its open neighborhood. Each restriction costs at most a factor two and drops the clique number by at least one. There are at most $k$ such restrictions **over the whole run**. Choose a vertex $y$ for insertion and discard it and its $W$-neighbors from the pool. This leaves at least a third of the pool while its size is at least six. Hence all inserted vertices are independent in $W$.

As $y$ passes an existing node $x$, take the red branch if at least a $1/(2h)$ fraction of the current pool forms a red triple with $x,y$, and blue otherwise. Restrict to the chosen color and continue as in Routing. An empty node stores the new vertex, and after the fifth red decision all arrivals at that terminal position are stored together. Triples involving two arrivals following the same branch at $x$ have that branch's color with $x$. A path with $h$ blue decisions gives the desired blue set. Eleven arrivals at a terminal position would give a forbidden witness with the five red ancestors.

By the [binary tree capacity recurrence](Routing.md#2-a-bound-from-just-the-27-vertex-test) fewer than $12\binom{h+5}5$ insertions are possible without success, using the same upper bound even with the smaller terminal capacity. Each insertion costs at most a further factor $2(2h)^5$ after its graph deletions, since there are at most five red and $h$ blue restrictions. Thus (4) suffices to keep the pool above six throughout and proves the assertion. Apply (4) to $U$ in the packing claim, using $\log_2 |U|\ge(1-o(1))t^2$. Since a blue $W_i$-independent $h$-set is excluded there, the stated clique follows.

## 6. Scope and checks

[Lean](Erdos161Reciprocal.lean) checks arithmetic for the row averages, the triangle-free estimate, the expected losses, the final comparison and the 26-test witness. The partition construction, graph sampling, peeling, probability arguments and asymptotic deductions are written proofs. See [the companion file](Reciprocal.md) for the build command.

The two directions of incidence in (3) are different from a requirement of mutually complete red crossings between two rows. The argument does not show that the surviving incidences must violate a local count. The [full triples problem](README.md) remains open.
