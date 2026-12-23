# Crossing edges between large groups

**Partial result for Erdős 161(i).** The [previous selection theorem](Reciprocal.md) required very few covering edges between groups. On the [rows obtained from graph neighborhoods](CoreRows.md#2-partitioning-by-graph-neighborhoods), we can dispense with that restriction. The proof controls how the choice of internally blue sets can bias the surviving graph edges. The remaining assumptions concern only red triples forced onto a pair in one row.

## 1. The theorem

Fix $K,A>0$ and an integer $b\ge2$. Let $t$ be sufficiently large, $n\ge 2^{t^2}$, and let $G$ be a graph of density at most $K/t$ covering all red triples of a red-blue coloring. Assume there is no red 26-clique. This follows from the 26-test in the [local Ramsey assertion](Cover.md#1-statements-and-quantifiers).

Delete vertices of degree above $8(K+1)n/t$. Write $n_0\ge n/2$ for the remaining size, $s=n_0/t$, $D=\lceil16(K+1)\rceil$. Use $G$ also for the resulting adjacency matrix. Its maximum degree is at most $Ds$. Take $m$ disjoint rows $V_i$ of size $H$ with
$$
mH\ge n_0/2,\quad m\ge t^2,\quad H\ge t,\qquad
\|(G^2)_{x,*}-(G^2)_{y,*}\|_2\le\eta s^{3/2}
\quad(x,y\in V_i). \tag{1}
$$
This is ordinary Euclidean norm over all $n_0$ points. For any fixed $\eta>0$ the [row construction](CoreRows.md#2-partitioning-by-graph-neighborhoods) gives such rows using $G$ alone with $m\le t^{O_{D,\eta}(1)}$. A sufficiently large fixed polynomial host also suffices for this construction and the theorem below.

For a pair $e=xy$ in a row define its **forced list**
$$
R_{xy}=\{z\text{ in another row}:xyz\text{ is red},\ xz,yz\notin G\}.
$$
A nonempty list forces $xy\in G$. Put $d(x,z)=|\{y:z\in R_{xy}\}|$, counting partners in the row of $x$. All sums use only points of the rows, and pairs $e$ are unordered.

**Theorem.** There are constants $\eta,\delta>0$ and an integer $h\ge b$ depending only on $K,A,b$ such that for **any** rows satisfying (1), the two estimates
$$
\sum_e|R_e|\le A n_0 Hs,\qquad
\sum_{x,z}d(x,z)^2\le\delta n_0 H^2s \tag{2}
$$
give a blue clique of size at least $t$. It uses between $b$ and $h$ vertices in each row it meets and has **no covering edge between different rows**.

The first bound allows average load of order $n/t$ over internal pairs, including those with empty lists. This may be far larger than $H$. There is no restriction on the fraction of one destination that an individual list can cover.

**A weaker hypothesis.** Put $u_{xz}=d(x,z)/H$, $v_{xz}=u_{xz}+u_{zx}$, $D_x=\sum_z v_{xz}$ and $P_B=\{x:D_x\le Bs\}$. For some fixed sufficiently large $B$ it suffices to retain the first estimate in (2) and replace the second by
$$
\begin{aligned}
\sum_{x,j}\left(\sum_{z\in V_j}v_{xz}\right)^2&\le\delta n_0 Hs, \tag{3}\\
\sum_{x,y,z\in P_B}v_{xy}v_{yz}v_{zx}&\le\delta n_0 s^2, \tag{4}\\
\sum_{e:\,|R_e|\le Bs}\ \sum_{y,z\in R_e\cap P_B}v_{yz}&\le\delta n_0 Hs^2. \tag{5}
\end{aligned}
$$
Indeed, with $S=\sum v_{xz}^2$, the three left sides are at most
$$
HS,\qquad BsS,\qquad BHs\sqrt{Bs\,n_0 S}.
$$
Use Cauchy for (3), $2ab\le a^2+b^2$ on two triangle edges for (4), and for (5) sum $\sqrt{Bs\sum_z v_{yz}^2}$ at most $BHs$ times for each good receiver $y$. The latter multiplicity follows by summing $d(x,y)$ over $x$. Now (2) gives $S\le4\delta n_0s$, so a smaller tolerance in (2) suffices.

**Without any list assumptions** we still get at least $t$ vertices in packets of $b$ to $h$ from distinct rows with no crossing edge and all internal triples blue. Just turn all triples meeting multiple rows blue before applying the theorem, keeping $G$ fixed. In the original coloring all triples meeting three rows on this selection are blue. Only the forced lists on pairs within rows can interfere.

Counting all crossing edges would fail. Take $G$ to consist of $t-1$ disjoint equal cliques. A union of rows of mass at least $n/4$ contains $\Omega(n^2/t)$ graph edges by convexity. Only $O(nH)=O(n^2/t^2)$ can be internal. Even if every triple is blue, this violates the earlier $o(mH^2)$ hypothesis by an unbounded factor.

## 2. Two graphs on the choices

Use the constants
$$
C=2^{2^{80}D},\quad \Delta=2^{60}DC,\qquad
\tau=\sqrt D\,\eta+D^2\theta\le 2^{-100}/C^2.
$$
Choose $\theta>0$ so that the last bound holds with room to spare for sufficiently small $\eta$, then an integer $h\ge\max(4Cb,2^{40}DC/\theta)$. The next constant is $B$, chosen below. To prove the weighted version, suppose there are failures for $\eta,\delta\to0$ and $t\to\infty$. Such a sequence exists if no fixed tolerances work. We use a further small constant $\xi>0$, held fixed along this sequence. All big-O constants below can depend on the choices through $B$ and the subsequent fixed degree cutoffs, but are **independent of** $\xi,\eta,\delta$ unless specified. Little-oh estimates are for each fixed $\xi$.

In each row create $N$ labeled choices of internally blue $h$-sets, allowing repetitions, with the following bounds. Any one point occurs at most $2hN/H$ times, and any $k$ specified distinct points occur together at most $O_h(N/H^k)$ times. To do this let $f=R_3(26,h)$ and sample a uniform $2f$-subset. Greedily pack disjoint blue $h$-sets until fewer than $f$ points remain, then choose one packed set uniformly. At least $f/h$ sets were packed. The first bound follows by conditioning on inclusion in the sample, and the second follows from inclusion of all $k$ points in it. Resolve ties deterministically and clear the finite probability denominators, taking a common multiple $N\ge H^{2h}$. The explicit singleton constant will be important.

Discard choices containing any point outside $P_B$ or any pair with $|R_e|>Bs$. Since $\sum_x D_x=4\sum_e|R_e|/H$ and $n_0\le2mH$, this costs at most $O_h(A/B)mN$ choices. Fix $B$ so the fraction is at most $2^{-25}$. Clip lists by deleting long pairs and restricting endpoints and receivers to $P_B$. Use the resulting lists and recomputed weights for all counts below. They cannot increase the three moments on the retained indices. No incidence between choices still present is lost.

For choices $X,Y$ in distinct rows let $g(X,Y)$ be the number of $G$-edges between them. Set $g=0$ within a row. Form a separate graph $\Gamma$ from red incidences. If $X$ is in row $i$ and $Y$ in row $j\ne i$, allow an arc from $X$ to $Y$ when some $e\subset X$ and $z\in R_e\cap Y$ witness it with
$$
|R_e\cap V_j|\le\xi H,\qquad
r_i(z):=|\{a\subset V_i:|a|=2,\ z\in R_a\}|\le\xi H^2.
$$
Forget the directions to get $\Gamma$. The total degree of each choice is $O(Ns/H)$. Indeed each pair sends to at most $Bs$ points and each point receives from at most $BHs$ pairs. Apply the one-point and two-point bounds on choice counts. By the two cutoffs the degree into any one row is $O(\xi N)$.

## 3. Crossing edges between red neighbors

Here is the central estimate. For **each** choice $Z$,
$$
\sum_{X,Y\in N_\Gamma(Z)}g(X,Y)
\ \le\ O(\sqrt{\xi+\eta})\,N^2(s/H)^2. \tag{6}
$$
Thus two choices joined by a covering edge cannot too often have the same red neighbor. This is useful because shared neighbors can make the two choices survive a random selection together more often than independence would predict.

Set $w_x=(H/N)|\{X\in N_\Gamma(Z): x\in X\}|$, with zeros off the rows. Then
$$
0\le w_x\le 2h,\qquad \|w\|_1=O(s),\qquad
\|w\|_2^2=O(s),\qquad \sum_{x\in V_i}w_x\le O(\xi)H.
$$
The last bound follows by summing the $h$ points in each choice in that row. Let $P$ replace entries by their row averages, acting as the identity off the rows. Condition (1) gives
$$
|((I-P)G^2 w)_x|\le\eta s^{3/2}\|w\|_2.
$$
By symmetry, nonnegativity and the maximum degree of $G$,
$$
\begin{aligned}
\|Gw\|_2^2
&=\langle Pw,G^2w\rangle+\langle w,(I-P)G^2w\rangle\\
&\le \|Pw\|_\infty D^2s^2\|w\|_1+
\eta s^{3/2}\|w\|_1\|w\|_2
=O((\xi+\eta)s^3).
\end{aligned}
$$
The left side of (6) is bounded by $(N/H)^2\langle w,Gw\rangle$, which also includes same-row products. Cauchy now proves (6). No assumption on the correlation between the two graphs was used.

## 4. Sampling the rows

Independently sample each row with probability $p=Ct/(mh)$ and write $r=mp=Ct/h$. We have $ps/H\le2C/h$. A different row is heavy for a point if it contains at least $\theta H$ of its neighbors in $G$. Flag a point in a sampled row if **any** heavy row for it is sampled. A crossing edge is light if neither endpoint sees the other row as heavy. By the [light triangle estimate](CoreRows.md#the-crossing-graph) there are at most $\tau n_0s^2$ light triangles before sampling.

Choose a sample of between $0.9r$ and $1.1r$ rows in which the following bounds hold.
$$
\begin{array}{ll}
\text{previously discarded choices}&\le 2^{-18}rN,\\
\text{flagged points}&\le 2^8 DC\,rH/(h\theta),\\
\text{crossing edges}&\le 2^{10}DC^2tH^2/h^2,\\
\text{light triangles}&\le 2^{10}\tau C^3tH^3/h^3.
\end{array} \tag{7}
$$
Indeed a point has at most $Ds/(\theta H)$ heavy rows, so conditional on its own row its flag probability is at most $2DC/(h\theta)$. Edges and triangles here use two and three different rows respectively, with expectations at most $p^2 Dn_0s/2$ and $p^3\tau n_0s^2$.

Restrict all counts to the sample. We also require
$$
\begin{aligned}
\sum_e |R_e|&=O(rH^3),\\
\text{left sides of (3), (4), (5)}&=o(rH^3),\ o(rH^3),\ o(rH^4)\quad\text{respectively},\\
\mathcal M(\Gamma):=\sum_{X,Y,Z}g(X,Y)\Gamma(X,Z)\Gamma(Y,Z)
&\le O(\sqrt{\xi+\eta})rN^3 .
\end{aligned} \tag{8}
$$
The first two counts (total and (3)) gain a factor $p^2$ in expectation. For (3) the two receivers in the expanded square occupy the same row. The next two moments gain $p^3$ because $v$ vanishes within a row. In (5) the source and both receiver rows are distinct for a nonzero summand. The last sum also gains $p^3$, so use (6) summed over at most $mN$ choices and $ps/H\le2C/h$. In all these counts keep the original clipping and the full point sets of sampled rows. No new lists are introduced. Markov's inequality with factor 64 for the five counts in (8) and the bounds in (7), together with concentration of the row count, gives a simultaneous sample.

We next select a graph $J$ of remaining red conflicts on classes of equal size $N'$. The [thinning argument](MixedCounts.md#1-removing-large-destinations) proves the following precise bounds. There are $r/2\le m'\le 1.1r$ classes, each from a separate sampled row. Each point occurs in at most $128hN'/H$ choices, $N'\to\infty$, and an independent choice of one set per represented class avoids all forced lists. We have
$$
\begin{aligned}
e(J)&\le D' m'(N')^2,\\
\#\text{triangles in }J&\le (O(\xi)+o(1))m'(N')^3,\\
\max_{X,i}|N_J(X)\cap\text{class }i|&\le (O(\xi)+o(1))N',\\
\mathcal M(J)&\le (O(\sqrt{\xi+\eta})+o(1))r(N')^3,\\
\max_X\sum_Yg(X,Y)&\le O(N').
\end{aligned} \tag{9}
$$
In particular $D'$ and all leading constants are independent of $\xi$. We leave flagged points in the choices. Deleting whole choices for flags would introduce an extra factor of $h$ in the cost.

## 5. Keeping the crossing graph sparse during selection

Use the [randomized selection procedure](Diffuse.md#2-selecting-compatible-choices-in-a-graph) on $J$, with $\epsilon=1/4$. Take an integer $M>100(D'+1)/\epsilon$ and $J_0=\lceil32M\ln(4/\epsilon)\rceil$ rounds. The proof there gives at least $3m'/4$ committed choices **in expectation** if $\xi$ is sufficiently small and then the sequence index sufficiently large.

Call two choices bad together if they have more than $\nu N'$ common neighbors in $J$, for a sufficiently small fixed $\nu>0$ depending on $M,J_0$. The [joint probability estimate](MixedCounts.md#2-probability-of-committing-several-choices) gives the following for prescribed choices in distinct classes.

* One choice is committed with probability at most $128/N'$.
* For $k=2,3$ the probability all are committed is at most $2(128/N')^k$ if no pair is bad. It is always at most $O_{M,J_0}(1)/(N')^k$.

By the mixed count in (9) the sum of $g(X,Y)$ over bad pairs is at most
$$
\frac{\mathcal M(J)}{\nu N'}\le
\frac{O(\sqrt{\xi+\eta})+o(1)}{\nu}\,r(N')^2.
$$
For each covering edge joining $X,Y$, the number of ways to extend that actual edge to a crossing triangle using a point in a third choice is at most $\sum_Zg(X,Z)=O(N')$. Consequently the expected number of selected edges on bad pairs, and the expected number of selected light triangles with some bad pair, are each at most $Ct/128$ by the general probability bound. Here choose $\nu$ after $M,J_0$, then $\xi$ sufficiently small for these two estimates and the selection lemma, then go far enough in the sequence. In particular no choice of $h$ depends on $\xi$.

For the other edges and light triangles multiply the counts in (7) by $(128hN'/H)^k$ for the choices containing their points and then by $2(128/N')^k$. The expectations are at most
$$
2^{42}DC^2t,\qquad 2^{59}\tau C^3t.
$$
The expected number of selected flags is at most
$$
\frac{2^8 DC}{h\theta}rH\cdot\frac{128hN'}H\cdot\frac{128}{N'}
\le Ct/32 .
$$

We start with at least $3Ct/8$ vertices in expectation. Delete the flagged vertices, one vertex per light triangle, and all vertices with crossing degree above $\Delta$ in the initial selection. The last deletion costs at most twice the initial number of crossing edges divided by $\Delta$. Thus the expected number remaining is at least
$$
\frac{3Ct}{8}-\frac{Ct}{32}-2^{59}\tau C^3t-\frac{Ct}{128}
-\frac{2(2^{42}DC^2t+Ct/128)}{\Delta}
\ \ge\ \frac{Ct}{4}.
$$
Take an outcome attaining this bound. Every surviving crossing edge is light, so the crossing graph is triangle-free and has maximum degree at most $\Delta$. By the [elementary independent-set bound](CoreRows.md#4-finishing-the-constant-size-case) it contains an independent set of size at least
$$
\frac{Ct\log_2\Delta}{64\Delta}>2t .
$$
Drop rows contributing fewer than $b$ vertices, at a cost of at most $1.1rb<t$. All internal triples are blue by construction. A triple meeting three rows cannot be red because it contains no covering edge. A red triple meeting exactly two rows would be on a forced list, excluded by the choice of an independent set in $J$. This proves the theorem.

## 6. Setting aside whole rows for individual points

There is a useful extension combining this result with the [earlier removal of low-incidence receivers](CoreRows.md#3-removing-low-incidence-pairs-and-receivers). Fix **any** constant $Q>0$ in advance, allowing the theorem constants to depend on it. Each point may specify at most $Qm/t$ other rows. Delete a forced incidence from the lists whenever one of its three points specifies the row of another. Check the load and moment hypotheses only on the remaining lists.

Indeed, add these rows to the heavy rows for each point in the flagging step. At most $(2D/\theta+Q)m/t$ rows are now heavy or specified for any one point. Choose $h\ge 2^{40}C(D/\theta+Q)$ in addition to the previous requirements, before $B$ and the later constants. In the flag bound of (7) and its proof replace $D/\theta$ by $D/\theta+Q$. The cost is still at most $Ct/32$ in Section 5. The light triangle estimate is unchanged since only more points are removed. Any incidence that was set aside is impossible after flag deletion. The rest of the proof is identical.

For instance, repeatedly remove lists of length at most $\beta s$ and receivers reached from at most $Qm/t$ remaining source rows, in any order until no further removal is possible. For a removed receiver specify the source rows present at its removal. For the simple square-sum version of (2), the hypotheses can now be tested **on the surviving family alone**, with half the load allowance and a quarter of the square-sum allowance, for sufficiently small fixed $\beta>0$. Indeed, beyond those surviving incidences, the unspecified incidences from removed lists have total size at most $\beta n_0Hs/2$. Their endpoint square sum is at most twice $H$ times this total since $d\le H$. Combine the two families using $(a+b)^2\le2a^2+2b^2$ and take $\beta\le\min(A,\delta/4)$ in the extended theorem. This conclusion permits long individual lists among the removed receiver incidences.

## 7. What is left

If there is no blue $t$-clique, **every** partition satisfying (1) must either exceed the total load in (2) or exceed at least one of the three thresholds (3)–(5). There is no further alternative involving the number of crossing edges. This conclusion holds also after enlarging the original covering graph within a fixed density budget and constructing the rows for the enlarged graph.

The [example with pairs of destinations](RowObstruction.md) shows why the overlap step still matters even at exponential host size. It has large blue cliques. The full problem would require using the absence of those cliques or finding a way to select successfully in spite of the overlap.

[Lean](Erdos161Crossing.lean) verifies the finite row and Cauchy estimates in Section 3, the survival cancellation and the numerical bounds in Section 5. The probabilistic and asymptotic arguments here and in the [companion proof](MixedCounts.md) are written arguments.

