# Red completions spread over many groups

The number of groups hit by a pair can be unbounded, even all the other groups. We prove that bounded **average** load still forces a large blue clique when two counts of repeated hits are small. The first count holds the source pair fixed. The second holds just one endpoint and the outside vertex fixed. Section 5 gives an example explaining why the second count matters.

## 1. The two counts

Take $m$ disjoint groups $V_i$ of size $H\to\infty$ in a triple coloring satisfying the 26-vertex test. The number $m$ may also vary. Suppose a graph $G$ covers all red triples and has $o(mH^2)$ edges joining different groups. Assign each red triple to one of its graph pairs. Only triples inside the union are considered. We may ignore those assigned to graph edges between groups, since we will avoid all such edges.

For an internal pair $e\subset V_i$ write $R_e$ for its assigned completions in the **other** groups. For $x\in V_i$ and $z\in V_j$, $i\ne j$, put
$$
a_{ej}=|R_e\cap V_j|,\qquad d_i(x,z)=|\{y\in V_i\setminus\{x\}:z\in R_{xy}\}|.
$$
Here $a_{ej}$ is defined for $e\subset V_i$ and $j\ne i$. Missing pairs have empty lists. Use the following hypotheses, with sums over all admissible indices.
$$
\begin{aligned}
\sum_e |R_e|&\le C mH^3,\\
\sum_{e,j}a_{ej}^2&=o(mH^4),\\
\sum_{i,x,z} d_i(x,z)^2&=o(mH^4).
\end{aligned}\tag{1}
$$
The constant $C$ is fixed. The last two bounds hold, for example, if both maxima are $o(H)$ and the first bound holds. They allow larger individual entries as well.

**Theorem.** Under (1), for every fixed $h\ge2$ and $\epsilon>0$ there is a blue clique taking $h$ vertices from at least $(1-\epsilon)m$ groups, for all sufficiently large parameters. The same conclusion holds if each little-oh ratio is below a sufficiently small positive constant depending on $C,h,\epsilon$ and $H$ is sufficiently large. The proof gives this uniform version, or it follows by taking a sequence of failures with tolerances tending to zero.

In particular, if $m\ge c t$ for a fixed $c>0$, take $h>2/c$ and $\epsilon=1/2$ to get a blue $t$-clique. Section 4 explains the consequence for near-minimum covers and for the separated families in arbitrary covers. We can even remove a class of concentrated assignments before applying (1), at a fixed loss in group count.

## 2. Selecting compatible choices in a graph

We first prove an auxiliary graph statement. Its vertices are partitioned into $m$ independent classes of $N$ choices each. Call a class represented if we choose one of its vertices. Assume $N\to\infty$, and that for a fixed $D$ the graph has

* at most $DmN^2$ edges,
* at most $\delta mN^3$ triangles, and
* at most $\delta N$ neighbors of any vertex in any one class.

Here $\delta\to0$. We claim that for each fixed $0<\epsilon<1$ there is an independent set representing at least $(1-\epsilon)m$ classes. We choose at most one vertex per represented class.

### One round

Choose an integer $M>100(D+1)/\epsilon$ and an integer $J\ge32M\ln(4/\epsilon)$. Start with $n_0=N$. At round $j=0,\ldots,J-1$ use
$$
n=n_j,\quad q=1/(Mn),\quad s=(1-q)^{Mn},\quad n_{j+1}=sn.
$$
These are deterministic real thresholds. For large $N$ we have $s\ge1/4$ in every round, since $Mn\ge2$ and $(1-1/u)^u$ increases for $u\ge2$. Thus $n_j\ge4^{-J}N$. Active classes have at most $2n$ choices, with rounding handled below.

Prune one vertex at a time while its current degree exceeds $Mn$. Write $R_j$ for the number pruned. Abandon any active class now below $n/2$ choices. In the remaining graph activate each vertex independently with probability $q$. Commit an activated vertex if it is the unique activation in its class and none of its neighbors activated. Remove each committed class. Each nonabandoned active class has conditional commitment probability at least
$$
\frac{n}{2}q(1-q)^{(M+2)n}\ge\frac1{32M}.
$$
Indeed summing over its possible unique activations gives the first bound and $s^{1+2/M}\ge1/16$ gives the second.

For every remaining choice $x$ of degree $d(x)$ after pruning and abandonment, retain it if none of its neighbors activated and a private independent coin with success probability $(1-q)^{Mn-d(x)}$ succeeds. Define this indicator $\xi_x$ even in committed classes for accounting. Only uncommitted classes continue, trimmed if necessary to at most $\lfloor2sn\rfloor$ choices. The committed choices are mutually compatible, and no later choice can conflict with them.

### Edge losses

Conditional on the graph just before activation, $\mathbb E\xi_x=s$. For distinct $x,y$ with $b(x,y)$ common neighbors,
$$
\operatorname{Cov}(\xi_x,\xi_y)
=s^2((1-q)^{-b(x,y)}-1)\le4s^2 q b(x,y).
$$
This uses $(1-q)^{b(x,y)}\ge s\ge1/4$ and Bernoulli's inequality. Write $E_j$ for the number of edges before the round. Sequential pruning removed at least $MnR_j$ edges. Summed over the remaining unordered edges, the common-neighbor counts equal three times the triangle count. Since later trimming or removal only decreases the number of surviving edges,
$$
\mathbb E\left[\frac{E_{j+1}}{n_{j+1}^2}\ \middle|\ \text{start of round}\right]
\le\frac{E_j}{n^2}-\frac{M R_j}{n}
+\frac{12\delta mN^3}{M n^3}.
\tag{2}
$$
Use a deterministic tie rule in pruning. As $J$ is fixed, the sum of the last terms is at most $m$ for all sufficiently small $\delta$. Telescoping yields
$$
\sum_{j<J}\mathbb E[R_j/n_j]\le (D+1)m/M.
$$

### Losses within classes

In a class $U$ present at activation let $Y_U=\sum_{x\in U}\xi_x$. Then
$$
\operatorname{Var}Y_U\le2n+8s^2\delta N n.
$$
Indeed the sum of common-neighbor counts over ordered distinct pairs of $U$ is at most $\sum_z |N(z)\cap U|^2\le\delta N\sum_{x\in U}d(x)\le2\delta N M n^2$. Apply the covariance bound. Thus $\mathbb E\bigl|Y_U-s\cdot |U|\bigr|/(sn)=o(1)$ uniformly, where the absolute deviation is taken from $s$ times the class size. Its bound can be made at most $\epsilon/(20J)$.

Track the deficit $(1-|U|/n)_+$ of each class. It starts at zero. Pruning raises it by at most the fraction pruned relative to $n$. A continuing class gains at most the absolute deviation divided by $sn$. Trimming to $\lfloor2sn\rfloor$ never causes a deficit. Charge abandoned classes their final deficit, greater than $1/2$, and discard any deficit of committed classes. Summing and taking expectations gives at most
$$
2m\left((D+1)/M+\epsilon/20\right)<\epsilon m/2
$$
abandoned classes in expectation. The expected number still active after $J$ rounds is at most $m(1-1/(32M))^J\le\epsilon m/4$. Hence some outcome commits at least $(1-\epsilon)m$ classes, proving the graph statement.

## 3. Why the two counts suffice

For each group take as choices its internally blue $h$-subsets. Even a fixed positive proportion of all $h$-subsets per group will suffice, provided they are internally blue. Such a proportion is always available by averaging over sets of size $R_3(26,h)$, as the 26-test excludes a red 26-clique. Throughout this proof implied constants can depend on that proportion, $h$ and $C$.

Join choices $X,Y$ in distinct groups if some pair in $X$ sends to some vertex in $Y$ or conversely. Write $X\to Y$ for the first relation, allowing both directions. We also join any choices with a crossing $G$-edge between them. A selection of pairwise nonadjacent choices from distinct groups gives a blue clique. There is no crossing graph edge, so the only possible mixed red triple would be assigned to the repeated pair and create an adjacency.

### Keeping typical choices

For a choice $X$ put
$$
\begin{aligned}
L(X)&=\sum_{e\subset X}|R_e|/H,
& O(X)&=\sum_{e\subset X,j}(a_{ej}/H)^2,\\
J(X)&=\sum_{z\in X}\sum_{i:\,z\notin V_i}\sum_{x\in V_i}d_i(x,z)/H^2,
& I(X)&=\sum_{z\in X}\sum_{i:\,z\notin V_i}\sum_{x\in V_i}d_i(x,z)^2/H^3 .
\end{aligned}
$$
The sums over $e$ here and below are over pairs. Choose a group uniformly then a uniform allowed choice inside it. The means of $L,J$ are bounded, and those of $O,I$ tend to zero. Indeed a specified pair has inclusion probability $O_h(1/H^2)$ in its group, and a point has probability $O_h(1/H)$, with constants also allowing the fixed positive proportion. Apply (1) and $\sum d_i(x,z)=2\sum_e|R_e|$.

Each crossing graph edge creates at most $O(H^{2h-2})$ adjacencies. In total these give $o(mH^{2h})$ adjacencies. Thus almost all choices have $o(H^h)$ neighbors of this extra kind, uniformly after choosing a slowly vanishing cutoff.

Given any $\rho>0$, take a sufficiently large fixed $A$ and a sufficiently slowly vanishing threshold $\eta$. By Markov's inequality, after discarding at most $\rho m$ groups, we can keep a fixed positive proportion of all $h$-subsets in each remaining group with
$$
L(X),J(X)\le A,\qquad O(X),I(X)\le\eta,
$$
and at most $\eta H^h$ extra neighbors. For example, make the overall failure fraction smaller than $\rho/2$ and discard groups losing more than half their choices. Equalize class sizes by keeping $N=\lfloor c_0H^h\rfloor$ choices in each remaining group for a sufficiently small fixed $c_0>0$.

### Degrees and triangles

The outdegree of $X$ is $O(N L(X))$, by summing the number of choices containing a prescribed target point. Its indegree is $O(N J(X))$ by counting choices containing a prescribed source pair. Both are $O(N)$. Within any single other group the outgoing count is $O(N\sqrt{O(X)})$ by Cauchy–Schwarz over the bounded number of pairs in $X$. Similarly the incoming count is $O(N\sqrt{I(X)})$ by Cauchy–Schwarz over $z\in X$ and the $H$ possible source endpoints. Thus all local degrees are $o(N)$.

Triangles using an extra adjacency from a crossing graph edge number $o(mN^3)$ since there are $o(mN^2)$ such adjacencies and the maximum degree is $O(N)$. Every remaining triangle has a directed two-edge path $X\to Y\to Z$ with adjacent endpoints. Indeed choose one available direction on each of its three edges.

Fix ordered adjacent endpoints $X,Z$. Put $U_X=\bigcup_{e\subset X}R_e$, so $|U_X|\le AH$. For a possible point $y\in U_X$ in the middle group $V_i$ define
$$
f(y)=\sum_{z\in Z}\left(\frac{d_i(y,z)}{H}
+\frac{\sum_{x\in V_i}d_i(x,z)}{H^2}\right)
$$
when $V_i$ differs from the group of $Z$, and put $f(y)=0$ otherwise. For fixed $y$, at most $O((N/H)f(y))$ choices $Y$ contain $y$ and send to $Z$. To verify this, count $h$-sets containing $y$ with a sending pair that uses $y$ and then with a sending pair avoiding $y$. These require one and two further specified points respectively. For $h=2$ the second case is empty.

Summing $f(y)^2$ over $y$ gives at most $O(H I(Z))$ by Cauchy–Schwarz over the $h$ terms and the inequality $(\sum_x d_i(x,z))^2\le H\sum_x d_i(x,z)^2$. Every admissible $Y$ must contain some point of $U_X$. Thus the total number of middle choices is at most
$$
O\left(\frac NH\sqrt{|U_X|H I(Z)}\right)=o(N).
$$
There are $O(mN^2)$ adjacent endpoint pairs. This proves the triangle bound, so Section 2 applies. Taking $\rho$ and the graph lemma's error each smaller than $\epsilon/3$ proves Section 1.

## 4. Consequences for the covering graph

**Combining the rules.** In a given family one may first set aside forward and reverse incidences as in [the label argument](TwoWay.md#2-the-selection-on-separated-groups), provided each pair sends forward to at most $r$ groups and each vertex receives reverse from at most $r$ groups. Only the other incidences have to satisfy (1). In this version we obtain $h$ vertices from at least $(1-\epsilon)m/(3r+1)^2$ groups.

Here is the additional detail needed to preserve many choices. Put $b=3r+1$. With the other labels fixed, use the same missing-label coloring of pairs. Every subset of size $F=R_3(26,R_2(h,\ldots,h))$, with $b$ graph colors, contains a blue $h$-set of one missing label by first finding an internally blue subset. Averaging over $F$-sets gives at least a $1/\binom Fh$ fraction of all $h$-sets of this kind. Choose the most frequent label before exposing the group's own label. It supplies a fraction at least $1/(b\binom Fh)$. Retain the common-label successes as before, with all choices for that label. They have no conflicts of either set-aside kind. Since a fixed fraction of the groups remains, (1) and the crossing-edge condition still hold on restriction. Apply Section 3.

**Near the minimum covering density.** Suppose $t\to\infty$, $s=n/(t-1)\to\infty$ and $|G|\le(1+o(1))n(s-1)/2$, where $|G|$ counts edges. If there is no blue $t$-clique, minimum-degree neighborhood deletion gives a partition with sizes $c_i$, count $k\le t-1$, and $b_i$ edges from part $i$ to later parts. The centers are independent. The [elementary graph identity](Tags.md#4-near-equality-in-the-graph-count) gives
$$
\sum_i(c_i-s)^2+\sum_i b_i
\le 2|G|+n-2sn+ks^2=o(ns)
$$
where the upper estimate uses $k\le t-1$. The same identity implies $k=(1-o(1))t$. Discarding atypical parts and trimming the rest to a common size leaves $m=(1-o(1))t$ groups with $H=(1-o(1))s$ and $o(mH^2)$ crossing edges. Thus for any fixed bound on average external load in units of $H$, at least one of the two square sums must be bounded below by a fixed positive multiple of $mH^4$. Otherwise use $h=2$ and $\epsilon=1/4$ in Section 1. This conclusion holds even for assignments chosen after the trimming.

**Arbitrary sparse covers.** If $G$ has density at most $K/t$, $n\ge2^{t^2}$ and the blue clique is absent, [Separated](Separated.md#1-result) gives internally blue separated groups with $m\ge t/(2K)$ for each sufficiently large fixed $H$. One may let $H$ grow sufficiently slowly by a diagonal choice. Take $h>4K$. For every fixed $C$, every such family with sufficiently large $H$ must either have total external load greater than $CmH^3$ or a square sum of order at least $mH^4$ with constant depending on $K,C$. The same obstruction applies to the remainder after the bounded forward and reverse rules, with $h>4K(3r+1)^2$.

This is a condition on the lists **inside the family**. An average across the whole host need not control their distribution on the selected vertices.

## 5. One point per group can still destroy the gain

The following example is related to the [grid of Cooper and Mubayi, Section 2](https://arxiv.org/pdf/1312.0813#page=2). We allow either order of the two rows. This gives an exact clique size for rectangular grids.

Take $m$ rows with one vertex of each label $1,\ldots,H$ in each row. Let $G$ consist of the row cliques. A pair of labels $x<y$ in one row gives red with precisely the vertices of label $x$ in other rows. All other triples are blue. All fourteen tests hold because the red triples are a subset of those in [the two-class rule](Loads.md#2-almost-all-vertices-can-complete-every-covering-edge-in-red).

The largest blue clique has size exactly $m+H-1$. In each occupied row set aside its largest chosen label. Every remaining label is less than $H$ and cannot occur in another occupied row, since it would complete a red triple with its row maximum. There are at most $H-1$ such remaining labels in total. Conversely take all of one row and label $H$ everywhere else.

For any fixed $K>1$ take $m=\lceil t/K\rceil$ and $H=t-m$. The graph has density less than $1/m\le K/t$ and there is no blue $t$-clique. Each pair sends to just **one vertex per other row**, and each outside vertex receives from at most $H-1$ pairs of a given row. The total load is $m\binom H2(m-1)=O_K(mH^3)$ and the first square sum equals the same quantity, which is $o(mH^4)$. But
$$
\sum_{i,x,z}d_i(x,z)^2\ \ge\ m(m-1)\sum_{x=1}^H(H-x)^2=\Theta_K(mH^4),
$$
using outside vertices of exactly the same label as the fixed endpoint. This is the second concentration mechanism. The example has only $\Theta_K(t^2)$ vertices. It demonstrates a limitation on the family of groups. The exponential host size lies outside this example.

## 6. Verification

[Lean](Erdos161Diffuse.lean) checks the covariance inequality, the local square estimate, the edge-potential and deficit steps, the final loss bound, the Cauchy–Schwarz estimate for paths, and the grid clique upper bound in the row model. It also checks finite parts of [the two-direction argument](TwoWay.md). The probabilistic construction, translations to the coloring and asymptotic statements are written proofs.

After building Erdos161Loads.olean, run

~~~sh
lake env lean -o Erdos161Diffuse.olean Erdos161Diffuse.lean
~~~

Neither the [local Ramsey assertion](Cover.md#1-statements-and-quantifiers) nor the full triples endpoint is resolved here.
