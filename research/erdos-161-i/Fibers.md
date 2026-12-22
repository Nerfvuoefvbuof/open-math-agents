# Expanding one complete group

Here is a restriction at the [smaller size](Boundary.md) itself. Suppose the omitted triples of both first-price optimizers are exactly the triples within disjoint groups of fourteen, and the two-price omission counts are at equality. Then **one group can be replaced by a monochromatic set of linear size in the opposite color while retaining the other groups and all the required cross triples**. There are many such configurations. This rules out equality when sufficiently large expansions are absent. Whether they can be excluded in general remains open.

## 1. Statement

Take $14\mid T$, $T$ tending to infinity, $A=aT^2+O(1)$ for fixed $a>0$, $N\ge2^A$ and
$$
K=2^w=T/7+c,\qquad s=(A-w)/78
$$
for fixed $c$. The proof uses the [cost](Bands.md#1-statement) directly and also applies to real prices. The original smaller size has $c=4$. Assume that in each color $b$ there is a first-price optimum on all $T$ positions whose omissions are precisely the within-group triples on $q=T/14$ groups of 14. No condition on individual local tests is needed.

Replace one fixed group by $r$ positions, leaving $T-14+r$ positions in total. Let $p_b(r)$ be the probability, on a uniform injection into the same host, that **every** triple has the following prescribed color.

* Inside any group, including the enlarged one, the color is opposite to $b$.
* Every triple meeting two or three groups has color $b$.

The enlarged configuration need not itself be an optimizer. Define
$$
m_b=\max\big(\{0\}\cup\{14\le r\le T:p_b(r)\ge T^{-20T}\}\big).
$$
The choice of original group is immaterial by symmetry of the labeled pattern. Let $x,y$ be any subsequential limits of $m_{\rm red}/T,m_{\rm blue}/T$ along a common subsequence. Then
$$
0<x,y\le 2/3,\qquad
\boxed{\frac{13}{14}\left(\frac1x+\frac1y\right)\le c+\frac{51}{25}.} \tag{1}
$$

If also $5h_{2s}=52T$ in both colors, then $x,y\le8/15$. In particular at $c=4$,
$$
\min(x,y)\ge\frac{2600}{12037}>0.216,\qquad
\max(x,y)\ge\frac{325}{1057}>0.307.
\tag{2}
$$
Thus for all large $T$ each pattern admits an expansion to at least $0.216T$ vertices, with at least one reaching $0.307T$. The probability threshold refers to the whole enlarged configuration. The two configurations may occur on different vertex sets.

More generally the first-price hypotheses alone require $c\ge39/14-51/25=261/350$. With both prices at equality,
$$
c\ge 195/56-51/25=\frac{2019}{1400}.
\tag{3}
$$
The [overlapping construction](Overlap.md) gives a conditional comparison at $c>83/56$, leaving a difference of $1/25$ between the two constants.

## 2. Upper bounds on the expansions

A successful expansion in color $b$ gives a clique of size $r$ in the opposite color with probability at least $T^{-20T}$ when restricted to its large group. The pattern requiring just that clique is available to the opposite optimizer for cost at most
$$
A(T-r)+20T\log_2 T.
$$
At the first price the opposite optimum costs at least $26sT$, giving $r/T\le2/3+o(1)$. With the stated second-price counts, the opposite optimum at $2s$ costs at least $26sT+s(52T/5)$ by using it as a competitor at $s$. This gives $r/T\le8/15+o(1)$.

## 3. A graph for each replacement fiber

Fix a target color $b$. Use the uniform distribution on the exact survivor family $Y$, where all omissions have the opposite color. Write $X$ for all survivors and $D=(N-T+1)(1-26T2^{-s})$. By [the projection estimate](Capacity.md#3-updating-one-position),
$$
|Y|\ge(1-26T2^{-s})|X|,\qquad
\mathbb E\,|A_i|^{-1}\le K/D.
\tag{4}
$$
Here $A_i$ is the set of values that can replace coordinate $i$ with all others fixed, remaining in $Y$. We will use $|Y|\ge(D/K)^T$. Indeed, by the entropy chain rule, the entropy of a uniform exact tuple is at least the sum of the coordinate entropies conditioned on all other positions. Each is $\mathbb E\log_2|A_i|\ge\log_2(D/K)$ by (4).

Hold the other $T-1$ entries fixed and let $B$ be the group containing $i$. On the $M=|A_i|$ possible values put an edge between distinct $v,z$ if $\{v,z,u\}$ has color $b$ for **every** entry $u$ outside $B$. Denote this simple graph by $G$. A clique in $G$ can replace the whole group as far as all cross triples are concerned. The individual requirements with two entries outside $B$ follow from membership in $A_i$. The pair requirements with one entry outside follow from the graph edges.

If every survivor is exact, any 14-clique in $G$ must have all its internal triples opposite to $b$. When nonexact survivors are allowed we will discard a negligible error in the sampling argument below.

Use the symmetric array
$$
L_{vz}=\begin{cases}1&vz\text{ is an edge of }G,\\14&\text{otherwise, including }v=z.\end{cases}
$$
Fix an exact tuple and a proposed vertex $z$. Sum $L^{(i)}_{x_i z}$ over all coordinates $i$ for which $z\in A_i$, using the graph for each individual fiber. The sum is at most **14**. In fact all such coordinates must be in a single group by [the twin argument](Capacity.md#3-updating-one-position). If there are at least two of them, every contributing term equals one. For a given $i$ use another qualifying position $j$ to see that $z$ and $x_i$ are distinct and form the right color with every outside entry. If there is just one qualifying coordinate its term is at most fourteen.

## 4. Sampling and the number of nonedges

Fix a constant $\alpha\in(0,1)$ strictly above the subsequential limit for color $b$, and put $r=\lceil\alpha T\rceil$. Then $p_b(r)<T^{-20T}$ eventually. In each fiber consider a probability distribution $\nu$ on $A_i$ whose largest atom is at most $60/M$. It may depend on all the fixed entries. Count a repeated vertex as a nonedge. Except on a set of fibers of probability $o(1/T)$ under the uniform exact tuple, two independent draws from $\nu$ have nonedge probability at least $1/r$.

To see this, discard $M<N/T^4$, of probability $O(T^{-3})$ by (4). In each remaining fiber sample $T^4$ independent vertices from $\nu$. We bound the probability that the resulting graph on sample indices contains an $r$-clique.

For the ordered tuple $u$ outside $B$, its probability under the uniform exact law is at most $N^{14}/|Y|$. For any $l$ specified sample indices, any prescribed list of their values has conditional probability at most $(60T^4/N)^l$, also when averaging over the other fixed entries on the event of a retained fiber. The number of ordered lists of $u$ and $r$ values realizing the desired expansion is at most $N^{T-14+r}p_b(r)$. Hence by a union bound the probability of sampling such an expansion in a retained fiber is at most
$$
T^{4r}(60T^4)^r\frac{N^T}{|Y|}T^{-20T}=o(T^{-4}),
$$
using $N^T/|Y|\le(NK/D)^T\le T^{2T}$ for large $T$.

An $r$-clique failing the expansion must contain an internal triple of color $b$. Any fourteen of its vertices containing this triple, together with $u$, give a nonexact survivor. There are at most $|X|-|Y|$ such ordered patterns. The same union bound with 14 sample indices gives at most
$$
T^{56}(60T^4)^{14}\frac{|X|-|Y|}{|Y|}=o(T^{-4}).
$$

By Markov's inequality, outside a further set of fibers of probability $o(T^{-2})$, the conditional probability of an $r$-clique in the sample is at most $T^{-2}$. In a graph on $h$ vertices with no $r$-clique the fraction of ordered nonedges including the diagonal is at least $1/(r-1)$. Indeed, if $d_i$ counts nonneighbors including self, retain each vertex preceding all its other nonneighbors in a random order. The retained set is a clique, so $\sum 1/d_i\le r-1$ and $\sum d_i\ge h^2/(r-1)$. For our sample, taking expectations and allowing for its $1/T^4$ diagonal fraction proves the claim since $(1-T^{-2})/(r-1)-T^{-4}\ge1/r$ for large $T$.

## 5. More weight for replacements that have only one possible position

Choose positive numbers $t_v$ so that $P_{vz}=t_v L_{vz}t_z$ has row sums one. For existence minimize
$$
\frac12\sum_{v,z}L_{vz}e^{u_v+u_z}-\sum_v u_v.
$$
This continuous function tends to infinity when $\max_v |u_v|\to\infty$, as seen by keeping only the diagonal in the first sum and bounding each $7e^{2u_v}-u_v$ below. At a minimum the derivative equations give the desired row sums with $t_v=e^{u_v}$. Use the same choice for the entire fiber. By symmetry the transition matrix $P$ preserves its uniform law.

Write $S=\sum_v t_v$ and $W$ for the ordered nonedges including the diagonal. The equations give
$$
\frac1{14S}\le t_v\le\frac1S,\qquad
M=S^2+13\sum_{(v,z)\in W}t_v t_z.
$$
The quantity relevant to a transition is
$$
\sum_{v,z}\frac{P_{vz}^2}{L_{vz}}
=\sum_{v,z}P_{vz}t_v t_z
\le\sum_v t_v^2=1-e,\qquad
e=\frac{13}{S}\sum_{(v,z)\in W} t_v^2 t_z.
\tag{5}
$$
Here the inequality is $2t_v t_z\le t_v^2+t_z^2$, and the last identity follows by multiplying each row equation by $t_v$ and summing. In particular $e\ge0$.

Apply Section 4 to $\nu(v)$ proportional to $t_v^{3/2}$, which has largest atom at most $14^{3/2}/M<60/M$. In the retained fibers, symmetry, arithmetic-geometric mean and convexity give
$$
\sum_W t_v^2t_z\ \ge\ \sum_W(t_vt_z)^{3/2}
\ \ge\ \frac1r\left(\sum_v t_v^{3/2}\right)^2
\ \ge\ \frac{S^3}{rM}.
$$
Consequently, putting $u=S^2/M$, we have $13u\le re$. Also $1-u\le14ue$ by the lower bound on $t_v$. Since $u\le1$, these give
$$
e\ge\frac{13}{r+182}.
\tag{6}
$$

On discarded fibers **skip the update**. Use $P=0$ there when computing the active proposal law and allocate the unused probability to holding the state fixed. Being discarded depends only on the fixed entries. Each resulting step therefore preserves the uniform exact law.

Define the unnormalized active proposal law in this color by
$$
f_x(z)=\frac1{14}\sum_{i:z\in A_i(x)}P^{(i)}_{x_i z}.
$$
Its mass is at most $q=T/14$, with expected shortfall $o(1)$ by Section 4. By the weight bound at the end of Section 3, Cauchy–Schwarz gives
$$
\sum_z f_x(z)^2
\le \frac1{14}\sum_i\sum_{z\in A_i(x)}
\frac{(P^{(i)}_{x_i z})^2}{L^{(i)}_{x_i z}}.
$$
Conditioning on all but coordinate $i$ gives uniform $x_i$ on $A_i$. Thus (5) and (6) bound the corresponding average in each retained fiber by $(1-13/(r+182))/M$, and the discarded fibers contribute zero. Using (4) we have
$$
\mathbb E\sum_z f_x(z)^2\le q\frac K D\left(1-\frac{13}{r+182}\right).
\tag{7}
$$

## 6. How much the two laws can overlap

Use the construction in both colors. Let $R=2q=T/7$. In a paired red and blue state denote the laws by $f,g$ and put $o=\sum_z\min(f(z),g(z))$. The actual active probabilities are $f/R$ and $g/R$, with all remaining probability held idle.

Any common vertices of the two tuples have an important property. Every triple of common vertices belongs to one group on exactly one side, by exactness. For $m\ge3$ common vertices, all $m$ therefore lie in a **single group** on one side, with no three in a group on the other. Indeed, if two lie in different red groups, every third common vertex must lie in the same blue group as that pair. Otherwise all are in one red group. In particular $m\le14$.

Couple the active proposals to agree at vertex $z$ with probability $\min(f(z),g(z))/R$. Pair all residual active proposals with an idle step on the other side. This is possible because the two active masses sum to at most $R$ before division. Sample the individual coordinates conditional on each active draw with their prescribed laws.

We have the following bounds on $o$.

* If $m=2$, then $o\le2$. Indeed if either side updates in one of the groups containing both common vertices, it uses mass at most one per such group. If both sides have such a group, a common draw outside both is impossible. If only one side has such a group, a common draw outside it would have to remove an old common vertex on the other side, costing at most $2/14$. If neither side has such a group, at least one old common vertex must be removed, costing at most $4/14$.
* If $m=3$, then $o\le15/14$. Suppose the central group is red. An agreement outside that group must update a blue slot leaving the other two old common vertices in a single blue group. Only the singleton in a split into two and one can do that. Its mass is at most $1/14$.
* If $m\ge4$, then $o\le1$. A common draw outside the central group would leave at least three old common vertices, including two in different groups on the other side. Together with the new vertex these two would give a triple in neither group system.

Use a nondecreasing function $F$ on intersection sizes with $F(0)=0$ and successive slopes $d_m=F(m+1)-F(m)$, in order starting at $m=0$,
$$
(1000,1000,633,302,153,90,58,38,24,11,0,0,0,0,0)/1000.
$$
Take a coupling of the uniform exact laws maximizing $\mathbb E F(m)$, which exists by compactness. Let $G$ be $R$ times the expected change of $F$ conditional on the current paired state. For $d_{-1}=1$,
$$
G\ge d_m o-\frac m7d_{m-1}.
$$
Indeed an agreement adds a common vertex beyond all the untouched ones. Count one possible loss for every chosen coordinate carrying an old common vertex. The scaled expected number of losses is at most $2m/14$. A solitary update can lose at most one. For a matched pair with two possible losses, the net change in intersection size is at worst minus one, and $-d_{m-1}\ge d_m-2d_{m-1}$. The cases of zero or one possible loss follow from the same monotonicity of the slopes.

The displayed bounds on $o$ give $(1-d_m)o+(m/7)d_{m-1}\le51/50$ for all $0\le m\le14$. This is a finite table check. Therefore $o\le G+51/50$. Both marginals are preserved, so maximality gives
$$
\mathbb E o\le51/50.
\tag{8}
$$

## 7. Combining the bounds

Let the two expansion cutoffs in Section 4 be $\alpha>x$ and $\beta>y$ with both below one, and let $r=\lceil\alpha T\rceil$, $r'=\lceil\beta T\rceil$. Write $\delta$ for the combined inactive mass subtracted by the discarded fibers, so $\mathbb E\delta=o(1)$. The sum of the pointwise maxima of $f,g$ is $R-\delta-o$. Consequently
$$
R^2-2R(\delta+o)\le(R-\delta-o)^2
\le N\sum_z\big(f(z)^2+g(z)^2\big).
$$
Take expectations and apply (7) and (8). After division by $R$ this gives
$$
R-\frac{51}{25}-o(1)\le
\frac{NK}{D}\left(1-\frac{13}{2}\left(\frac1{r+182}+\frac1{r'+182}\right)\right).
$$
Since $NK/D=T/7+c+o(1)$, taking limits gives
$$
\frac{13}{14}\left(\frac1\alpha+\frac1\beta\right)\le c+\frac{51}{25}.
$$
Letting the cutoffs decrease proves positivity and (1). The upper bounds in Section 2 now imply (2) and (3).

The argument also shows the effect of additional separation. If all exact red tuples are confined to one set of vertices and all exact blue tuples to a disjoint set, then $o=0$ throughout. In that case the right side in (1) becomes $c$. At $c=4$ one expansion must then reach $(13/28-o(1))T$, and both must reach $(104/253-o(1))T$ under the two-price counts.

## 8. Verification and limits

[Lean](Erdos161Fibers.lean) checks the potential table, its numerical drift implication, the symmetric matrix energy inequality, the scalar estimate (6) and the constants from (1). The graph construction, sampling, scaling, coupling and asymptotic arguments are written proofs. After building `Erdos161Boundary.olean`, run

```sh
lake env lean -o Erdos161Fibers.olean Erdos161Fibers.lean
```

The six axiom checks use at most `propext`, `Classical.choice` and `Quot.sound`. These bounds still allow the [conditional example at the smaller size](Boundary.md), where a single group has $T/2$ available tags. No claim is made here that the required base colorings exist.
