# One small target set for all pairs of a large clique

**Partial result for Erdős 161(i).** In the [local Ramsey question](Cover.md#1-statements-and-quantifiers) a red triple must have a pair in a graph $G$ of density at most $K/t$. A difficulty is that its third point may depend arbitrarily on the pair. The absence of a blue $t$-clique forces a single set of size $O(t)$ that works for **all pairs** of a much larger clique. The [return argument](Returns.md) further limits red triples going back from these targets.

## 1. Statement

Fix $K>0$ and a positive integer $r$. Let $t$ be sufficiently large and $n\ge 2^{t^2}$. Suppose $G$ covers all red triples, has density at most $K/t$, and there is no red 26-clique. The last hypothesis follows from the 26-point test. Suppose also that **there is no blue $t$-clique**.

There are constants $c>0$ and $C,Q$ depending only on $K,r$, a set $U$ of at least $n^c$ points and disjoint groups $S_1,\ldots,S_d$ outside $U$ such that

* $d\le Ct$, $1\le |S_j|\le Q$, and there is no $G$-edge between distinct groups or from $U$ to their union $S$.
* For every pair $xy$ in $U$, at least $r+1$ different groups contain a point $z$ with $xyz$ red. Each such triple is forced onto $xy$. In particular $U$ is a clique in $G$.
* One may also require separation in an arbitrary prescribed auxiliary graph of density at most $L/t$, allowing the constants to depend on $L$. Use the union graph for separation. The source pairs are still edges of the original $G$.

The groups and their union are chosen only once. For any $xy$ the $r+1$ receivers can be taken pairwise nonadjacent. Thus for instance one cannot have every pair on every such $U$ sending only into a bounded number of graph cliques in $S$. For the application to reciprocal patterns we can forbid many proposed explanations for the red triples **after** seeing $U,S$.

## 2. Counting separated tuples

We give details with the auxiliary graph already included in the separation graph, increasing $K$ if necessary. Write $P=2(K+1)$ and $m=\lfloor t/(3P)\rfloor$. Choose the following constants in order.

1. Put $b=r+1$ and fix an integer $h>12Pb^2$.
2. Set $H=R_2(h,\ldots,h)$ with $b$ colors. This is the number of vertices we will commit at one step.
3. Fix $Q\ge 10(H+1)$, an integer. Temporary groups are ordered $Q$-tuples of distinct vertices. No color condition is imposed inside them.

Initially the number $M_m$ of ordered families of $m$ such groups that are disjoint and separated by the graph is at least
$$
M_m\ \ge\ \tfrac12(n/T)^{mQ},\qquad T=\lceil t^a\rceil \tag{1}
$$
for a sufficiently large fixed $a$. Indeed sample $T$ points without replacement. With probability at least $1/2$ their induced graph has density at most $P/t$. Apply the [polynomial-sample group construction](TwoWay.md#3-obtaining-the-groups-with-only-a-polynomial-sample) through the extraction of the groups. Use group size $Q$, no forbidden graph and no removed triples. For clarity, the extraction uses only the independence bound $<t$ for the separation graph, which holds throughout since an independent $t$-set would be blue. In that proof the reciprocal of the looped density drops by at most $1.2$ per step, the sum of squared weights stays $O_{Q,P}(1/T)$, and a candidate cell has size at least a constant times $Tt^{-2l}$ for fixed $l$. This suffices for $m$ steps with $a$ large, since only a constant number of candidates is needed at each step. Every fixed family lies in the sample with probability at most $(T/n)^{mQ}$, proving (1).

## 3. Exchanging a temporary group for a committed one

Maintain $j$ committed groups, each internally blue of size $H$. For $0\le l\le m$ let $M_l$ now count ordered families of $l$ temporary groups satisfying the following conditions together with the committed groups.

* All groups are disjoint and separated.
* Every pair in a committed group hits at most $r$ **other groups**, counting both kinds. Here a hit means forming a red triple with at least one point in that group.

In particular $M_0=1$ when the commitments alone are valid. This condition is preserved by forgetting temporary groups. Use the potential
$$
\Phi=\max_{0\le l\le m,\ M_l>0}\{\log_n M_l-lQ/2\}.
$$
Initially $\Phi\ge 2mQ/5$ by (1). While $\Phi>0$ take a maximizing $l\ge1$. By comparison with $l-1$ we have $M_l\ge n^{Q/2}M_{l-1}$.

Fix a valid suffix of length $l-1$. Call a vertex admissible if inserting it as a singleton first temporary group gives a valid family. Write $V$ for all such vertices. A first group is valid exactly when all its distinct entries are in $V$. Indeed, for a previously committed pair, if the other groups already use up its $r$ hits, no inserted point can be a hit. If there is slack, the whole new group costs at most one. This holds for groups of **any** size.

Suffixes with $|V|<n^{2/5}$ account for at most
$$
M_{l-1} n^{2Q/5}\le n^{-Q/10} M_l < M_l/2
$$
full families. Call the others large. For a large suffix ask whether $V$ contains an internally blue $H$-set $X$ such that each pair of $X$ hits at most $r$ groups among the committed groups and this suffix.

**If some large suffix fails**, form a graph on $V$ joining pairs hitting more than $r$ of those groups. It has no independent set of size $f=R_3(26,H)$, since any $f$ points contain an internally blue $H$-set. By $R_2(k,f)\le(k+f)^f$ this graph contains a clique $U$ of order at least $n^c$ for some fixed $c>0$. Take as targets just the previously committed groups and the suffix. They are separated from $U$ by admissibility. As long as $j\le m$ this proves Section 1 with at most $2m$ target groups.

**Otherwise every large suffix works.** There are at least $M_l/(2n^Q)$ such suffixes. Choose one valid $X$ for each. Among at most $n^H$ choices, some $X$ works for at least $M_l/(2n^{Q+H})$ suffixes. Commit that $X$. All these suffixes remain valid by the singleton observation and the new pairs' hit bound. The new potential is at least
$$
\Phi-Q/2-H-\log_n 2\ \ge\ \Phi-(Q/2+H+1).
$$
The maximum in its definition freely allows a new choice of temporary length at every step. The count for length $l-1$ alone proves this inequality.

Consequently $\Phi>0$ whenever $j\le m/2$, since the accumulated loss is then at most $3mQ/10$. Unless the asserted $U,S$ have already been found, we can commit at least $\lceil m/2\rceil$ groups. Forget the temporary groups. Each remaining pair hits at most $r$ other groups. The [missing-label argument](Spread.md#2-choosing-several-vertices-per-group) yields a blue clique of size at least $h\lceil m/2\rceil/b^2>t$. This contradiction proves Section 1.

## 4. Large red links away from graph neighbors

For a point $z$ let $L_z$ be the graph on points outside its closed graph neighborhood, joining $x,y$ when $xyz$ is red. Its edges are forced graph pairs. Call a clique of $k$ vertices in $L_z$ a set of $k$ leaves at $z$.

**One receiver.** In $U$ assign to each pair one red receiver in $S$. There are at most $D t$ colors for a constant $D$. Thus for some $z\in S$ we obtain at least
$$
k=\left\lfloor c_1 t/\log_2 t\right\rfloor
$$
leaves in $U$. Indeed the multicolor graph Ramsey bound for $d$ colors is at most $(d+1)^{dk+1}$ by successive pivots retaining the largest color class, and $\log_2|U|\ge ct^2$. Every pair of these leaves still has the other target groups guaranteed in Section 1.

More generally the proof needs only $\log_2 n\ge C_1 tk\log_2 t$ for $k\ge2$, by choosing $C_1$ large in terms of $K,r$. In (1) the sample is polynomial in $t$, so the initial potential estimate is unchanged. The other uses of the host size are the fixed-parameter Ramsey estimate on $V$ and the displayed multicolor bound.

**Many disjoint sets of leaves.** With constants depending on $K$, at least $n/2$ points each have at least $\lfloor n/(kt)\rfloor$ vertex-disjoint leaf sets of size $k$ for a sufficiently small $c_1$. Otherwise restrict to a set of at least $n/2$ failing points. At each take a maximal disjoint family of leaf sets in the restricted graph. Add graph edges from this point to every leaf in that family. This costs at most $n/t$ edges per point, so the new density is at most $10(K+1)/t$ for large $n$. In the new graph all the links outside closed neighborhoods have lost every $k$-clique by maximality. Apply the preceding more general bound with this larger density constant, taking $c_1$ small enough that the restricted host still meets the size requirement. This is impossible.

**Many common receivers.** For each fixed $0<\epsilon<1$ some
$$
k=\left\lfloor c_2\sqrt{t/\log_2 t}\right\rfloor
$$
leaves have at least $n^{1-\epsilon}$ common receivers, each nonadjacent to every leaf. Otherwise take a uniform induced sample of size $N=\lfloor n^{\epsilon/(2(k+1))}\rfloor$. There are at most $n^{k+1-\epsilon}$ ordered choices of leaves with one common receiver. Thus the expected number in the sample is at most $N^{k+1}n^{-\epsilon}=o(1)$. The sampled graph has density at most $2K/t$ with probability at least $1/2$. For small $c_2$ we have $\log_2 N\ge C_1 tk\log_2 t$ for the doubled density bound. The one-receiver conclusion on such a sample contradicts zero occurrences.

These deductions use no assumption on average red load or red-list overlap. A link clique only specifies triples containing its center. Its leaves need not be internally blue. The [next argument](Returns.md) controls how the leaves can receive red triples back, using the full numerical local tests.

[Lean](Erdos161Returns.lean) checks the group replacement rule, the small-fiber and pigeonhole bounds, the comparison with the shorter family and the potential budget. The counting construction and asymptotic deductions are written proofs.

