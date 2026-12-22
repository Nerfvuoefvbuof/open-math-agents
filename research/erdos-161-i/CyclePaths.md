# A local test for the entire cycle

An exact cycle could in principle profit from using different numbers of vertices in many consecutive parts. For the first-price integer score there is a way to settle that issue using just **one part at a time**. On exponentially large restrictions a test on at most 28 vertices per part bounds every choice of subsets around the whole cycle, with no limit on the total number chosen. The test uses arbitrary internal triple colors and source graphs. It does not show that the required restrictions are impossible.

## 1. Statement

Use the two first-price cost lower bounds and the [sparse exact template](Nine.md#1-result) on one directed cycle of $q=T/14$ parts $B_i$ of sizes at least $cN/T$, with at most $C_1N^3/T^3$ blue crossings. Indices are cyclic. The graph $G_i$ on $B_i$ consists of pairs making blue triples with every vertex of $B_{i+1}$. All other crossings are red.

All but $O_{c,C_1}(1)$ parts have subsets $W_i$ of size
$$
m=2^{\lfloor s/120\rfloor}
$$
with the properties below. If every $G_i$ has edge density at most $1/4000$, no parts need be discarded. Put $W_i=\varnothing$ for discarded parts. Write $H(v)=\binom v3$ and $f(v)=78v-H(v)$.

* On each nonempty $W_i$, the source graph has maximum degree at most $m/32$. Every red triple in $W_i$ contains a source edge. No $W_i$ contains a blue clique of size $\lceil 0.667T\rceil$, improved to $\lceil0.534T\rceil$ if the opposite second-price optimizer has $52T/5$ omissions.
* For every set of $v\le28$ vertices in one $W_i$, with $h$ blue triples and $e$ induced source edges, one has
$$
78v-h\le728+\min_{u\in\{0,\ldots,13\}}\big(728-f(u)+ue\big).
\tag{1}
$$
For instance at $e=30$ the choice $u=11$ gives $1093$. The endpoints $u=0,13$ only give $1456$ and $1118$.
* For **arbitrary** $X_i\subseteq W_i$ with $v_i$ vertices, $h_i$ blue triples and $e_i$ source edges, these local restrictions give
$$
\boxed{\sum_i (78v_i-h_i-v_{i+1}e_i)\le728q.}
\tag{2}
$$
Equality in (2) requires $\sum_i v_i\le14q=T$. At equality with $T$ entries, the cycle consists of single parts with fourteen entries and no source edges, and possibly consecutive pairs of parts with 28 entries followed by zero. In a 28-entry part every vertex belongs to exactly 78 internal blue triples.

When no part was discarded, equality at 14 entries per part is attained by choosing independent sets in the source graphs. On this restriction the local test is also necessary for the global integer bound, as shown in Section 4. These results concern the integer score $78z-h$ of a choice of vertices, with $h$ now the total number of blue triples. The actual first-price score also has the term $wz$ and an information cost.

## 2. Enforcing the local tests

Call a part bad if its graph density exceeds $1/4000$. Write $b$ for their number. As in [the sparse comparison](Nine.md#4-using-the-cycle-or-the-sparse-condition), $b=O_{c,C_1}(1)$ by counting the completions of graph edges. Put $J=2000b+1$. In each nonbad part take $U_i$ to be its vertices of degree at most $|B_i|/1000$. At least $3/4$ of the part remains by the degree sum. In any nonbad part up to fourteen uniform distinct entries of the entire part avoid the graph edges with probability at least $1-91/4000$.

Consider each $i$ with both $B_i$ and $B_{i+1}$ nonbad. Call it exceptional if for some $v\le28$ and some labeled specification of its blue triples and source edges violating (1), the probability of that specification on a uniform $v$-injection into $U_i$ is at least $2^{-s/2}$.

There cannot be $J$ disjoint consecutive pairs $(i,i+1)$ starting at exceptional indices. Otherwise use the specified pattern in each such $B_i$ and fill its successor by $u$ entries avoiding graph edges, choosing a minimizing $u$ in (1). In this pair omit the $h$ blue triples of the first part, all $H(u)$ triples in the second and the $ue$ blue crossings. The integer score contribution is at least $1457$ by the strict violation. There are no blue crossings from the second part to any next occupied part since its chosen vertices are independent in the source graph.

Leave the bad parts vacant. In all other unused parts use thirteen entries avoiding source edges and omit their internal triples. These each contribute $f(13)=728$. The total number of active slots is at most $13q+15J\le T$ for large $T$. Prescribing all part memberships and the restrictions to $U_i$ costs at most $O_c(T\log T)$ bits. Conditional on these memberships the injections in distinct parts are independent. The local specifications cost at most $Js/2$ bits and ordinary edge avoidance another $O(T)$ bits. Thus the actual first-price score is at least
$$
s(728q+J-728b)-Js/2-O_c(T\log T)>728sq+wT,
$$
contradicting the optimum bound since $J/2-728b\ge1/2$.

A greedy choice of disjoint consecutive pairs therefore bounds the number of exceptional indices by $3(J-1)$. Discard those indices, bad parts and their immediate predecessors. This discards at most $3(J-1)+2b$ parts, none if $b=0$.

## 3. Choosing the samples

Choose $W_i$ as a uniform $m$-subset of $U_i$ at each remaining index. By the preceding paragraph the chance of any violation of (1) is at most
$$
29q\cdot 2^{\binom{28}2+\binom{28}3}\,m^{28}\,2^{-s/2}=o(1).
$$
This counts loads, parts, labeled patterns and choices of sample indices. Specified indices in a random order have the required uniform injection law.

The maximum induced degree in every sample can be taken at most $m/32$. Conditional on one sampled vertex, the chance that any prescribed $j=\lceil m/32\rceil$ of the other entries are its neighbors is at most $500^{-j}$ by the degree cutoff and the size of $U_i$. A union bound over at most $(3m/j)^j$ choices, then over vertices and parts, gives $o(1)$.

For the blue-clique conclusion put $z=\lceil0.667T\rceil$ or $\lceil0.534T\rceil$ respectively. The information needed for a blue clique on $z$ host entries is at least
$$
26sT-A(T-z)
\quad\text{or}\quad
(26+52/5)sT-A(T-z).
$$
This follows by comparison at the corresponding price, using the [second-price lower bound](Fibers.md#2-upper-bounds-on-the-expansions) when applicable. Each expression is at least $0.026sT-wT$. Restricting to $U_i$ and specifying the sample indices costs at most $O_c(T\log T)+T\log_2 m$, which is smaller by $\Omega(sT)$ since $1/120<0.026$. Thus with probability tending to one no sample has the indicated blue clique. All three requirements can be imposed at once.

Finally, if some red triple has no edge of the source graph in the sample, extend its three entries to fourteen independent vertices by the maximum degree bound. At each stage at most thirteen closed neighborhoods of size at most $1+m/32$ need to be avoided. With $v=14$, $e=0$ and $u=13$, (1) says every such set has at least $364$ blue triples, a contradiction. Hence every independent set is blue monochromatic, proving the asserted independence bound.

## 4. The potential inequality

Let $P(v)=f(\min(v,13))$. Then $P(0)=0$, $P(v)=728$ for $v\ge13$ and $P(v)\le728$ always. We claim that for every subset of one sample of **any** size $v$, and every successor load $u\ge0$,
$$
78v-h-ue\le728+P(v)-P(u).
\tag{3}
$$

If $13\le v\le28$ this follows directly from (1) by taking the terminal load $\min(u,13)$, since increasing the load can only increase the penalty. For $v<13$, every red triple has a source edge, so $H(v)-h\le(v-2)e$ when $v\ge2$. This holds for $v<2$ too since $e=0$. Hence
$$
78v-h-ue\le f(v)+66\max(10-u,0)\le f(v)+728-P(u).
$$
Here $e\le\binom{12}2=66$, and the last scalar inequality is checked for $u=0,\ldots,13$ in [Lean](Erdos161Cycle.lean), after which both extra terms vanish.

For $v>28$, every 28-subset has at least $78\cdot28-1456=728$ blue triples by (1) with $u=0$. Averaging gives blue density at least $728/\binom{28}3=2/9$. The average internal blue degree is at least
$$
\frac29\binom{v-1}2>78.
$$
Remove a vertex of degree above 78. This strictly increases $78v-h-ue$ for fixed $u$ and leaves $P(v)$ unchanged. Repeating down to 28 proves (3), strictly for $v>28$.

Summing (3) around the cycle gives (2) since the potential terms cancel. For an interval of $\ell$ consecutive parts followed by a terminal load $0\le u\le13$, the same sum gives
$$
\sum_{j=1}^{\ell}(78v_j-h_j-v_{j+1}e_j)+f(u)\le728(\ell+1),
\qquad v_{\ell+1}=u,
$$
with arbitrary subsets in the interval. Thus there is no additional integer gain from optimizing all intermediate loads jointly.

Conversely, if all the samples are present and their source graphs have independent sets of size fourteen, a violation of (1) would violate (2). Use that subset, follow it with an independent set of the indicated size $u$ and use independent sets of size thirteen everywhere else. Each ordinary group contributes 728, and the successor contributes at least $f(u)$. This even fits within $T$ slots for large $q$.

## 5. Equality with oversized groups

If (2) is an equality then every instance of (3) is tight, so no group exceeds 28. Also each selected vertex has total blue degree at most 78 among the selected vertices. Removing a vertex of greater degree would strictly increase the left side of (2), already at its upper bound.

Consider a part of load $15\le v\le28$ followed by a nonempty part of load $u$. Then $e\le78$ since its $e$ source edges each form a blue triple with any one selected vertex in the successor. We show $v+u<28$.

Write $w_2$ for the number of unordered pairs of incident source edges within the $v$ vertices. A triple containing $j\ge1$ source edges makes an overcount of $j-1$ in the bound on covered triples by edge incidences. Since $j-1\ge(2/3)\binom j2$ for $1\le j\le3$, and all red triples are covered,
$$
3(H(v)-h)+2w_2\le3(v-2)e.
$$
By Cauchy–Schwarz applied to the source degrees,
$$
w_2=\sum_x\binom{\deg x}2\ge e(2e-v)/v.
$$
Consequently
$$
3vh\ge \max\{0,\ 3vH(v)+4e^2-(3v(v-2)+2v)e\}=:B(v,e).
$$
Put $u'=\min(u,13)$. Whenever $v+u\ge28$ we also have $v+u'\ge28$. The following [integer check](Erdos161Cycle.lean) holds throughout $15\le v\le28,\ 1\le u'\le13,\ 0\le e\le78,\ v+u'\ge28$,
$$
3v\cdot78(v+u')<3v(1456+H(u')+u'e)+B(v,e).
$$
Thus $78v-h-ue<1456-P(u)$, contrary to equality in (3).

Pair each oversized group with its successor. The pairs are disjoint, since every such successor is smaller than fourteen. Each pair uses at most 28 vertices, with equality possible only for loads $(28,0)$. All unpaired groups use at most fourteen. This proves the limit of $T$ vertices and the load classification at $T$.

At full size a fourteen-entry group is followed by a group of size at least fourteen. As $H(14)-h\le12e$, equality in (3) forces $e=0$, hence $h=364$. For a 28-entry group followed by zero, equality forces $h=728$. Its average internal blue degree is 78, so the degree cap forces degree 78 everywhere. This is a necessary condition. It does not establish existence of such an oversized group.

## 6. Scope and verification

The samples can be required to have no blue clique at the stated threshold, yet the small tests here do not exclude every possible coloring inside the samples. The new restriction is the local inequality (1), which already controls the integer score of every longer segment. [The tournament model](Tournament.md) imposes additional conditions on the internal coloring.

[Lean](Erdos161Cycle.lean) checks the small-load inequality, the threshold for deletion, the overcount and algebraic estimates, the finite strict-loss table, the local potential implication and cancellation and the slot and loss comparisons. The sampling argument, graph counts and structural conclusions are written proofs. After building `Erdos161Nine.olean`, run

```sh
lake env lean -o Erdos161Cycle.olean Erdos161Cycle.lean
```
