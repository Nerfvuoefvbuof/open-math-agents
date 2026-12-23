# Two details of the crossing argument

This note proves the selection and probability estimates used in [Crossing](Crossing.md#4-sampling-the-rows). Use its notation, including the sampled bounds (7)–(8). The letters $X,Y,Z$ denote labeled choices. A row gives one class of choices. The count $r$ is the expected number of sampled rows.

## 1. Removing large destinations

### Trimming after sampling

Use only the clipped lists restricted to sampled rows. Recompute $D_x$ with this restriction. Fix a sufficiently large constant $F$, independent of $\xi$ and of the sequence of instances. Discard choices containing

* a point with more than $FH$ crossing neighbors in the sample,
* a point with $D_x>FH$ or a pair with a sampled list longer than $FH$,
* a point $x$ with $\sum_{z\in V_j}v_{xz}>\gamma H$ in some sampled row $j$.

Here $\gamma\to0$ sufficiently slowly. By (7) the sampled crossing edge count is $O(rH^2)$. By (8) the sampled total load is $O(rH^3)$, so $\sum_x D_x=O(rH^2)$. The first two deletions therefore cost at most $O(1/F)rN$ choices, using the bounds for one and two prescribed points, with the constant here independent of $F$. By sampled (3) there are $o(rH)$ points in the last deletion. This last test needs to be made only when **both** rows were sampled. Use $F$ large enough that including the previous losses in (7) fewer than $rN/50$ choices are lost. Discard rows with fewer than $N/2$ choices left. At least $0.8r$ classes remain.

Keep the sampled clipped incidence counts unchanged, even for discarded points. All retained choices consist of good points and short pairs in the sense just specified. For a retained choice $X$ let
$$
B_X=\{j:\text{some }e\subset X\text{ has }|R_e\cap V_j|>\xi H\},
\qquad L=\left\lceil\binom h2 F/\xi\right\rceil .
$$
Thus $B_X$ consists of sampled rows other than its own and $|B_X|\le L$. Temporarily suppress all arcs from $X$ to these rows. Let $J_1$ be the undirected graph of the remaining red arcs. For every possible receiver $z$ in a retained choice,
$$
r_i(z)=\tfrac H2\sum_{x\in V_i}u_{xz}\le \gamma H^2/2 .
$$
For large indices $\gamma<\xi$. Hence $J_1\subseteq\Gamma$ as defined **before sampling**. In particular the mixed count in (8) applies to $J_1$. All its total degrees are $O(N)$, by $D_x\le FH$ and the pair cutoff. Its outgoing degrees into one row are $O(\xi N)$ and incoming degrees from one row are $O(\gamma N)$. Also $\sum_Yg(X,Y)=O(N)$ by the sampled graph degree cutoff and the singleton bound.

### Red triangles

We verify the bound
$$
\#\{\text{triangles in }J_1\}\le (O(\xi)+o(1))rN^3. \tag{10}
$$
This is the [triangle count for repeated hits](Reciprocal.md#3-counting-triangles-before-discarding-destinations) with sampled parameters. To make explicit how the weights and multiplicities enter, orient each triangle along witnessing arcs.

For a path $X\to Y\to Z$ whose hit in $Y$ is outside the pair sending to $Z$, fix the adjacent endpoints. For each of $O(H)$ possible hits, there are $O(\gamma H^2)$ possible pairs in its row sending to $Z$. Each triple of prescribed points belongs to $O(N/H^3)$ choices. This costs $o(N)$ middle choices per adjacent pair. We can thus assume every middle pair contains the incoming hit.

In a directed cycle with hits $x,y,z$ the choices have multiplicity at most $O(N^3/H^3)u_{xy}u_{yz}u_{zx}$, using at most $Hu_{xy}$ partners at $x$ and similarly at $y,z$. Sum by (4) in (8). In the transitive orientation $X\to Y\to Z$, $X\to Z$, first suppose the hits in $Z$ differ. Given adjacent $X,Y$ there are $O(H)$ hits from $Y$ and for each, at most $\binom h2\xi H$ light hits from $X$ in that row. This costs $O(\xi N)$ choices for $Z$.

For a common hit $z$ let $y$ be the hit in $Y$. The choices $Y,Z$ have multiplicity at most $O(N^2/H^2)u_{yz}$. If the pairs of $X$ sending to $y,z$ coincide, multiply by $O(N/H^2)$ per such pair and sum using (5). If they share only $x$, multiply by $O(N/H^3)H^2u_{xy}u_{xz}$ and sum using (4). Disjoint pairs cost at most
$$
O(N^3/H^6)\sum_{i,y,z} r_i(y)r_i(z)u_{yz}=o(rN^3)
$$
where $y,z$ range over good points. Indeed $r_i(y)\le\gamma H^2/2$, $\sum_yu_{yz}\le FH$ and $\sum_{i,z}r_i(z)=O(rH^3)$. This proves (10). The upper bounds for $k$ prescribed points hold also for $k>h$, when the count vanishes.

### Marking the destinations

For a good point $y$ and a sampled row $j$, only $o(N/H)$ choices $Y$ containing $y$ satisfy $j\in B_Y$, uniformly for fixed $\xi$. Indeed for any good point $x$ the number of partners sending to more than $\xi H$ receivers in $V_j$ is bounded by
$$
\frac{\sum_{z\in V_j} d(x,z)}{\xi H}\le\gamma H/\xi.
$$
If the witnessing pair uses $y$ prescribe one further point, otherwise prescribe two, with at most $H$ options for the first and $\gamma H/\xi$ for the second. This proves the bound. In a whole class only $o(N)$ choices have that label $j$.

For fixed $X$, among its out-neighbors in $J_1$, at most $o(N)$ share a label in $B_X$. Sum the prescribed-point bound over its $O(H)$ hit points and at most $L$ labels. Likewise $\sum_{Y:B_Y\cap B_X\ne\varnothing} g(X,Y)=o(N)$, by summing over the $O(H)$ graph edges leaving the points of $X$. Hence the total number of red edges with shared labels and the total weight of crossing edges with shared labels are each $o(rN^2)$. The number of triangles in (10) and the weight of terms in $\mathcal M(J_1)$ involving such an edge are each $o(rN^3)$. To see the last assertion, a fixed edge has only $O(N)$ possible extensions by the degree bounds, with $g\le h^2$.

Independently mark every sampled row with probability $\rho=1/1000$. Retain each choice $X$ if all rows in $B_X$ are marked and an independent private coin of probability $\rho^{L-|B_X|}$ succeeds. Its probability is $\alpha=\rho^L$. Count choices even in marked rows for now. Sets of choices with pairwise disjoint label sets survive jointly with the product probability.

For an arbitrary fixed subfamily in one class the survivor count has variance $o(N^2)$ uniformly. Each choice shares a label with at most $L\cdot o(N)$ choices there, and the diagonal adds at most $N$. For the subfamily containing a prescribed point the variance is $o((N/H)^2)$ by the stronger bound just proved and $N/H\to\infty$. With $\xi$ fixed, $\alpha$ is a positive constant. The following statements then hold simultaneously with probability tending to one.

1. All but $o(r)$ classes have at least $\alpha N/4$ survivors.
2. Discarding all choices through points with more than $4\alpha hN/H$ survivors costs only $o(rN)$ choices. The expected number of such points is $o(rH)$ since each original count was at most $2hN/H$.
3. For all but $o(rN)$ choices $X$, the number of surviving light out-neighbors in any one class is at most $2C_1\xi\alpha N$, where the original bound was $C_1\xi N$. For each fixed $X$ only $O(1/(\alpha\xi))$ classes had more than $C_1\xi\alpha N$ such neighbors originally, by the total degree bound. Apply the subfamily estimate in those classes. Incoming local degree was already $O(\gamma N)$.

These conclusions use Chebyshev, then Markov on the counts of failures with tolerances tending to zero sufficiently slowly.

The expected surviving counts of red edges, red triangles and mixed triangles are bounded by their original counts multiplied by $\alpha^2,\alpha^3,\alpha^3$, respectively, plus $o(rN^2),o(rN^3),o(rN^3)$ for shared labels. Use Markov with factor 16 for these bounds and the number of marked rows. We can realize all four upper bounds together with the three high probability conclusions.

Discard marked rows. Every suppressed arc out of a survivor now has its destination discarded. Discard the deficient classes and failed choices from steps 1–3, then classes with fewer than $\alpha N/8$ survivors, losing only $o(r)$ additional classes in this last step. Equalize at $N'=\lfloor\alpha N/16\rfloor\ge\alpha N/32$. At least $r/2$ classes remain. Let $J$ be the restriction of $J_1$. The singleton bound is at most $128hN'/H$, and therefore $\sum_Yg(X,Y)=O(N')$ using the cutoff $FH$. The factors of $\alpha$ cancel from the normalized edge, triangle, mixed and local bounds. Terms tending to zero may depend on $\xi$. This proves (9), with the required independence of the leading constants from $\xi$.

## 2. Probability of committing several choices

Recall the [selection procedure](Diffuse.md#2-selecting-compatible-choices-in-a-graph) with $n_0'=N'$, $q_j=1/(Mn_j')$, $s_j=(1-q_j)^{Mn_j'}$, $n_{j+1}'=s_j n_j'$, $0\le j<J_0$. The primes distinguish the choice threshold from the host size. For large $N'$, $n_j'\ge4^{-J_0}N'$, and $J_0/M\le128$ with the constants in [Crossing](Crossing.md#5-keeping-the-crossing-graph-sparse-during-selection).

Fix $k\le3$ prescribed choices in different classes and prescribe their commitment rounds $j_1,\ldots,j_k$. In each round, condition on the past. The event fails if a still required choice has disappeared, including during pruning. Each choice due now must activate. Each choice due later must survive, hence needs its private coin and no activation in its current neighborhood. If any required activation is forbidden the event is impossible. Otherwise the activations due now are independent of the necessary survival events for the later choices.

With at most $\nu N'$ common neighbors per initial pair, the union of the later choices' current neighborhoods has size at least the sum of their degrees minus $3\nu N'$. Thus the product of their individual survival probabilities is inflated by at most
$$
(1-q_j)^{-3\nu N'}\le \exp(6\nu 4^{J_0}/M)
$$
in the conditional upper bound. The estimate uses $q_j\le1/2$ and the fact that the evolving graph only loses vertices. We can ignore uniqueness, pruning losses and further trimming when forming this upper bound. Choose $\nu>0$ with $6\nu J_0 4^{J_0}/M\le\ln 2$. Iterating the conditional bounds costs at most a factor two over the entire schedule. For each individual choice the scheduled factors telescope to
$$
q_{j_i}\prod_{j<j_i}s_j=\frac{1}{MN'}.
$$
Summing over $J_0^k$ schedules gives $2(128/N')^k$. For a singleton there is no inflation, so $128/N'$ suffices. With arbitrary common neighborhoods keep only the activation requirements, giving $(J_0 4^{J_0}/(MN'))^k$. This proves all the probability estimates used for crossing edges and triangles.

