# Forced minority triples across groups

This result concerns the [smaller test](Boundary.md#1-what-is-ruled-out-and-what-remains) for the triples endpoint. It rules out some sparse colorings, including a pattern confined entirely to disjoint groups. The full exclusion remains open.

## 1. Statement

Use $T=7(2^w-4)$ with $w=78j$ for odd $j$, $A=aT^2$ for a fixed integer $a\ge2^{42}$ divisible by 78, $s=(A-w)/78$, and $N\ge2^A$. Suppose each color has a [first-price optimum](Bands.md#1-statement) omitting precisely the complete triple systems on $q=T/14$ disjoint groups of fourteen covering the positions.

Use the two disjoint regions and their parts from [the pair-cover result](PairCover.md#1-result). Write $Z$ for the red region. It has size $N/2+O(N/\sqrt T)$ and blue density $O(1/T^2)$. It has $q$ parts, all but $O_\eta(1)$ of size $(1\pm\eta)L$ for each fixed $\eta>0$, where $L=N/2^w$. Within its parts the red triple count is $O(N^3/T^3)$. Exchange colors for the other region.

Let $e_{21}(Z)$ count **blue triples with exactly two vertices in one part and the third in a different part**. Then
$$
\frac{e_{21}(Z)}{\binom{|Z|}3}\ \ge\ \frac{882-o(1)}{T^3}.
$$
If also the opposite optimizer at $2s$ has $52T/5$ omissions, then
$$
\boxed{\frac{e_{21}(Z)}{\binom{|Z|}3}\ \ge\ \frac{2205/2-o(1)}{T^3}.} \tag{1}
$$
These estimates apply on both sides at simultaneous two-price equality. The denominator is the number of **all** triples of the region. They concern a different set of triples from the [within-part estimate](Halves.md#8-locating-the-minority-triples) of $(196-o(1))/T^2$. In particular (1) is not an additive correction to 196 without also controlling the lower-order term in the within-part estimate.

[Section 8](#8-near-equality-concentrates-the-completions-of-a-pair) shows that if the crossing bound is attained to leading order, almost every counted triple sends its third vertex to a single outside part determined by the other pair.

There is a local restriction as well. Fix $0<\eta<1/2$, $0<\epsilon<1$. Keep the index set $\mathcal J$ of parts with sizes between $(1-\eta)L$ and $(1+\eta)L$. For a pair $u,v$ in part $B$ and a different retained part $D$ define
$$
d_D(u,v)=\frac{|\{z\in D:\{u,v,z\}\text{ is blue}\}|}{|D|}.
$$
Draw one independent uniform representative from each outside retained part. Mark a pair in $B$ if it makes a blue triple with any representative. Its probability of being marked is
$$
p(u,v)=1-\prod_{D\ne B}(1-d_D(u,v)).
\tag{2}
$$
Only retained parts occur here. For a triple $P$ in $B$ let $u_D(P)$ denote the fraction of $D$ that forms a blue triple with at least one of the three pairs of $P$, and write
$$
p(P)=1-\prod_{D\ne B}(1-u_D(P)).
$$
This is the probability of marking at least one of its pairs, using the **same** outside draws for all pairs.

For all but $o(T)$ retained parts $B$ there is $B'\subseteq B$ of size at least $(1-\epsilon)|B|$ with both of these properties, for some $\delta_T>0$ tending to zero.

* At most $2^{-T}\binom{|B|}3$ red triples $P$ in $B'$ have $p(P)\le 1-\delta_T$.
* Every $W\subseteq B'$ with $|W|\ge2^{-T/4}|B|$ satisfies
$$
\frac{1}{\binom{|W|}2}\sum_{\{u,v\}\subset W}p(u,v)\ge \frac{1/\theta-o(1)}T,\qquad
\theta=\begin{cases}2/3&\text{at the first price alone},\\8/15&\text{with the extra assumption of (1)}.\end{cases}
$$

One consequence gives a more concrete obstruction. For any fixed $0<\delta<1$ and $H\ge1$, form a graph on $B'$ by joining $u,v$ if
$$
\max_{D\ne B}d_D(u,v)\ge(1-\delta)/3
\quad\text{or}\quad
\sum_{D\ne B}d_D(u,v)\ge H.
$$
A red triple avoiding the graph has $u_D\le1-\delta$ and $\sum_D u_D\le3H$, hence $1-p(P)\ge\exp(-3H/\delta)$ by $-\ln(1-x)\le x/\delta$ on that interval. Thus the first property applies to these red triples as well. The graph must have edge density at least $(1/\theta-o(1))/T$ on every such $W$ by the sampling argument in Section 6.

## 2. A competing assignment cannot gain too many triples

Take a uniformly random injection of the $T$ positions into the host. We can drop some whole blocks and inspect just the remaining ones. Suppose we can drop $d$ blocks so that all triples across remaining blocks are red and at least $g$ of the remaining blocks each contain a red triple. Here the blocks are on the **position** side of the injection. Then we need at most $26T-364d-g$ omissions on the remaining positions, since $\binom{14}3=364$.

The probability that this is possible with $g>742d$ is at most
$$
2^{O(T\log T)-s}.
\tag{3}
$$
Indeed for any fixed such pattern the information cost $I$ must satisfy
$$
26sT\le14Ad+s(26T-364d-g)+I,
$$
by the first-price optimum. Since $A\le79s$, it follows that $I\ge s(g-742d)\ge s$. There are at most $2^{O(T\log T)}$ patterns to check, by specifying the dropped blocks and at most $26T$ omissions. This proves (3). It will suffice to construct a competing distribution whose likelihood ratio to a uniform injection is bounded by $2^{T^2}$ and which gives this event positive probability bounded away from zero, since $s/T^2\to a/78>1$.

## 3. Selecting red triples without concentrating on a few vertices

Fix $0<\delta<1$ and call a red triple $P$ in $B$ available if $p(P)\le 1-\delta$. We first prove the claim with $\delta_T=\delta$ fixed. Suppose contrary to the first local claim that on a subsequence at least $\gamma T$ retained parts fail that claim for a fixed $\gamma>0$. Call these candidate parts. In each candidate $B$, every subset of size at least $(1-\epsilon)|B|$ still contains more than $2^{-T}\binom{|B|}3$ available triples.

There is a law on ordered available triples in each candidate $B$ with the following two bounds.

1. Each single entry has maximum probability $C_\epsilon/|B|$ for some fixed $C_\epsilon$.
2. Each ordered triple has probability at most $2^T/(|B|)_3$, using falling factorial notation.

To construct it, greedily sample $\lfloor\epsilon|B|/3\rfloor$ disjoint triples, each uniformly from those still available, and choose one of the sampled triples uniformly with uniformly random order. The number of available triples throughout gives the second bound. Disjointness gives the first because a vertex can occur in at most one sampled triple.

Independently sample one proposal $P_B$ in each candidate part. For a different retained part $D$, let $u_{BD}$ be the fraction of its vertices forming a blue triple with **some** pair of $P_B$. Set $u_{BB}=0$. Since $\prod_D(1-u_{BD})\ge\delta$, using $1-x\le e^{-x}$ gives
$$
0\le u_{BD}\le1-\delta,\qquad
\sum_D u_{BD}\le -\ln\delta.
\tag{4}
$$
The single-entry bound is essential when a proposal in $D$ is tested against another proposal. We never assume the three entries of the same proposal are independent.

## 4. Separating overloaded parts

Write $M_0=1-\ln\delta$ and $\lambda_D=\sum_B\mathbb E u_{BD}$. Then $\sum_D\lambda_D\le M_0 T$. We will activate each candidate independently with a common probability $p$ independent of the proposals. We want to lose very few parts compared with $p\gamma T$.

Fix $\xi=\gamma/10^5$. Choose a small constant $\kappa\in(0,1)$ to be specified below. There is a power of two $b\ge1$ bounded by a constant independent of $T$ with
$$
b\,|\{D:\lambda_D\ge b\}|<\xi\kappa T.
\tag{5}
$$
Indeed for each $\lambda$ the sum of powers of two at most $\lambda$ is at most $2\lambda$. Summing in $D$ and testing more than $2M_0/(\xi\kappa)$ powers proves (5). Put $p=\kappa/b$. In particular $p$ stays bounded below by a positive constant, even though it may vary with $T$.

Drop every part with $\lambda_D\ge b$. This costs fewer than $\xi pT$ parts. For each lighter part write $W_D=\sum_{B\text{ active}}u_{BD}$. Drop it too if $W_D\ge1-\delta/2$. In that event the ordered sum over distinct active sources satisfies
$$
\sum_{B\ne B'}u_{BD}u_{B'D}
\ge W_D(W_D-1+\delta)\ge\delta/4.
$$
The first inequality uses (4). By independence across sources the expected ordered sum is at most $p^2\lambda_D^2$. Thus the expected number of lighter parts dropped is at most
$$
(4/\delta)p^2 b M_0 T=(4M_0/\delta)\kappa pT.
$$

There is one other possible conflict. Two different active proposals might form a blue triple using two entries of one and an entry of the other. For each such ordered pair of sources drop the receiving part. By the single-entry bound and independence, the expected number of such drops is at most
$$
3C_\epsilon p^2\sum_D\lambda_D\le3C_\epsilon M_0\kappa pT.
$$
Choose $\kappa$ sufficiently small that each of the last two bounds is at most $\xi pT$. All these estimates can count proposals even from parts that are themselves dropped. This only increases the estimates.

Assign one position block to each part. Also drop the $O_\eta(1)$ blocks not retained at the outset. In each surviving active block prescribe the proposal in its first three slots. Fill every other slot of every surviving block by independent uniform draws from its assigned part, avoiding all vertices forbidden by any active proposal in another part. Given the proposals, each draw has at least $\delta |D|/2$ choices in its assigned part $D$. At this stage we can sample with replacement.

## 5. All other errors have bounded expected cost

No blue triple across surviving parts can contain two prescribed entries of the same proposal. For triples with at most one prescribed entry from each proposal, use [the exceptional pairs](PairCover.md). Drop a block touching each marked pair of drawn entries, except pairs of two prescribed entries from the same proposal. Also drop a block touching each remaining erroneous triple of the type being tested, and a block at each collision.

The expected number of these drops is bounded uniformly in $T$. To see this, consider any specified ordered pair or triple of distinct host vertices to be counted. It can be assigned only to the blocks of its respective parts, with at most $14^3$ choices of slots. For a fixed assignment the probability of the specified values and survival of those blocks up to this step is at most a constant times $L^{-2}$ or $L^{-3}$, respectively. Conditional on the proposals this bound for the free entries follows from their number of choices. After bounding those factors, remove all survival conditions and use the single-entry bounds for proposals in different parts. The same estimate for two equal values bounds collisions because entries of the same proposal never coincide. Now sum over $O(L^2)$ marked pairs, $O(L^3)$ unmarked erroneous triples and $O(N)$ possible collision values. This proves the assertion.

Let $d$ be the number of dropped blocks and $m$ the number originally activated. There are at least $g=m-d$ surviving active blocks, each containing a red triple, and no blue triples across surviving blocks. We have
$$
\mathbb E[m-743d]\ge\gamma pT-743(3\xi pT+O_\eta(1)).
$$
This is at least $\gamma pT/2$ for large $T$. Since $m\le T$ and $p$ is bounded below, with probability bounded away from zero there are more than $742d$ surviving active blocks. Complete the injection at all dropped slots uniformly without replacement from unused vertices.

To check the probability comparison, fix any full ordered injection. Sum over activation sets and sets of dropped blocks, at most $2^{2q}$ choices. For a fixed choice the surviving prescribed triples cost at most $2^T/(|B|)_3$ in probability each. For surviving free values we use the independent conditional bound $2/(\delta |D|)$ as above. We can ignore all constraints on proposals in dropped parts. Uniform completion contributes at most $(N-T+1)^{-14d}$. As every retained part has size $\Omega(N/T)$, dividing the resulting bound by $1/(N)_T$ gives at most
$$
2^{qT+O(T\log T)}\le2^{T^2}.
$$
This contradicts (3) and proves the first local claim for every fixed $\delta$. For $k=2,3,\ldots$ choose increasing thresholds above which $\delta=1/k$ has at most $T/k$ exceptional parts. Take $\delta_T=1/k$ between successive thresholds. This step needs only the first optimizer in the target color once the partition and pair cover have been supplied.

## 6. The required density of marked pairs

Let $B'$ be as in Section 1 and take $W\subseteq B'$ with $|W|\ge 2^{-T/4}|B|$. Draw $T^4$ distinct vertices uniformly from $W$. With probability $1-o(1)$ no sampled red triple has $p(P)\le1-\delta_T$. In particular no sampled red triple avoids the deterministic graph in Section 1. Indeed a union bound costs at most $O(T^{12}2^{-T/4})$ by the first local claim.

Put $\theta=2/3$ with the first-price assumption alone, or $\theta=8/15$ with both counts. For every fixed $\zeta>0$ with $\theta+\zeta<1$, the probability the sample contains a blue clique of size $r=\lceil(\theta+\zeta)T\rceil$ tends to zero uniformly in $W$. A uniform $r$-tuple in the host is blue monochromatic with probability at most $2^{-\Omega_\zeta(AT)}$ by the [opposite optimizer comparison](Fibers.md#2-upper-bounds-on-the-expansions). Indeed the competitor on $r$ slots costs $A(T-r)$ before information, while the blue optimum costs at least $26sT$ at $s$ and, with both counts, at least $(26+52/5)sT$ at $2s$. Restricting to $W$ and choosing the sample indices costs a factor at most
$$
\left(\frac{NT^4}{|W|-r+1}\right)^r=2^{O(T^2)},
$$
which is negligible against that probability bound.

Both probability bounds hold also for samples of at most $T^4$ vertices from any fixed positive fraction of $W$, since the factors change by at most a constant for triples and $2^{O(r)}$ for cliques. On the resulting high-probability event an independent set in the sampled deterministic graph has size less than $r$, since every triple inside it is blue. A graph on $h$ vertices with no independent $r$-set has average degree at least $h/(r-1)-1$. To verify this, take a random order and retain each vertex preceding all its neighbors. The expected size of this independent set is $\sum_v1/(1+\deg v)$, at least $h/(1+\text{average degree})$ by Cauchy–Schwarz. Taking expectations of the sample edge density, which has the same mean as the edge density in $W$, proves the deterministic graph bound on letting $\zeta$ tend to zero.

The random graph needs a further argument. Many red triples might be missed by a single random choice of representatives, even when each has miss probability $o(1)$. We show that only a linear number of triples need to be tested in expectation after a small change to the graph.

Suppose for some fixed $0<\lambda<1$ along a subsequence that the mean pair probability on $W$ is at most $(1-\lambda)/r$. Write $n=|W|$. Choose a small fixed $0<\tau<1/4$ with
$$
\frac{1-\lambda}{(1-\tau)^3}<1.
$$
Remove vertices with $\sum_{v\ne u}p(u,v)>n/(\tau r)$, at most $\tau n$ vertices. On the remaining set the mean pair probability is at most $(1+o(1))(1-\lambda)/((1-\tau)^2r)$.

Sample $h=\lceil C r\rceil$ vertices uniformly without replacement from the remaining set, for a fixed large $C$. Draw the outside representatives independently. In the graph on these $h$ vertices mark **also** every pair with $p(u,v)\ge1-\tau$, regardless of the draws. Thus each marking probability is at most $p(u,v)/(1-\tau)$. The expected number $E$ of marked pairs satisfies
$$
E\le(1+o(1))\binom h2\frac{1-\lambda}{(1-\tau)^3 r}.
\tag{6}
$$

If a red triple with $p(P)>1-\delta_T$ could escape marking, its three pair probabilities sum to at least $1-\delta_T$ by the union bound, and each is less than $1-\tau$. Therefore at least two are at least $\tau/4$ for large $T$. The graph of pairs of probability at least $\tau/4$ on the remaining set has maximum degree at most $4n/(\tau^2r)$. It contains at most $O_\tau(n^3/r^2)$ pairs of incident edges. The expected number of such pairs of edges in the sample is $O_\tau(h^3/r^2)=O_{\tau,C}(h)$. Each corresponding red triple with $p(P)>1-\delta_T$ is missed with probability at most $\delta_T$, independently of the choice of the sample. Linearity of expectation suffices. No independence of the marks is needed.

On the exceptional event of a blue $r$-clique or a red triple of probability at most $1-\delta_T$ discard the whole sample. Otherwise discard one vertex per missed red triple. The remaining size $m$ satisfies $\mathbb E m=(1-o(1))h$. Every independent set among these $m$ vertices is a blue clique, hence has size less than $r$. The graph bound and $\mathbb E m^2\ge(\mathbb E m)^2$ give
$$
E\ge\frac{(1-o(1))h^2}{2(r-1)}-\frac h2.
$$
This contradicts (6) when $1-1/C>(1-\lambda)/(1-\tau)^3$. Letting $\zeta$ tend to zero proves the claimed mean probability bound.

## 7. Counting the crossing triples

For each pair in $B'$ the number of blue completions in the other retained parts is at least
$$
(1-\eta)L\sum_{D\ne B}d_D(u,v)\ge(1-\eta)L\,p(u,v).
$$
Different such pairs give different triples because the part used twice is unique. At least $q-o(T)$ parts have $|B'|\ge(1-\epsilon)(1-\eta)L$ and satisfy the mean probability conclusion. Also $|Z|=(1+o(1))qL$. Thus
$$
\begin{aligned}
\frac{e_{21}(Z)}{\binom{|Z|}3}
&\ge (1-o(1))
\frac{q(1-\epsilon)^2(1-\eta)^2 L^2}{2\theta T}
(1-\eta)L
\frac{6}{(qL)^3}\\
&=(1-o(1))\frac{588(1-\epsilon)^2(1-\eta)^3}{\theta T^3}.
\end{aligned}
$$
Sending the two fixed tolerances to zero gives (1) and its first-price version. This counts blue completions themselves, allowing multiple outside parts to contribute to a single pair.

## 8. Near equality concentrates the completions of a pair

Suppose the coefficient just proved is attained asymptotically, in the sense that
$$
e_{21}(Z)=(1+o(1))\,E_*,\qquad E_*=\frac{qL^3}{2\theta T}.
$$
For each internal pair $e$ choose an outside part $D(e)$ with the largest number of blue completions. Then **all but $o(e_{21}(Z))$ of the counted triples have their third vertex in $D(e)$**. The choice can depend on the pair. In particular near equality is impossible if, on a fixed positive fraction of the crossing triples, the repeated-part pair has no single destination receiving even $1-\xi$ of its completions, for fixed $\xi>0$.

First we record a refinement of Section 6. For each fixed $0<\lambda<1$ there exists $\rho>0$, independent of the trimming parameters $\eta,\epsilon$, such that for large $T$ on the retained sets $B'$,
$$
\sum_{e\in\binom{B'}2}p(e)\mathbf1_{\{p(e)\ge\rho\}}
\ \ge\ \binom{|B'|}2\frac{1-\lambda}{\theta T}.
\tag{7}
$$
Indeed choose $\zeta>0$ small enough that failure of (7) would give truncated mean at most $(1-\lambda/2)/r$. Repeat Section 6 with this gap, using the truncated probabilities both to trim vertices and in the expectation bound (6). Ignore all marks of pairs with $p<\rho$. Take $\tau,C$ as before with strict slack, then choose $\rho<\tau/4$. Any red triple of probability above $1-\delta_T$ that can still be missed has two original pair probabilities at least $\tau/4$. These were not truncated, so the incident-edge count still applies. Its miss probability is now at most $\delta_T+3\rho$ by the union bound. Hence the expected number of deletions is at most
$$
o(h)+O_{\tau,C}(\delta_T+3\rho)h.
$$
The implied constant comes just from the degree bound and the sampling ratio, independently of $\eta,\epsilon$. Choose $\rho$ sufficiently small that the strict comparison of (6) with the graph lower bound persists. This proves (7).

Let $\mathcal P$ be the pairs in the good sets $B'$ in Section 7. For $e\in\mathcal P$ write $\sigma_e=\sum_D d_D(e)$ and $a_e=\max_D d_D(e)$ over the outside retained parts. For each pair the independent representative trials have a number $X$ of successes of mean $\sigma_e$, with $\Pr(X>0)=p(e)$. Since $X-1\ge X/2$ on $X\ge2$, independence gives
$$
\sigma_e-p(e)\ge
\frac12\sum_D d_D(e)\left(1-\prod_{D'\ne D}(1-d_{D'}(e))\right)
\ge \frac{\sigma_e}2(1-e^{-(\sigma_e-a_e)}).
$$
Here products range only over the trials for the pair. Using $1-e^{-x}\ge x/(1+x)$ for $x\ge0$, when $p(e)\ge\rho$ and $\rho\le1$ this gives
$$
\sigma_e-a_e\le (4/\rho)(\sigma_e-p(e)).
\tag{8}
$$

For clarity about the order of limits, Section 7 gives
$$
E_* (1-\epsilon)^2(1-\eta)^3(1-o(1))
\le (1-\eta)L\sum_{\mathcal P}p(e)
\le (1-\eta)L\sum_{\mathcal P}\sigma_e
\le e_{21}(Z).
$$
The same lower bound multiplied by $1-\lambda$ holds with the sum restricted to $p(e)\ge\rho$ by (7). For each such pair at least $(1-\eta)L a_e$ actual triples go to its best destination. By (8), after division by $E_*$ the loss in replacing the restricted sum of $p$ by that of $a$ is at most
$$
(4/\rho)\left(1-(1-\epsilon)^2(1-\eta)^3+o(1)\right).
$$
First send $T$ to infinity, then $\eta,\epsilon$ to zero for fixed $\lambda,\rho$. We capture a limiting lower fraction at least $1-\lambda$ of **all** the crossing triples. Now let $\lambda$ tend to zero. This proves the assertion without imposing any control on small or discarded parts individually.

## 9. Scope and verification

There remains a difference of a factor of $T$ between the scales $T^{-3}$ and $T^{-2}$. The [conditional construction](Batches.md) attains the leading coefficient in (1) in both colors under the hypothesis that the quadratic Ramsey bound fails. Most of its crossing triples come from pairs with exactly one entire outside part of blue completions. This also shows why a larger uniform coefficient would solve the original problem.

[Lean](Erdos161Sparse.lean) verifies the optimizer comparison underlying (3), the numerical deletion cost, the ordered-pair bound for a crowded part, the dyadic cutoff selection, the two incident edges used in the random marking argument and the constants in Section 7. The sampling argument and the asymptotic statements are written proofs. After building `Erdos161Overlap.olean`, run

```sh
lake env lean -o Erdos161Sparse.olean Erdos161Sparse.lean
```

All seven axiom checks use only `propext`, `Classical.choice` and `Quot.sound`.
