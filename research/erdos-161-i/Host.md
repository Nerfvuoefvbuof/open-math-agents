# What equality forces inside the host

The [two-color count](Capacity.md) tests how many replacement vertices the two patterns need. Here we also test the **colors of triples between those vertices**. This is a written argument for arbitrary host colorings.

Use the [first-price setup](Capacity.md#1-the-result) with $A=aT^2$, $N\ge2^A$, $w=\log_2 T+O(1)$ and $K=2^w$. Suppose a first-price optimizer for a target color has omitted degree 78 everywhere. Then there is a set $V$ of vertices such that
$$
\frac{|V|}{N}\ge (1-o(1))\frac{T}{14K},
\qquad
\frac{\#\{\text{triples in }V\text{ of the other color}\}}{\binom{|V|}3}
=O\left(\frac{(\log T)^5}{T}\right).
\tag{1}
$$
The constants can be taken uniformly when $K/T$ stays in a fixed compact subinterval of $(0,\infty)$.

In particular, for the [original sizes](Fourteen.md) simultaneous equality requires disjoint red and blue sets, each of relative size at least $5/252-o(1)$ and each with vanishing minority density as in (1). At the [last size below the new threshold](Boundary.md), these sets must each have relative size $1/2+o(1)$ and together cover all but $o(N)$ vertices. There is no conclusion here about the mixed triples.

## 1. Conditional distributions

Use base-two entropy. Let $X$ be a uniform exact survivor as in [Section 3 of the counting argument](Capacity.md#3-updating-one-position), and use the coordinate weights $a_i$ of that proof. Write $r=\sum_i a_i\ge T/14$. Given all the other coordinates, $X_i$ is uniform on a fiber of size $1/z_i$. The projection bound gives $\mathbb E z_i\le K/D$, where $D=(N-T+1)(1-26T2^{-s})$. Therefore
$$
H(X_i\mid X_{-i})=\mathbb E[-\log z_i]\ge\log(D/K).
$$

Take a uniformly random ordering of the $T$ coordinates, independent of $X$. Let $H_j$ be the average entropy of the next coordinate given the first $j$ values and the ordering. These numbers decrease since conditioning reduces entropy and the remaining ordering is uniform. They lie between $\log(D/K)$ and $\log N$. For a fixed history, let $p_i$ be the conditional laws at the unrevealed coordinates. For the next three distinct indices $i,k,l$, the relative entropy of their conditional joint law from $p_i\otimes p_k\otimes p_l$, averaged over the history and the three indices, equals
$$
2H_j-H_{j+1}-H_{j+2}.
$$
Indeed the sum of the three marginal entropies averages to $3H_j$ and the chain rule gives joint entropy $H_j+H_{j+1}+H_{j+2}$.

Choose $j$ uniformly from $0,\ldots,h-1$ where $h=\lfloor T/\sqrt{\log T}\rfloor$. The average relative entropy is at most $3(H_0-H_{T-1})/h=O((\log T)^{3/2}/T)$ by telescoping.

## 2. Independent draws

Let $U$ be the remaining indices, $r_U=\sum_{i\in U}a_i$ and
$$
\mu=\frac1{r_U}\sum_{i\in U}a_i p_i.
$$
Here $r_U\ge r-h/7=(1-o(1))r$. Generate three independent draws from $\mu$ by first choosing indices independently with probabilities $a_i/r_U$. These probabilities are $O(1/T)$, so repeated indices have probability $O(1/T)$ and distinct indices forming an omitted triple have probability $O(1/T^2)$. On ordered distinct triples their probabilities are at most a constant times the uniform probabilities.

For required triples of positions, the conditional joint law is supported on triples of distinct vertices in the target color. If a law $P$ is supported on an event $B$, its relative entropy from $Q$ is at least $-\log Q(B)$, by conditioning $Q$ on $B$ and using nonnegativity of relative entropy. Hence $Q(B^c)$ is at most $\ln(2)$ times that relative entropy. Applying this to the product of the three conditional marginals yields
$$
\mathbb E\,\mu^{\otimes3}(\text{repetition or wrong color})
=O((\log T)^{3/2}/T).
\tag{2}
$$

Every $p_i$ is also the conditional expectation, given the history, of the uniform replacement law at $i$ given all other coordinates. This holds because the history reveals none of the entries in $U$. By convexity of squared norm and the [fiber bound](Capacity.md#3-updating-one-position) applied just to the remaining weights,
$$
\mathbb E\,N\sum_v\mu(v)^2
\le\frac{N}{(r-h/7)^2}\mathbb E\sum_i a_i z_i
\le\frac{NrK}{D(r-h/7)^2}
\le(1+o(1))\frac{14K}{T}.
\tag{3}
$$

By (2) the probability of a history with failure probability greater than $(\log T)^2/T$ is $o(1)$. Among the other histories choose one with squared norm at most the bound in (3) divided by their probability and by $N$. Put $V=\{v:\mu(v)\ge 1/(N\log T)\}$. Its mass is at least $1-1/\log T$, so the size bound in (1) follows by Cauchy–Schwarz. Every wrong unordered triple in $V$ contributes at least $6/(N\log T)^3$ to the failure probability. This proves (1).

Finally, if both colors meet the degree condition, the two sets given by (1) have intersection of size $o(N)$. Every triple in their intersection is wrong for one of the sets, so the number of such triples is $O(N^3(\log T)^5/T)$. Removing the intersection preserves (1), giving the disjoint sets claimed above.

## 3. A smaller set with minority density of order 1/T

Fix $\gamma>0$. Even if only $\gamma T$ positions of an optimum have degree 78, there is a set of size at least $c_\gamma N$ with minority density at most $C_\gamma/T$. Constants here may also depend on the fixed range of $K/T$. This variant is useful when testing a strict quantitative saving.

For each degree-78 position $i$ choose a witness pair $P_i$ such that $P_i\cup\{i\}$ is omitted. Sample the degree-78 positions independently with probability $1/80$. Keep a sampled $i$ only if no endpoint of $P_i$ and no other completion of $P_i$ to an omitted triple was sampled. There are at most $2+77$ exclusions by the degree cap. The expected number retained is at least
$$
\gamma T(79/80)^{79}/80\ge\gamma T/240.
$$
Fix a retained set $J$ of at least this size. First reveal every position outside $J$. Conditional on this history the supports of the remaining marginals are disjoint. Indeed $i$ must make a wrong triple with the revealed pair $P_i$, whereas every other member of $J$ must make a right one. Exactness is available as before since $h_s\le26T$.

Apply the random-order argument just to $J$ with equal weights, exposing a random number of positions below $\lfloor|J|/2\rfloor$. The initial average entropy is at most $\log(N/|J|)$ by disjointness and concavity of the logarithm. The final conditional entropy is at least $\log(D/K)$ as before, since the positions of $J$ have degree 78. Thus the entropy drop is $O_\gamma(1)$ and the bound in (2) becomes $O_\gamma(1/T)$. By disjointness and convexity, with $m$ positions left, the expected squared norm of their average marginal for fixed $m$ is at most $K/(Dm)=O_\gamma(1/N)$. Choose a history with both estimates up to a factor of three, and retain vertices with $\mu(v)\ge1/(2N)$. The same mass and triple count gives the claim.

## 4. A saving on an induced subcoloring

At the prescribed price either on the original host or on a subset of at least $cN$ vertices, one color satisfies, for every pair of optimizers,
$$
\frac{s h_s+2s h_{2s}}{AT}\le\frac35-\frac1{780}+o(1).
$$
The same holds for the local averages.

Indeed, if some red first-price optimum has at least $T/2$ saturated positions, apply Section 3 with $\gamma=1/2$ to obtain a linear-sized set $V$ with blue density $O(1/T)$. No blue first-price optimum on $V$ can have $T/2$ saturated positions. Otherwise Section 3 applied inside $V$ gives a subset of positive relative size in $V$ with red density $O(1/T)$, impossible. If no such red optimum exists initially, use red on the whole host.

For the chosen color, counting inactive positions as having degree zero gives $3h_s\le77.5T$. Now apply the [two-price comparison](Twins.md#3-paying-for-the-second-scale), in the form
$$
s h_s+2s h_{2s}\le\frac25(AT+1)+\frac35 s h_s,
$$
and use $s\le A/78$. The comparison requires only that the new host have at least $2T^2$ vertices, which holds here. The parameters $T,A,s$ are unchanged. If the new host must also have at least $2^A$ vertices one can start with $N\ge2^A/c$.

This argument does not transfer the saving back from the induced subcoloring to the original host. The [conditional construction](Boundary.md) has large subsets favoring opposite colors.
