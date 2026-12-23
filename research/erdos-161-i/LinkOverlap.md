# A single-scale test using overlap of sparse sets

The [first argument](ThinLinks.md) allows strongly concentrated sets but tests triangles on smaller subsets. Here **one triangle count per chosen set suffices**, under a condition on how often pairs occur in these sets and their red neighborhoods. The theorem allows different red densities, including densities tending to zero.

## 1. A selection principle

Fix $K\ge1$. For $n\ge 2^{C t^2}$ with a sufficiently large constant $C=C(K)$ and large $t$, consider every induced set $U$ of size $u\ge\sqrt n$. Write $\delta=u^{-1/(10000t)}$. Densities are ordered and normalized by the full power of the set size.

Suppose in every $U$ there is a fixed pivot $x$ in $U$ and a distribution on sets $Z\subseteq U\setminus\{x\}$ with

* $|Z|\ge u^{1-1/(4t)}/2$ always,
* expected edge density of the red link $L_x[Z]$ at most $2\delta^{1/4}$,
* for all distinct $y,z\in U$,
$$
\mathbb E\frac{\mathbf 1_{\{y,z\in Z\}}}{|Z|^2}\le \frac{K}{u^2}. \tag{1}
$$

Then there is a blue clique of size $t$. The pivot may vary with $U$. We give a version with random pivots below.

**Proof.** On the current pool of size $w$ let $F$ be the union of the previous pivots' red links, initially empty. Write $\epsilon$ for its ordered density. Trim the pool to $U$ of vertices of $F$-degree at most $2\epsilon w$. At least half survive, including when $\epsilon=0$. Thus $F[U]$ has density at most $4\epsilon$ and maximum degree at most $4\epsilon u$.

By (1) the expected density of $F[Z]$ is at most $4K\epsilon$. Also each $y\in U$ satisfies
$$
\mathbb E\frac{\mathbf 1_{\{y\in Z\}}}{|Z|}\le 2K/u
$$
by summing (1) over $z\ne y$ and using $|Z|\ge2$. Consequently the expected fraction of $Z$ adjacent in $F$ to the fixed $x$ is at most $8K\epsilon$. If $\epsilon\le 1/(64K)$, a choice exists that loses at most half of $Z$ to these neighbors and for which the combined density of $F[Z]$ and $L_x[Z]$ is at most $2(4K\epsilon+2\delta^{1/4})$, by Markov's inequality and a union bound.

Select $x$, delete its $F$-neighbors from $Z$ and keep the rest as the next pool. All pivots remain blue because each later choice survives the restrictions from pairs of earlier choices. The new union density is at most
$$
32K\epsilon+16\delta^{1/4}\le 32K(\epsilon+\Delta),
\qquad \Delta=n^{-1/(80000t)}.
$$
Here $u\ge\sqrt n$. Thus after $i\le t$ steps the density is at most $(64K)^i\Delta$, smaller than $1/(64K)$ for $C$ sufficiently large. The logarithmic size falls from $L$ to at least $(1-1/(4t))L-3$ in each step. After $t$ steps it is at least $(3/4)\log_2 n-3t$, so all trimmed sets satisfy the size requirement. This proves the selection principle.

**Random pivots.** For a joint distribution on $(x,Z)$ the proof works if the expected fraction of $F$-neighbors of $x$ in $Z$ is at most $1/8$. One sufficient condition, in addition to (1), is
$$
\mathbb E\frac{\mathbf 1_{\{x=y,\ z\in Z\}}}{|Z|}\le \frac{J}{u^2}\quad (y\ne z)
$$
for $J\le 2^t$, increasing $C$ if necessary. Indeed the expected fraction is then at most $4J\epsilon$ and the induction makes this at most $1/8$. The two Markov failure probabilities are at most $1/4$ and $1/2$.

## 2. A test on red link triangles

In each $U$, fix $x$ and a distribution on $Y\subseteq U\setminus\{x\}$ of variable size $m\ge u^{1-1/(5t)}$ with triangle density at most $\delta$ in $G=L_x[Y]$. These are exactly the size and triangle-density exponents of [the seven-point calculation](Extensions.md#5-when-seven-point-patterns-are-frequent). The following additional test makes them sufficient.

For each $Y$ write $p$ for the ordered density of $G$ and $c_Y(y,z)$ for the number of common neighbors of $y,z$ in $G$. Set $H_Y(y,z)=0$ when either point is outside $Y$. For distinct points in $Y$ set
$$
H_Y(y,z)=
\begin{cases}
1/m^2 & p\le\delta^{1/4},\\
c_Y(y,z)/(p^2m^3) & p>\delta^{1/4}.
\end{cases}
$$
It suffices that $\mathbb E_Y H_Y(y,z)\le K/u^2$ for every distinct pair. For example, if $Y=U\setminus\{x\}$ and $p>\delta^{1/4}$, this asks that every pair have at most a constant times $p^2m$ common neighbors. For densities bounded below by a constant that requirement is automatic.

If $p\le\delta^{1/4}$ take $Z=Y$. Otherwise choose a vertex $a$ of degree at least $pm/2$ with probability proportional to its squared degree and take $Z=N_G(a)$. The sum of the squared degrees used is at least $3p^2m^3/4$ by Cauchy–Schwarz and the degree cutoff. The expected edge density in $Z$ is at most
$$
\frac{\delta m^3}{3p^2m^3/4}\le 2\delta^{1/2},
$$
because the sum of ordered internal edge counts over all neighborhoods counts the ordered triangles. Also the conditional expectation of $\mathbf 1_{\{y,z\in Z\}}/|Z|^2$ is at most $4 H_Y(y,z)/3$, since the squared degree cancels. Finally
$$
|Z|\ge \tfrac12 u^{1-1/(5t)-1/(40000t)}\ge \tfrac12 u^{1-1/(4t)}.
$$
Section 1 applies with the constant enlarged by a factor $4/3$.

## 3. A symmetric version using all links together

Here is a case where one need not find distributions of point-specific sets. Suppose that in every $U$ as above

1. the ordered triangle count summed over all red links on $U$ is at most $\delta u^4$,
2. for any two distinct $y,z\in U$ the intersection of their red links on $U$ has at most $K p^2 u^2$ ordered edges, where $p$ is the ordered red triple density on $U$.

Then there is a blue $t$-clique. In particular a sparse-receiver regime with these two extra bounds is settled even if none of the receiver steps is available.

Indeed suppose there is no such clique. A uniformly sampled $t$-set must contain a red triple, giving $p\ge u(u-1)(u-2)/(u^3\binom t3)\ge 1/(2\binom t3)$. For an ordered pair $x,a$ let $Z_{xa}$ be its red completion set, empty if $x=a$. Sample $(x,a)$ with weights $|Z_{xa}|^2$, using only pairs with $|Z_{xa}|\ge pu/2$. The sum of the weights is at least $3p^2u^4/4$. Use $x$ as the pivot and $Z=Z_{xa}$. For large $t$, the size requirement holds, and the expected link density on $Z$ is at most $4\delta/(3p^2)\le2\delta^{1/4}$. Again this follows by counting ordered triangles.

For distinct $y,z$, the number of pairs $(x,a)$ with both $y,z\in Z_{xa}$ is exactly the ordered edge count of $L_y[U]\cap L_z[U]$. Thus (1) holds with $4K/3$. For the pivot-endpoint condition the numerator after cancellation is at most $u^2$ for fixed pivot and endpoint, so one can take $J=4/(3p^2)\le2^t$. This proves the claim.

## 4. What survives without the intersection bound

Here one triangle bound on the **whole host** suffices. Let $n\ge 2^{t^2}$ and $\eta=n^{-c/t}$ for any fixed $c>0$. Suppose the ordered triangle count summed over all red links is at most $\eta n^4$. We make no assumptions on smaller sets. Put
$$
m=\min\left(t,\left\lfloor\frac{\log_2(1/\eta)}{64\log_2(8t)}\right\rfloor\right).
$$

If there is no blue $t$-clique, there are $m$ disjoint ordered groups $A_1,\ldots,A_m$ of **two** vertices each and a disjoint set $Y$ of size at least $n\eta^{1/32}$ with the following properties.

* Each pair $A_i$ forms red with every later point, including every point of $Y$.
* Triples taking one point from each of three different pairs are blue. So are triples taking one point from each of two different pairs and one from $Y$.
* The union $G$ of the red links of all $2m$ endpoints on $Y$ has maximum degree at most $\eta^{1/5}|Y|$.

Thus every $G$-independent blue set in $Y$ admits **all** $2^m$ choices of one point per pair as blue extensions. In particular $m=t$ is impossible. If there are also common-receiver bounds $|E_d(Q)|\le\eta n$ on the original host, each persists inside $Y$ with fraction at most $\eta^{31/32}$ by the size bound alone.

**Construction.** In a pool of size $w\ge n\eta^{1/32}$ sample $2t$ points without replacement. There must be more than $t$ red triples on them, since deleting a point per red triple would otherwise leave a blue $t$-set. Thus the red density on distinct triples exceeds $t/\binom{2t}3$. With the full-power normalization it is at least $1/(2t^2)$ for large $t$. At least $w^2/(5t^2)$ ordered pairs $x,a$ therefore have at least $w/(4t^2)$ common red completions in the pool, by averaging.

In the full host write $R_{xa}$ for the set of red completions of $xa$. The sum over ordered pairs of the ordered edge count of $L_x[R_{xa}]$ is at most $\eta n^4$. This is exactly the count of ordered link triangles. Hence at most $2\eta^{1/2}n^2$ pairs have more than $\eta^{1/2} n^2$ such edges at either endpoint. Maintain maximum degree at most $\eta^{1/4}n$ for every old endpoint link on the current pool. The old links therefore exclude at most $2t w\eta^{1/4}n$ more ordered pairs. Together these two exclusions total less than $w^2/(5t^2)$ for large $t$, since $\eta\le 2^{-ct}$.

Choose a remaining pair with the specified completion count. Keep only its red completions in the pool. Delete the neighbors of both endpoints in all old links. In each of the two new links delete points whose degree exceeds $\eta^{1/4} n$. The edge bound on $R_{xa}$ shows that the new links cost at most $2\eta^{1/4}n$ points in total. The old links cost at most $4t\eta^{1/4}n$. This leaves at least $w/(8t^2)$ points. At every stage the size is at least
$$
n(8t^2)^{-m}\ge n\eta^{1/32}.
$$
The stated colors follow by the successive exclusions. At the end $2t\eta^{1/4}n\le\eta^{1/5}|Y|$, as required.

**How the extensions must fail.** Fix $0\le r<m$. Every blue set $W\subseteq Y$ of size $t-m+r$ must require at least $r+1$ vertices to cover the edges of $G[W]$. Otherwise remove the cover and add one point from every pair. More precisely, after deleting any $d\le r$ points of $W$, at least $r+1-d$ different groups must have a link edge from **each** of their two endpoints on the surviving points. Otherwise take a usable endpoint from every group except those, again reaching $t$ points.

A maximal matching covers every edge by its endpoints, so $G[W]$ must have a matching of size at least $j=\lceil(r+1)/2\rceil$. In a uniform ordered sample of $t-m+r$ distinct vertices of $Y$, a specified matching on the positions occurs with probability at most $(2\eta^{1/5})^j$ by successive exposure and the maximum degree bound. There are at most $t^{2j}$ possible placements. Consequently
$$
\Pr_{W\in\binom{Y}{t-m+r}}(W\text{ blue})\le
(2t^2\eta^{1/5})^j\le\eta^{(r+1)/12}.
$$
In particular, taking $r=m-1$ makes the density of blue $(t-1)$-cliques at most $2^{-\Omega_c(t^2/\log t)}$. The argument does not give an opposing lower bound for that density.

The previous results do not supply either overlap bound in general. The [common-receiver counts](Extensions.md) concern simultaneous red completions of many pairs of a qualifying source. Here even two link graphs with no such source can have large intersection. The two problems of controlling these intersections and handling concentration on smaller subsets remain.

[Lean](Erdos161ThinLinks.lean) checks selected numerical inequalities, including the density recurrence and size comparison. The distribution and clique arguments are written proofs.
