# Selecting a blue clique when red links stay sparse

**Partial result for the [two-order problem](TwoOrders.md).** The full quadratic bound is open here. The main result combines the [common-receiver test](Extensions.md) with a new test on red link graphs. It allows the two tests to alternate arbitrarily during a single construction of a blue clique.

An important distinction is the set on which triangles are counted. [The seven-role argument](Extensions.md#5-when-seven-point-patterns-are-frequent) gives individual sets with few link triangles. Those sets may depend on the vertex, and triangles may concentrate on smaller subsets. We prove the quadratic bound if sparsity persists down to a specified smaller size. We then describe precisely how the two kinds of sparsity can still coexist in a hypothetical counterexample. [An alternative argument](LinkOverlap.md) allows a single-scale triangle bound with a condition on overlap.

## 1. A sufficient condition

Let $n\ge 2^{t^2}$ for sufficiently large $t$. Color triples red or blue. A red link $L_x$ joins $y,z$ if $xyz$ is red. Use ordered edge and triangle densities, dividing by the square and cube of the set size respectively. Repeated vertices contribute zero.

Fix constants $A\ge1$ and $0<\beta<1$. Put
$$
D=A+6,\quad B=128D/\beta,\quad h=\lfloor t^{1-\beta}\rfloor,\quad
M=\lceil n^{t^{-\beta}}\rceil,\quad
\tau=t^{-D},\qquad \lambda=2^{-Bt}.
$$
A qualifying source $(Q,d)$ is any of the [weighted tests](Extensions.md#2-the-weights-and-the-two-cutoffs) with $6\le |Q|\le21$. A receiver misses at most $d$ pairs of $Q$ in red. Write $E_d(Q;U)$ for those receivers in $U\setminus Q$.

**Theorem.** Suppose every $U$ of size $u\ge n^{t^{-\beta/2}}$ has at least one of the following.

1. A qualifying source in $U$ with at least $u/t^A$ receivers in $U$.
2. A point $x\in U$ and $Y\subseteq U\setminus\{x\}$ of size at least $u/t^A$ such that every $M$-set in $Y$ has triangle density in $L_x$ at most $\lambda\tau/16$.
3. A point and set as in 2, with the triangle condition replaced by the absence of a clique of size $h$ in $L_x[Y]$.

Then there is a blue $t$-clique or a 22-set with at most 439 blue triples or a 23-set with at most 511. When only 2 and 3 are used, the conclusion is a blue $t$-clique regardless of the 22- and 23-point counts.

In particular, when the first test always fails, one suitable pivot on each large subset suffices. No single set of good vertices needs to work for all links. The second test even permits triangles throughout the link. The fixed size $M$ is substantially smaller than the minimum $u$ in the hypothesis.

## 2. What failure forces on the same set

Here is a stronger formulation. Suppose the coloring avoids all three conclusions of the theorem. Then there exist $U$ of size $u\ge n^{t^{-\beta/2}}$ and a graph $F$ on $U$ of maximum degree at most $u/t^{A+2}$ satisfying **both** statements below. This graph is the union of the red links of fewer than $t$ previously chosen vertices, themselves forming a blue clique. Every point of $U$ forms blue with every pair of that clique.

* For every qualifying $(Q,d)$ in $U$,
$$
\left| E_d(Q;U)\setminus\bigcup_{x\in Q}N_F(x)\right|< u^{1-1/t}. \tag{1}
$$
* Take **any** $x\in U$ and **any** $Y\subseteq U\setminus(\{x\}\cup N_F(x))$ of size at least $u^{1-1/t}$. There exist $T\subseteq Z\subseteq S\subseteq Y$ with $|T|\ge M$ such that
  1. $L_x[T]$ has ordered edge density greater than $\tau$.
  2. $L_x[Z]$ contains a clique of size $h$.
  3. Every distinct pair in $Z$, even a nonedge, has at least $\lambda |S|$ common neighbors in $L_x[S]$.

In fact $|Z|\ge |S|\tau^{\lceil3\log_2|S|/(Bt)\rceil}/2$. The second statement is a concentration requirement on each link. Its three properties concern one nested choice of sets.

To deduce the theorem, first note that $u^{-1/t}$ is smaller than every fixed inverse power of $t$ here. The at most 21 excluded neighborhoods and (1) rule out alternative 1. In alternatives 2 and 3, deleting $N_F(x)$ still leaves at least $u^{1-1/t}$ points. The second property rules out 3. For 2, count ordered triangles with first two vertices in $T$ and third in $S$. There are more than $\tau |T|^2\lambda |S|$ by properties 1 and 3. Adjoin to $T$ a uniform $|T|$-subset of $S$. In expectation this union has more than $\tau\lambda |T|^3$ ordered triangles, so one such union has triangle density greater than $\tau\lambda/8$. Sampling an $M$-set from the union loses a factor at most two for large $M$, by the ratio of injective to unrestricted triple counts. This contradicts 2.

## 3. Finding many common neighbors at controlled cost

Let $G$ be a graph on $w\ge M$ vertices with ordered density greater than $\tau$. Set $k=\lceil 3\log_2 w/(Bt)\rceil$. Choose $k$ independent uniform vertices and let $Z$ be their common open neighborhood. By convexity the expected size is at least $w\tau^k$. A pair with fewer than $\lambda w$ common neighbors belongs to $Z$ with probability at most $\lambda^k$. The probability of even one such pair is at most $w^2\lambda^k\le1/w$. The bad outcomes contribute at most one to the expected size. Since $w\tau^k\ge2$ for large $t$, there is a choice with no bad pair and
$$
|Z|\ge w\tau^k/2.
$$
This is the dependent random choice argument. In terms of $L=\log_2 w$, the new logarithmic size is at least
$$
\left(1-\frac{3D\log_2 t}{Bt}\right)L-D\log_2 t-1. \tag{2}
$$
The dependence on the *current* size in (2) is important. Charging every such operation according to the initial pool size would give too large a loss.

## 4. Proof by selecting pivots

Start on the set of size $\lfloor n^{1/400000}\rfloor$ supplied by [the simultaneous copying argument](Extensions.md#3-making-the-copying-argument-simultaneous). On this set, whenever a qualifying source has $m$ receivers in any subset, one of its points has a link without a $K_j$, for some $2\le j\le5$, on at least $m/21!$ of these receivers. This follows by assigning the same weights to that fraction of receivers as in [the weighted test](Extensions.md#2-the-weights-and-the-two-cutoffs). If no receiver test is to be used, start on the entire host.

Maintain a decreasing pool and a list of selected pivots whose triples are blue. The current pool is blue with each pair of selected pivots. Each pivot's red link is kept on the list, restricted to the current pool. Each link has one of three statuses.

* It has no $K_h$.
* It has density at most $\tau$ on every subset of size at least $M$.
* It awaits a first application of Section 3. The set $Y$ where it was added lacks the configuration of Section 2 for that pivot, and this absence is inherited by all subpools.

Before choosing a pivot, if any link has density greater than $\tau$, do the following and then recheck the list.

* For a link with no $K_h$, restrict to the open neighborhood of a point of at least the average degree. The pool retains at least a $\tau$ fraction, and this graph's clique number drops by at least one.
* For a link awaiting Section 3, apply it with $S$ equal to the current pool. Keep $Z$. If the graph on $Z$ contains no $K_h$, use the first status from now on. If it contains a $K_h$, no $T\subseteq Z$ of size at least $M$ can have density greater than $\tau$. Such a $T$ would give the forbidden configuration in $Y$. Use the second status from now on.

In particular the third status must be kept available when a newly added link has low density. Its density might increase much later. A link in the second status needs no further operation.

Once all densities are at most $\tau$, the union of the old links has average degree at most $t\tau w$ in the pool of size $w$. Keep the set $U$ of points of union degree at most $2t\tau w$. Then $u\ge w/2$, and the induced union $F$ has maximum degree at most $4t\tau u\le u/t^{A+2}$.

If (1) fails, use the qualifying source and only the receivers counted on the left of (1). Choose the pivot from this source by the copying result above. Take the guaranteed set of at least $u^{1-1/t}/21!$ receivers as the new pool. The pivot's link has the first status since $h\ge5$.

Otherwise, if the second statement of Section 2 fails, take the witnessing $x,Y$. Choose $x$ as pivot and keep $Y$ as the new pool. Its link has the third status. If neither step is possible, we have proved Section 2. When using only tests 2 and 3 in Section 1, skip the receiver step and use the same argument without (1).

In either pivot step the new pool avoids every neighbor of the new pivot in $F$. This preserves the invariant on pairs of selected pivots. Thus reaching $t$ pivots proves the blue conclusion.

**Size check.** Each pivot costs a factor of at most two for the trimming, then a change in logarithmic size bounded by
$$
L_{\rm new}\ge(1-1/t)L-1-\log_2(21!).
$$
There are at most $t$ pivot steps, at most $t$ applications of (2), and at most $th$ neighborhood restrictions. Put $q=1-3D\log_2 t/(Bt)$. The total additive loss in log size is $O_D(t^{2-\beta}\log t)$. For any prefix of the process, its remaining log size, allowing one last trimming, is at least
$$
(1-1/t)^t q^t\log_2\lfloor n^{1/400000}\rfloor
-O_D(t^{2-\beta}\log t).
$$
Indeed each additive cost is multiplied only by factors at most one. Now $(1-1/t)^t\ge1/4$ and $\ln q\ge-2(1-q)$ for large $t$, giving $q^t\ge t^{-\beta/8}$ since $6D/(B\ln 2)<\beta/8$. Using $\log_2 n\ge t^2$, the lower bound exceeds $t^{-\beta/2}\log_2 n$ for large $t$. This proves all the required size conditions by induction, including those during a delay before applying Section 3.

## 5. Applying this to sets with few triangles overall

Continue with $U,F$ from Section 2, so the receiver bounds hold on the very same set. Fix $x$ and suppose a set $Y$ outside $\{x\}\cup N_F(x)$ satisfies
$$
|Y|\ge u^{1-1/(5t)},\qquad
\text{triangle density of }L_x[Y]\le\delta=u^{-1/(10000t)}.
$$
These are the sizes from [the seven-role result](Extensions.md#5-when-seven-point-patterns-are-frequent). Put $s=\delta^{1/3}$. There is a set $P\subseteq Y$ of size at least $s|Y|/2$ with link **edge** density at most $2s$. If the edge density on $Y$ is below $s$, take $P=Y$. Otherwise, writing $m=|Y|$, the sum of squared degrees is at least $s^2m^3$. Points of degree less than $sm/2$ contribute at most $s^2m^3/4$. The sum over all ordered edge counts within the neighborhoods is at most $\delta m^3$, since it counts ordered triangles. Thus some neighborhood of size at least $sm/2$ has edge density at most $2s$.

Now repeatedly apply Section 2 inside what remains of $P$ and remove just the set $T$ each time. Stop when fewer than $u^{1-1/t}$ points remain. This is less than half of $|P|$ for large $t$. The resulting disjoint $T_i$ have size at least $M$ and satisfy
$$
\tau\sum_i |T_i|^2 \le 2s |P|^2,\qquad
\sum_i |T_i|\ge |P|/2.
$$
Consequently there are at least $\tau/(8s)$ sets by Cauchy–Schwarz, and each has size at most $\sqrt{2s/\tau}\,|P|$. This number of sets grows faster than every power of $t$. Each set carries the triangle witnesses and accompanying $h$-clique from Section 2. Only the $T_i$ are asserted disjoint. The witnessing vertices may be shared.

**When the seven-role argument supplies these sets.** On $U$ use any labeled seven-point pattern with at most two unspecified triples, and choose a role $x$ outside both omissions. Count only placements where each of the six pairs from $x$ avoids $F$. If the probability on independent uniform draws is at least $\delta$, at least $\delta^{2000}u$ pivots have such a $Y$ outside their $F$-neighborhood. Indeed in the [copying proof](Extensions.md#5-when-seven-point-patterns-are-frequent), keep the six pair restrictions as part of the initial event. Each eligible set for a replacement is already outside $N_F(x)$. The earlier statement used a host of size at least $2^{c t^2}$, but its proof needs only $t\log t=o(\log u)$. Here $\log_2 u\ge t^{2-\beta/2}$, which suffices to find the four final copies of $x$. The final blue count is again 439.

This is a dichotomy. If the compatible seven-point patterns are infrequent, the last paragraph gives no pivot. If they are frequent, the concentration estimate applies to many pivots, but does not yet exclude their disjoint dense sets. Also, the bound on all receivers in Section 2 has a polynomial error from $F$, whereas the sharper bound (1) applies to receivers avoiding the indicated neighborhoods. These are the remaining gaps in this approach.

[Lean](Erdos161ThinLinks.lean) checks finite inequalities in the selection, sampling, size and disjointness arguments. The dependent random choice, iteration and asymptotic conclusions are written proofs.
