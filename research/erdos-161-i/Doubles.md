# Using both endpoints of a pair

Two results address the [linear family of separated pairs](Pairs.md#6-linearly-many-groups-using-the-sparse-cover). The first is an exact test on any such family. The second is a sufficient condition on the red completions in the host. It allows simultaneous use of both endpoints, including when the graph alone does not guarantee $t$ independent vertices.

The [companion argument](Separated.md) increases the available number of groups from approximately $t/(hK)$ to approximately $t/K$ for **each fixed group size** $h$, at the cutoff $1-t^{-2}$. Section 5 below applies the test to these larger families.

## 1. Exact test on a family of pairs

Suppose a graph $G$ covers every red triple. Let $A_1,\ldots,A_m$ be disjoint pairs with no graph edge joining two different pairs. All triples on three different pairs are automatically blue.

For $D\subseteq\{1,\ldots,m\}$, intended as the set of pairs to be taken in full, put
$$
U_j(D)=\{x\in A_j:\ A_i\cup\{x\}\text{ is blue for every } i\in D\setminus\{j\}\}.
$$
Call $D$ feasible if $U_j(D)=A_j$ for every $j\in D$. Let $b(D)$ count the indices outside $D$ where $U_j(D)$ is empty. Then the largest blue clique in the union has size exactly
$$
m+\max_{D\ \mathrm{feasible}}\bigl(|D|-b(D)\bigr). \tag{1}
$$
Indeed a clique taking both points of every pair indexed by $D$ must obey every one of the indicated tests. For a feasible $D$, take both there and one available point from each other nonempty $U_j(D)$. These choices can be made independently. Conversely every blue set gives such a feasible $D$ by recording precisely the pairs it uses in full.

This accounts for all overlaps in the restrictions. In particular a pair outside $D$ can lose its two endpoints to two different members of $D$. Counting only pairs ruled out completely by a single member would miss these losses. The target on this family is $|D|-b(D)\ge t-m$. For $m<t/2$ even taking every endpoint would be insufficient.

## 2. A sufficient condition that forces a blue t-clique

In a host of $n$ vertices assign **every** red triple to one of its covering edges. This time use no heavy-edge cutoff. Equivalently, each edge $e$ has a set of $w_e$ assigned red completions and the resulting lists account for each red triple exactly once. Take $2\le t$ and $s=n/(t-1)\ge2$. Write $u_+=\max(u,0)$ and define
$$
B_s(w)=\min\left\{1-\frac{(1-w/s)_+^3}{6},\
                  \frac{3sw}{s^2-1}\right\}.
$$

**Theorem.** A blue $t$-clique exists if some assignment satisfies
$$
\sum_{e\in G} B_s(w_e)<\frac{n(s-1)}2. \tag{2}
$$
This criterion uses no local density tests. The first term saves a positive amount for every edge with fewer than $n/(t-1)$ assigned red completions. The second makes unused edges free and gives a smaller cost for very short lists.

For example, at graph density at most $K/t$, a bound $w_e\le n/(2t)$ for all edges suffices for every fixed $K<48/47$ and all sufficiently large $t$ with $n\ge 2^{t^2}$. Indeed each cost is at most $47/48$. More generally, if at least a fraction $\rho$ of the edges have $w_e\le c n/t$ with $0\le c<1$, then
$$
K\left(1-\rho(1-c)^3/6\right)<1
$$
suffices in the same range. On the other side, if the target clique is absent, **every assignment** must satisfy
$$
\sum_e (1-w_e/s)_+^3 \le 6\left(|E(G)|-\frac{n(s-1)}2\right).
$$
This is particularly restrictive near the minimum possible graph size.

## 3. Deciding when a second endpoint can stay

Give vertices independent uniform priorities on $[0,1]$, earlier meaning smaller. Ties have probability zero. Each edge $e$ gets a threshold $\tau_e\in[0,1]$. Keep a vertex if it passes all the following tests, using the original priorities.

* As the later endpoint of $e$, it passes if its priority is at most $\tau_e$ and all assigned completions of $e$ come after it. The earlier endpoint passes this test automatically.
* As an assigned completion of $e$, it fails if both endpoints precede it and both have priorities at most $\tau_e$.

The kept set is blue. If both endpoints of an assigned edge survive, the later one forces every assigned completion to come after both, and the completion test rejects all of them.

For a vertex of priority $x$, write $w=w_e$ and $\tau=\tau_e$. Its probability of passing the endpoint test for $e$, conditional on $x$, is
$$
f_\tau(x)=
\begin{cases}
1-x+x(1-x)^w & x\le\tau,\\
1-x & x>\tau.
\end{cases}
$$
For each of the $w$ completions the corresponding conditional probability is $g_\tau(x)=1-\min(x,\tau)^2$.

With the vertex's priority fixed, all its pass events are increasing functions of the other priorities. Thus their intersection probability is at least the product of their probabilities. For completeness, in one coordinate the nonnegative covariance of two increasing functions follows by averaging $(f(X)-f(X'))(g(X)-g(X'))\ge0$ over independent copies. Conditioning on one coordinate and inducting proves this for product measures, since conditional means remain increasing. Apply it repeatedly to the indicators.

Let $L_v(x)$ be the logarithm of the resulting product for vertex $v$, using natural logarithms. The tangent inequality for the exponential at $(s-1)\log(1-x)$ gives
$$
\exp(L_v(x))\ge(1-x)^{s-1}
\left(1+L_v(x)-(s-1)\log(1-x)\right).
$$
Integrate and sum over vertices. Each edge contributes twice as an endpoint test and $w$ times as a completion test. Since $\int_0^1(1-x)^{s-1}\log(1-x)\,dx=-1/s^2$, the expected kept size is at least
$$
\frac ns+\frac{n(s-1)-2\sum_e C_s(w_e,\tau_e)}{s^2},
\qquad
C_s(w,\tau)=-s^2\int_0^1(1-x)^{s-1}
\left(\log f_\tau(x)+\tfrac w2\log g_\tau(x)\right)\,dx. \tag{3}
$$
One may use these integral costs directly. The thresholds are chosen edge by edge. We next show that a choice with cost at most $B_s(w)$ always exists. Equation (2) then makes the expectation strictly greater than $n/s=t-1$.

## 4. Bounding the costs

**Taking $\tau=1$.** The probability of failing the endpoint test is at most $wx^2$, and $f_1(x)\ge1-x$. Using $-\log z\le(1-z)/z$ and $g_1(x)=1-x^2\ge1-x$ gives
$$
C_s(w,1)\le\frac{3s^2w}{2}\int_0^1 x^2(1-x)^{s-2}\,dx
=\frac{3sw}{s^2-1}.
$$

**Allowing a short interval of priorities.** The cost at $\tau=0$ is one. For $x\le\tau$ the endpoint gain satisfies
$$
\log\frac{1-x+x(1-x)^w}{1-x}\ge x(1-x)^w
$$
by $\log z\ge1-1/z$ and $1-x+x(1-x)^w\le1$. For the completion cost, integrate $-\log(1-\min(x,\tau)^2)=\int_0^{\min(x,\tau)}2u/(1-u^2)\,du$ in the opposite order. This gives
$$
1-C_s(w,\tau)\ge s^2\int_0^\tau x(1-x)^{s-1}
\left((1-x)^w-\frac{w/s}{1+x}\right)dx .
$$
For $w\ge s$ keep $\tau=0$. Otherwise set $c=w/s$ and $\tau=(1-c)/s$. Put $y=sx$. For $0\le y\le1-c$, Bernoulli's inequality gives
$$
(1-x)^{s-1}\ge1-y,\qquad
(1-x)^w-\frac{c}{1+x}\ge1-cy-c\ge0 .
$$
The product of the two lower bounds is $1-c-y+cy^2\ge1-c-y$. Hence
$$
1-C_s(w,\tau)\ge \int_0^{1-c} y(1-c-y)\,dy=\frac{(1-c)^3}{6}.
$$
Choosing the better of the two thresholds proves (2).

## 5. How many pairs must cause trouble?

Assume the hypotheses of [the separated group theorem](Separated.md#1-result). Fix $h>K$ an integer. We can choose $m$ disjoint internally blue groups of size $h$, with $m/t\to 1/K$, and no graph edges between different groups. If the construction gives more groups, discard the excess. Denote their union size by $N=mh$.

Every red triple on this union has exactly two points in one group, and **only that pair** is in $G$. For an internal pair $e$ let $w_e$ count the outside points in the union that give red with it. There is no assignment ambiguity. Write $s'=N/(t-1)$. The estimate with $\tau=1$ in Section 4 works for every $s'>1$, even when $s'<2$. The cost one at $\tau=0$ also works throughout this range. Consequently absence of a blue $t$-clique implies
$$
\frac{1}{m\binom h2}\sum_e \min\left\{1,\frac{3s'w_e}{(s')^2-1}\right\}
\ \ge\ \frac{s'-1}{h-1}. \tag{4}
$$
This can be used as a test on **any** such family with $N\ge t$, independently of the way it was found. A strict failure forces a blue $t$-clique in the union. When $s'\ge2$ the cubic term in (2) can replace the one in (4).

For example, for each $0<\eta<1/K$ choose $h$ sufficiently large in terms of $K,\eta$. Then for large $t$ at least a fraction $1/K-\eta$ of the internal pairs have
$$
w_e\ge \frac{\eta h}{12K}.
$$
Indeed the right side of (4) exceeds $1/K-\eta/2$ and pairs below this threshold contribute less than $\eta/2$ each to the average. The latter follows from $s'\to h/K$ and $3(h/K)(\eta h/(12K))/((h/K)^2-1)\to\eta/4$ as $h$ grows. Thus a few troublesome pairs, however large their individual red counts, cannot account for all failures.

For exactly two points per group, (1) is more informative than a sum of costs. If a pair indexed by $i$ is allowed to double with some set of other groups, any single representative is permitted there whenever both endpoints of that group are blue completions of $A_i$. The [one-pair extension](Separated.md#5-one-double-with-many-choices-of-representatives) gives linearly many alternatives for $i$, each with a linear family of such groups.

## 6. Why a proof using all the groups faces a barrier

Here is a **conditional** limitation. Suppose the quadratic-exponent bound $R_3(4,u)\le 2^{O(u^2)}$ fails. Fix $K>1$, choose an integer $C>1/(1-1/K)$, and take $t=Cu$, $b=\lceil t/K\rceil$. Use [the tournament construction](Completions.md#5-why-the-edge-count-alone-is-difficult) with $b$ equal tags, each carrying a coloring with no red four-clique and no blue $u$-clique. The hypothesis allows the size to exceed $2^{Dt^2}$ for any prescribed constant $D$ along arbitrarily large $u$. The construction's fourteen local counts depend only on the tag rule and the internal test family. A coloring with no red four-clique avoids that family by [the five-set count](Tournament.md#1-the-family-and-the-equivalence).

The graph is the union of the tag cliques, of density below $1/b\le K/t$. Choose a balanced tournament, with each outdegree and indegree between $\lfloor(b-1)/2\rfloor$ and $\lceil(b-1)/2\rceil$. Use the cyclic tournament for odd $b$ and delete one point from that on $b+1$ points for even $b$. A pair in tag $X$ gives blue with a vertex of another tag $Y$ exactly when $X\to Y$. Thus a blue clique can repeat at most one tag, and even the bound $b+u<t$ holds for large $u$. Every within-tag pair has about half of the host as forced red completions from other tags and about half as blue. All graph edges are retained under both cutoffs used here.

In any separated family of graph pairs the tags must be distinct. Two doubles are impossible because they would require opposite arrows. A single double permits other representatives only in out-neighbor tags. Thus any family using more than $1+\lceil(b-1)/2\rceil$ tags cannot double even one pair while retaining a representative of every other tag. This also shows conditional sharpness of the leading $1/K$ in [the number of separated groups](Separated.md).

The hypothesis remains unproved. This is no unconditional counterexample. It explains why forcing two simultaneous separated doubles in every putative counterexample would already imply the quadratic-exponent upper bound for $R_3(4,u)$.

## 7. Verification

The [Lean file](Erdos161Doubles.lean) checks the exact maximum for a prescribed set of doubles in the endpoint model, the rejection of a red triple by the priority rule, the log gain, the normalized linear estimate, the cubic arithmetic, and the final tangent comparison. It also checks several inequalities for [the weight argument](Separated.md). The probability, integration, spectral and asymptotic arguments are written proofs.

After building Erdos161Pairs.olean, run

~~~sh
lake env lean -o Erdos161Doubles.olean Erdos161Doubles.lean
~~~

The [local Ramsey assertion](Cover.md#1-statements-and-quantifiers) and the full triples case remain open. The 26-vertex test has not been shown to imply (2), and (1) can fail to give a net gain when the red completion sets are large.
