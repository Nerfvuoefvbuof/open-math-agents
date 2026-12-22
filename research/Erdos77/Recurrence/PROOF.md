# How often can optimal clique packings fail in Ramsey colorings?

**Partial progress on [Erdős 77](https://lefttosolve.com/p/Erdos77.erdos_77).** We exclude a range of ratios between failed orders and show that there are arbitrarily late intervals longer than a doubling on which all the packings exist. Infinitely many failures at more widely separated orders remain possible under the estimates proved here. Neither existence nor a value of the Ramsey limit follows.

## What counts as a failure?

Write $R_n=R(n,n)$, $M_n=R_n-1$ and $a_n=\log R_n$. All logarithms are natural. A critical coloring has $M_k$ vertices, two edge colors, and no monochromatic $k$-clique. A packing at size $j$ uses disjoint monochromatic $j$-cliques, with the color allowed to vary from clique to clique. We call it optimal if it leaves exactly $N\bmod j$ vertices uncovered in a host of size $N$.

Call $k$ a failed order if for some $3\le j\le\lceil k/2\rceil$ there exists a coloring avoiding monochromatic $k$-cliques with $24M_k/25\le N\le M_k$ and no optimal packing at that size. This includes the original question about critical colorings with $2j<k$. Each size is tested separately. The theorems are uniform over the colorings at an order.

## Results

* **Forbidden ratios.** For all sufficiently large failed $k$, every integer $\ell$ with $1.636k\le\ell\le2.1518k$ is successful. In particular $2k$ is successful.
* **Long intervals.** There are arbitrarily large integers $t$ for which every order in $[t,2.151t]$ is successful. If the failed orders have a natural density, it must be zero.
* **Frequency.** The lower ordinary density of successful orders exceeds $54.566\%$. Their lower logarithmic density exceeds $74.386\%$. Ordinary density uses counts up to $K$ divided by $K$. Logarithmic density uses the sum of $1/k$ up to $K$ divided by $\log K$.
* **Number of packings.** For every sufficiently large $k$, at least one of $k,2k$ has the following property. At that order, in every allowed host, each allowed size has at least $N^{0.0957N}$ distinct optimal packings. If $k$ fails, this number at $2k$ is at least $N^{0.18224N}$.
* **Implication for the limit.** Write $L=\liminf a_n/n$ and $U=\limsup a_n/n$. For $0<\alpha\le1/2$, failures at unbounded $k$ with $j\le\alpha k+1$ would give $L\le\alpha U$. In particular recurrence at any allowed sizes would give $U\ge2L$, hence $\limsup R_n^{1/n}\ge 2$ and nonconvergence. Eventual success alone would not prove convergence.

The graph arguments for disjoint packings and the frequency and counting results are paper proofs. The project includes a separate formal proof of the finite neighborhood estimates, a fractional analogue, and the exclusion of ratios from $1.636$ through $2$ for the necessary polynomial comparison itself.

## The single comparison forced by a failure

The packing argument below gives, for $k\ge4096$, the necessary condition
$$
 R_k\le 2^{45}j^{12} R_{j+2}
 \le 2^{48}k^{14}R_j
 \le 2^{48}k^{14}R_{\lceil k/2\rceil}. \tag{I}
$$
Indeed $M_k<2^{45}j^{12}R_{j+2}$ when a packing fails, and the quantities are integers. The second inequality uses the elementary two-step bound in the packing appendix. Taking logarithms proves the assertion $L\le\alpha U$ by using $a_j\le (U+\epsilon)j+O_\epsilon(1)$, dividing by $k$ and then letting $\epsilon$ decrease to zero. The first-moment bound gives $L\ge(\log 2)/2$. Since $0.3057161\cdot1.1336452002<0.34657359$, this excludes recurrence altogether for sizes $j\le0.3057161 k$ and thus for each fixed size. Any sequence of failures would have to use sizes growing at least linearly with the target.

The key local calculation is the following. Let $Y$ be a surviving set. In a coloring avoiding a monochromatic $K_k$, disjoint sets $A,B$ having respectively no red and no blue $K_p$ satisfy
$$
 6(|A|+|B|)\le5M_k \quad\text{if }2(p-1)<k.
$$
The proof below uses the same density of edges between the two sets in two applications of the [Xu, Xie and Radziszowski construction](https://www.cs.rit.edu/~spr/PUBL/paper45.pdf#page=3). Thus every vertex of $Y$ lies in a monochromatic $j$-clique if $|Y|>5M_k/6+1$ and $2(j-2)<k$, by considering its two neighborhoods.

There is also **no disconnected cut** when $|Y|>5M_k/6$ and $2(j-1)<k$ for $j\ge2$. If a cut had no crossing monochromatic $j$-clique, fix a vertex on each side and label every vertex by its color to the fixed vertex on the opposite side. A monochromatic $j$-clique of its label color either crosses already or can replace one vertex by the opposite fixed vertex to cross. Hence the two label classes violate the preceding inequality with $p=j$. This argument does not make the cliques disjoint.

## A separate formal obstruction for fractional packings

For clique size $j\ge2$, consider weights $y_v\le1$ whose sum on each monochromatic $j$-clique is nonpositive. A positive sum over the whole host obstructs a fractional perfect packing, in which nonnegative weights on cliques cover each vertex with total weight one. Conversely, finite linear programming duality gives such a witness whenever fractional perfection fails, by rescaling the separating vector. This duality interpretation is separate from the Lean statements about the weights. Fractional perfection and disjoint packing with a remainder are different properties.

If $2(j-2)<k$, then no such positive sum is possible whenever
$$
 6N>5M_k+6+6(j-1)R_j.
$$
Indeed the positive support has size less than $R_j$. Let $D$ be the total absolute value of negative weights and put $s=D/R_j$. For a positive total some vertex has weight greater than $s$. At most $(j-1)R_j$ vertices have weight below $-s/(j-1)$, including the case $s=0$ when there are none. In the remaining set the specified vertex belongs to a monochromatic $j$-clique. Its total weight is positive, a contradiction. Thus on $N\ge7M_k/8$ vertices with $2j\le k+1$, a positive witness forces $R_k\le25kR_j$. In the Lean definitions the parameter in the weight problem is $j-1$.

## Why doubling is special

Set $b=0.34657359$ and $B=1.1336452002$. The supplied formal bounds give $a_n\ge bn$ eventually and $a_n\le Bn+O(1)$. If $k$ and $\ell$ both satisfy (I) and $k\le\ell\le2k$, monotonicity gives
$$
 b\ell\le a_\ell\le a_k+O(\log k)\le Bk/2+O(\log k).
$$
Since $B/(2b)<1.636$, this excludes every ratio in $[1.636,2]$ eventually. The proof in Gap.lean works for any fixed positive integer coefficient and any fixed natural degree in the polynomial comparison.

For the extension above $2$, the growth calculation below supplies a continuous decreasing positive function $g$ such that $\tau(x)=xg(a(x)/x)$ has total decrease $o(K)$ up to $K$, with $a$ the linear interpolation. A failed $k$ has $a_k/k\le B/2+o(1)$. A failed $\ell$ has $a(\ell/2)/(\ell/2)\ge 2b-o(1)$, by (I) and the elementary one-step bound. If $2k\le\ell\le 3k$, comparison of $\tau(k)$ and $\tau(\ell/2)$ gives
$$
 \ell/k\ge 2g(B/2)/g(2b)-o(1).
$$
The rational certificate gives $2g(B/2)/g(2b)>2.1518$. This proves the claimed exclusion.

Group successive large failures into runs, starting a new run whenever the ratio to the last failure exceeds two. The intervals $[k/2,k]$ of each run form a connected union. The component argument below shows that a run starting at $f$ can extend at most to $(B/(2b)+o(1))f$, so no run can be infinite. If the failures continue, each last failure $r$ in a run is followed by a gap up to at least $2.1518r$. Taking $t=r+1$ proves the long-interval assertion. If failures cease the assertion holds immediately. For an existing natural density $d$, the count difference at the ends of those intervals would be $1.151dt+o(t)$, which forces $d=0$.

## A quantitative alternative at every pair of doubled orders

Write $q_n=a_{\lceil n/2\rceil}/a_n$. The counting proof below shows along any sequence of allowed hosts and sizes with $j\to\infty$ and $\limsup q_n<1$ that the lower limit of $\log Z_j/(N\log N)$ is at least $1-\limsup q_n$, where $Z_j$ counts optimal packings. This follows by passing to subsequences of $\log R_j/\log M_n$. For bounded $j$, the lower limit is at least $2/3$ by the fixed-size estimate. These sequential statements imply uniform conclusions by choosing one violating host and size on each exceptional order.

Now
$$
 q_k q_{2k}=\frac{a_{\lceil k/2\rceil}}{a_{2k}}
 \le \frac{B}{4b}+o(1)<(1-0.0957)^2
$$
eventually, with fixed slack. Choose the order with smaller $q$. If $k$ fails, then $q_k=1-o(1)$, so $q_{2k}\le B/(4b)+o(1)<1-0.18224$ with fixed slack. These give the stated lower bounds.

## Where this approach stops

The remaining gap is graph-theoretic. We do not know that a coloring with a packing obstruction exists at unbounded orders. Conversely, the numerical estimates used here allow polynomial growth across infinitely many doubling intervals. To see the distinction, define a real function $f$ on $[1,\infty)$ for $h=4^i$, $i\ge0$, by
$$
 f(x)=0.8h\quad(h\le x\le 2h),\qquad
 f(x)=0.8h+1.2(x-2h)\quad(2h\le x\le4h).
$$
Its pieces agree at the endpoints. The strictly increasing integers $S_n=\lceil n^4\exp f(n)\rceil$ have logarithmic rates between $0.4-o(1)$ and $0.8+o(1)$ and log increments at most $1.2+o(1)$, below every increment ceiling used below since each ceiling is at least $\log 4$. Yet $S_{2h}/S_h\to16$. By contrast the increasing sequence $\lceil\exp(0.6n)\rceil$ has exponentially large doubling ratios. These examples test only the scalar estimates. Neither sequence is claimed to arise from Ramsey colorings. Even proving (I) infinitely often would not itself construct a failed packing.

[The packing proof](Packings.md) and [the growth estimates](Density.md) give the details. See [the audit](AUDIT.txt) for verification scope.
