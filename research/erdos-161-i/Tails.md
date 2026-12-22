# Removing the two ends of the scale interval

**Written partial result for Erdős 161(i).** The [initial bound](Rows.md) applies to arbitrary colorings. Here we control the largest scales as well, by comparing different tuple sizes. The final reduction asks for a bound on the **middle interval alone**, and allows the cheaper color at each scale. The middle bound is open. This note has not been verified in Lean.

## 1. Comparing different tuple sizes

Work with a fixed coloring, a fixed color $b$, and $A>0$. For $r$ positions, use uniform injections into the same $n$ vertices and put

$$
D_r(v)=\min_{S,F:\,p_b(F)>0}
\bigl(A(r-|S|)+\log_2(1/p_b(F))+v\,h(S,F)\bigr).
$$

Here $S\subseteq [r]$, $F\subseteq\binom S3$, $h(S,F)=\binom{|S|}3-|F|$ and $p_b(F)$ is the probability that every triple in $F$ has color $b$. Write $E_r$ for the minimum restricted to $h=0$. Then $0\le D_r(v)\le E_r\le Ar$ for $v\ge0$. In fact $E_r=D_r(A)$, since deleting one endpoint per omitted triple costs at most $A$ per omission, and dropping constraints can only increase the probability.

**Partition inequality.** Let $T=Lk$ for integers $L\ge2$ and $k\ge1$. If $n\ge T^2$, then for every $v\ge0$,

$$
L D_k(L^2 v)\le D_T(v)+1,\qquad
L E_k\le D_T(A/L^2)+1. \tag{1}
$$

Choose an optimizer $S,F$ on $T$ positions. Partition the positions uniformly into $L$ labeled groups of size $k$. If $k<3$, no triple is inside a group. Otherwise, a particular triple is internal with probability

$$
\frac{k-1}{T-1}\frac{k-2}{T-2}\le L^{-2}.
$$

Fix a partition for which at most $h(S,F)/L^2$ omitted triples are internal. Restrict $S,F$ to each group, obtaining $S_i,F_i$. The number of inactive positions adds up to $T-|S|$.

Now sample the $L$ injections on the groups independently. The chance of any collision between groups is at most $\binom T2/n<1/2$. Conditioned on no collisions, the combined assignment is a uniform injection. Satisfying $F$ implies satisfying every $F_i$. Consequently

$$
\prod_i p_b(F_i)\ge \tfrac12 p_b(F).
$$

Thus the sum of the logarithmic costs of the restrictions is at most the old cost plus one bit. At the price $L^2v$ the total cost of internal omissions is at most $v h(S,F)$. Adding gives (1). This is why the loss is one bit for the entire partition.

## 2. A bound on the upper end

Use the scales $s=6\cdot2^i<3A$ of the [local criterion](Local.md#4-an-equivalent-bound-across-scales), with $A=aT^2$ and the same positive integer $a$ throughout this list. Let $q_{b,s}$ be the corresponding expected number of local obstructions. At each scale, **every** maximizing choice satisfies

$$
\tfrac34\bigl(D_T(2s)-D_T(s)\bigr)
\le s q_{b,s}
\le 2\bigl(D_T(s)-D_T(s/2)\bigr). \tag{2}
$$

Indeed testing the same optimizer at $2s$ and $s/2$ bounds both cost differences by its omitted count times the respective change of scale, with opposite directions. Use $\tfrac34 h_s\le q_{b,s}\le h_s$.

For $T=Lk$, telescope the right side of (2) starting at the first scale at least $2A/L^2$. Its preceding half-scale is at least $A/L^2$. By (1),

$$
\frac{1}{AT}\sum_{2A/L^2\le s<3A}s q_{b,s}
\le 2\left(\frac{E_T}{AT}-\frac{E_k}{Ak}+\frac1{AT}\right). \tag{3}
$$

The same $A$ appears at both sizes. The coefficient of the square of the tuple size therefore changes in this comparison.

**Both ends at a common size.** Fix integers $d\ge1$, $L\ge2$, $J=256$, an even $t\ge2$, and an integer $a_*\ge2^{34d+8}$. Set

$$
T_j=t L^j,\qquad a_j=a_* L^{2(J-j)},\qquad A=a_j T_j^2=a_*T_J^2
\quad(0\le j\le J).
$$

Suppose $n\ge\max(T_J^2,2^{2^{34d}\lceil T_J/d\rceil^2})$. In every coloring there is some $1\le j\le J$ such that **both colors** satisfy

$$
\sum_{2A/L^2\le s<3A}s q_{b,s}\le AT_j/32.
$$

In **one of these colors** at this same size we also have

$$
\sum_{s\le a_jd/128,\ s<3A}s q_{b,s}\le AT_j/32.
$$

Thus the union of these two ranges costs at most $a_jT_j^3/16$ in a single color. The assertions hold for every choice of optimizers.

To see this, sum the right side of (3) over $1\le j\le J$ and both colors. Each sequence $E_{T_j}/(AT_j)$ lies in $[0,1]$, so the sum is at most $4+4\sum_{j=1}^J 1/(AT_j)\le8$. Some index has the sum of the two upper bounds at most $8/J=1/32$. At this index apply [the cumulative estimate](Rows.md#1-the-bound) with $m=\lceil T_j/d\rceil$. The first two terms inside its parentheses total at most $2^{34d+1}T_j^3\le AT_j/128$. The omission term is at most $AT_j/128$ as well. Multiplying by two proves the claim.

This result allows a choice from a finite list of sizes and coefficients. It gives no bound on the intervening scales. The next result works at a prescribed size and avoids the need to match colors across scales.

## 3. An equivalent middle interval test

Write $q_s^{\min}$ for the **minimum** local average over both colors and all maximizers in the chosen color at scale $s$. Colors may change from scale to scale.

Fix any integers $d\ge1$ and $L\ge2$. The following statement is **equivalent to no jump at zero density for triples**.

> Some integer $a\ge 2^{34d+8}$ works for every integer $k\ge1$. Take $T=32Lk$ and $A=aT^2$. On all sufficiently large vertex sets, every triple coloring satisfies
>
> $$
> \sum_{ad/128<s<A/L^2}s q_s^{\min}
> \le \frac23 AT. \tag{4}
> $$
>
> The sum is over $s=6\cdot 2^i$ for integers $i\ge0$. The size threshold for the vertex set may depend on $k$.

It suffices to prove (4) for colorings with a vertex permutation that interchanges the colors. In particular, the argument permits ignoring any fixed number of scales at the top and going through any fixed multiple of $a$ at the bottom before starting the test. The parameters must be fixed before $k$ varies.

**From no jump to (4).** The [cubic counting criterion](README.md#three-equivalent-statements) gives a constant $C$ and some color with $p_b(\binom{[T]}3)\ge2^{-CT^3}$. Thus $E_T\le CT^3$ for that color. Telescoping (2) over the entire list bounds even the fixed-color sum by $2CT^3$. Choose $a\ge\max(2^{34d+8},3C)$.

**The color symmetry.** Start from any coloring on $n$ vertices. Make two disjoint copies on which the triples carry the original and reversed colors respectively. For a mixed triple use red if two vertices are in the first copy, blue if two are in the second. Swapping the copies reverses the color of every triple. Composing an injection with this swap proves $p_{\rm red}(F)=p_{\rm blue}(F)$ for every $F$. Hence the two functions $D_T$ are identical. On this doubled vertex set the left side of (2) is now a common lower bound for $s q_s^{\min}$, even with ties among optimizers.

**Bounding the cost before the middle interval.** Assume (4) and take $n$ sufficiently large for the estimate on $2n$ vertices, the partition inequality and [the tuple count](Rows.md#3-from-one-pattern-to-a-cumulative-estimate). Let $s_0$ be the first listed dyadic scale above $ad/128$, allowing the dyadic sequence to continue indefinitely. Then $s_0\le ad/64$. With $m=\lceil T/d\rceil$, the tuple count yields a pattern of cost at most

$$
D_T(s_0)\le 1+2^{34d}m^2T+s_0 T^2(m-1)
\le \left(\frac1{128}+\frac1{64}\right)AT.
$$

The two colors have the same cost, so this holds in either one.

**Using the middle interval.** If $s_0<A/L^2$, sum the left inequality of (2) from $s_0$ through the last dyadic scale below $A/L^2$. The next scale reaches or exceeds $A/L^2$. If the interval is empty, use monotonicity. In either case

$$
D_T(A/L^2)\le \left(\frac3{128}+\frac89\right)AT.
$$

Put $K=T/L=32k$. Since $AT\ge128$, (1) gives

$$
\frac{E_K}{AK}\le\frac3{128}+\frac89+\frac1{AT}
<\frac{15}{16}.
$$

In an optimizer for $E_K$ all active triples are constrained. The cost of inactive positions forces more than $K/16=2k$ active positions. Their constraints hold with probability at least $2^{-AK}$. Restrict to any fixed $2k$ of the active positions. Their values form a uniform injection, so at least a fraction $2^{-AK}$ of all ordered $2k$-tuples of distinct vertices in the doubled coloring are monochromatic in the chosen color.

**Returning to the original coloring.** Such a tuple has some $k$ positions in a single copy. For a prescribed copy and prescribed $k$ positions, conditional on all their values being in that copy they form a uniform injection there. The required color corresponds to one of the original colors, possibly reversed. A union bound over the two copies and $\binom{2k}k$ choices of positions gives

$$
\max_b p_b^{\rm original}\left(\binom{[k]}3\right)
\ge \frac{2^{-AK}}{2\binom{2k}k}
\ge 2^{-(32768\,a L^2+3)k^3}.
$$

This is the uniform cubic count. It proves the reverse implication.

## 4. Where a counterexample would have to spend its cost

There is also a limiting version with a gap between the two alternatives. If there is a jump, then there are color-reversing symmetric colorings, with $a\to\infty$, $T\to\infty$ and $n\ge 2^{aT^2}$, in which

$$
\sum_{a\sqrt d<s<aT^2/d^2}s q_s^{\min}
\ \ge\ \left(\frac34-o(1)\right)aT^3,
\qquad a=2^{34d+8},\quad d\to\infty. \tag{5}
$$

Thus both endpoints can be moved inwards by factors tending to infinity in a hypothetical family.

To prove this, take any integer $d\ge 3$ and set $L=d$. By the [quadratic Ramsey equivalence](README.md#three-equivalent-statements), a jump implies that for $B=a d^4$ there exists a $k$ and a coloring on $2^{Bk^2}$ vertices with no monochromatic $k$-set. As $d$ grows these $k$ tend to infinity, since the Ramsey number is finite for each fixed $k$. Double this coloring as in Section 3. It has no monochromatic $2k$-set, and the two costs agree.

Put $T=d^2k$, $A=aT^2=B k^2$, $K=T/d=dk$. The size requirement of the tuple count holds with $m=T/d$, since $2^{34d}m^2\le A$. In either color $E_K\ge A(K-2k)$, so (1) gives

$$
D_T(A/d^2)\ge (1-2/d)AT-1.
$$

At the first dyadic scale $v>a\sqrt d$, the same pattern as in Section 3 gives

$$
D_T(v)\le 1+2^{34d}m^2T+2a\sqrt d\,T^2(m-1)
\le 1+\left(\frac{1}{256d^2}+\frac2{\sqrt d}\right)AT.
$$

Now telescope the left side of (2) between these cutoffs to obtain (5). The upper tail from $2A/d^2$ contributes at most $4AT/d+2$ by (2). The initial sum through $a\sqrt d$ is $o(AT)$ as well. Both end estimates apply to either color by symmetry.

Conversely, if there is no jump, some fixed integer $C$ satisfies $R_3(T,T)\le 2^{CT^2}$. For $a\ge C$ and $n\ge2^{aT^2}$, incidence counting on $2^{CT^2}$-subsets gives at least a fraction $2^{-(C+1)T^3}$ of monochromatic $T$-sets in one color. Inequality (2) then bounds even the full sum in that color by $2(C+1)T^3=o(aT^3)$. Thus (5) would imply a jump.

**The unresolved step.** These arguments do not establish (4) or exhibit colorings as in (5). The middle interval still contains an unbounded number of dyadic scales. The estimates allow a large total there in both colors, even when only the smaller local average is charged at each scale.
