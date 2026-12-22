# Sharing vertices between the two colors

This is a conditional sharpness argument for the [complete-group bound](Fibers.md). It shows a limitation of proving strictness by improving only the additive constant in that argument. The conditional examples depend on the failure of the quadratic Ramsey bound for triples. Their existence remains unproved.

## 1. Constants and quantifiers

Put $T$ a multiple of 210, $A=aT^2+O(1)$ with fixed $a\ge 2^{42}$, $K=T/7+c$, $w=\log_2 K$, $s=(A-w)/78$. Use the [two optimal costs](Bands.md#1-statement) at $s,2s$ on $N\ge2^A$ vertices. Allow real prices for the general constant comparison. We single out an integer version below.

Consider simultaneous equality in the following precise form. In each color the first optimizer omits just the triples within disjoint groups of 14 spanning all positions. The second has $52T/5$ omissions. Both local averages equal their omission counts.

* If $c<2019/1400$, this is impossible for all sufficiently large $T$ by [the expansion bound](Fibers.md#1-statement).
* If $c>83/56$ and $R_3(k,k)\le2^{Ck^2}$ fails for every $C$, this occurs for arbitrarily large $T$ for any fixed $a$, even for all choices among ties. The construction works on any unbounded increasing sequence of the stated sizes with bounded ratios of successive sizes. In this continuous-price comparison, the local tests use $2^s$ and $2^{2s}$ in the same inequalities as for integer prices.
* The two constants differ by $1/25$. The original smaller test has $c=4$, above both. Even the **integer test at $c=2$** suffices to decide the problem. Take $w=156j+1$, $K=2^w$, $T=7(K-2)$ and $A=aT^2+1$ with $78\mid a$. Then $210\mid T$, the price $s$ is integral, and the size ratios tend to $2^{156}$.

For either integer test, excluding the specified equality for one sufficiently large fixed coefficient and all large indices would prove the quadratic Ramsey bound. Conversely, if that Ramsey bound holds then for a sufficiently large fixed coefficient the [full-pattern comparison](Boundary.md#1-what-is-ruled-out-and-what-remains) excludes the first optimizer alone in one color.

## 2. Let one red group use vertices from every blue group

Assume failure of the quadratic Ramsey bound. Write $q=T/14$, $M=13T/15$, $d=A-72s$. Fix constants $1/3<\beta<8/15$ and $H>1$ such that
$$
\frac{13}{7\beta}-2+\frac2H<c.
\tag{1}
$$
These exist since the left side tends to $83/56$ as $\beta$ increases to $8/15$ and $H$ tends to infinity. For $c=2$ take $\beta=1/2$, $H=16$. Put $b=\lfloor\beta T\rfloor$.

As in [the original construction](Boundary.md#2-a-coloring-under-the-failure-hypothesis), take a base coloring on $n=2^{B_0 k^2}$ vertices avoiding both monochromatic $k$-sets. Take the first admissible $T\ge C_1 k$, with $C_1$ a sufficiently large fixed constant depending on $\beta$. The bounded size ratios let us choose $B_0$ in advance so that $n\ge2^A$. The failure hypothesis gives arbitrarily large such $k$.

Each color has a main layer of $q$ groups and a second layer of $M/14$ groups. A tag is a set of vertices. In all sizes below round down to integers. The rounding errors are exponentially small relative to the sizes and do not affect the estimates.

* Blue main group $i$ has a shared tag $S_i$ of size $Hn/q$ and $b-1$ ordinary tags of size $(q-H)n/[q(b-1)]$ each.
* One red main group consists exactly of the $q$ tags $S_i$. Each of the remaining $q-1$ red groups has $b$ tags of size $(q-1)n/(qb)$ each.
* In each second layer each group has fourteen tags of size $n'=C_0\,2qn\,2^{-d}$ each, with fixed $C_0>4\cdot14!$.

There are no other identifications. Each tag uses a restriction of the base coloring, choosing the restriction within a shared tag only once. We have
$$
N/n=q+(q-1)^2/q+o(T^{-1})=2q-2+1/q+o(T^{-1}),
\qquad N/n'\sim2^d/C_0.
\tag{2}
$$

Use the [layer rules](Boundary.md#2-a-coloring-under-the-failure-hypothesis) inside each color's region, with the names of the colors exchanged when appropriate. On the shared vertices the two rules agree. Three distinct shared tags give blue, and two distinct shared tags give red. For triples containing vertices exclusive to both colors, give the opposite color to the region contributing two exclusive vertices. If there is one shared and one exclusive to each region, either color works.

## 3. Why other placements cannot win

The preliminary comparisons of [Sections 3 and 4](Boundary.md#3-locating-the-active-entries) still apply. Here are the details affected by overlap or unequal sizes.

The full main comparison in either region at $s$ costs $26sT+O(T\log T)$ by prescribing one placement. The full second-layer comparison at $2s$ costs at most $AT-48sM+O(T)$. Therefore any winner uses at least $(8/15-o(1))T$ positions. Every occupied tag in a survivor contains at most $157k$ entries by the same greedy bound.

For a red target, count **all** active entries in the blue region, including those shared. The blue main layer has at most $\max(b,314k+78)$ and the second at most $157\cdot14k$, by the same two-tag and clique arguments as before. With the colors reversed the bounds are unchanged, since the special group has $q\le b$ tags. Choose $C_1$ large enough that these totals are bounded away from $8T/15$ by a fixed positive multiple of $T$. A linear number of active entries must be exclusive to the target region. Even one entry exclusive to the opposite region would then make too many wrong triples with their pairs. All active entries are in the target region.

Inside that region the previous localization argument forces distinct tags in one layer. The noninformation costs of occupying a group depend only on the number of occupied tags in a main group or the induced triple system in a second-layer group. Every main group has at least fourteen tags. The second-layer information bound $dm-O(T\log T)$ for $m$ entries follows from (2). Thus [the two comparisons](Boundary.md#4-the-two-competing-costs) still show that at $s$ only full or once-punctured main groups, or the entire second layer, are possible. At $2s$ only full or once-punctured second-layer groups are possible. In each case there are exactly the mandatory omissions and only one layer can contribute to the winner.

## 4. Why even one vacancy loses

For a main group let $C_v$ be the number of placements of $v$ labeled positions on distinct tags in that group, including choices of the actual vertices. Each group has a ratio $C_{13}/C_{14}$. In counting the probability of a pattern with $z$ punctures relative to its full comparison, the contribution from group assignments is the **average product** of these ratios over $z$ distinct groups chosen without replacement. Indeed the omission components are complete groups and a placement bijects them to the $q$ host groups. The falling factorial for injections supplies at most another factor $N^z$.

In red let $a_0$ be the ordinary ratio and $a_1$ the special ratio. Ignoring exponentially small relative errors,
$$
n a_0=\frac q{q-1}\frac b{b-13},\qquad
n a_1=\frac q{H(q-13)}.
$$
The average product equals
$$
a_0^z\left(1+\frac zq(a_1/a_0-1)\right)
\le\left(a_0+\frac{a_1-a_0}q\right)^z
$$
by Bernoulli's inequality. Thus the probability multiplier per vacancy is at most
$$
\frac Nn\left(\frac b{b-13}+\frac1{H(q-13)}\right)+o(1)
=\frac T7-2+\frac{13}{7\beta}+\frac2H+o(1)<K.
$$

In blue all main groups have the same ratio. Their tag proportions have maximum $O(1/T)$ and sum of squares $1/b+O(T^{-2})$. Therefore, for $v=13,14$,
$$
C_v/n^v=1-\binom v2/b+O(T^{-2}).
$$
To see this, draw $v$ vertices independently from the group. Any prescribed pair collides in a tag with probability equal to the sum of squares. Two different pair collisions have joint probability $O(T^{-2})$, also when the pairs share a vertex, by the bound on the sum of cubes. Inclusion-exclusion to two terms proves the estimate. Hence the blue multiplier per vacancy is at most $T/7-2+13/(7\beta)+o(1)<K$. In either color the information saving is less than the noninformation cost $w$ per vacancy.

The second-layer multiplier is again at most $14!N/n'<2^d$. Finally the main full information is $(13/14)T\log_2T+O(T)$ in both regions. Indeed the full probability is $q!\prod C_{14}/(N)_T$ and every $C_{14}=\Theta(n^{14})$. The second-layer information is $dM-(M/14)\log_2T+O(T)$ as before. The [positive first-price margin](Boundary.md#5-counting-placements-and-breaking-the-tie) of $(1/105)T\log_2T+O(T)$ is unchanged. The local tests still hold by keeping the three occupied tags, whose sizes in the main layer are at least a constant times $n/T$. This proves the conditional assertion in Section 1.

## 5. Why the overlap matters

If exact survivors in the two colors use disjoint regions, the [last inequality in the expansion argument](Fibers.md#7-combining-the-bounds) has no overlap loss. In particular the two-price equality requires $c\ge195/56$. This bound on $c$ is sharp as an infimum under the failure hypothesis. For $c>195/56$ take the disjoint [earlier construction](Boundary.md) using $b=\lfloor\beta T\rfloor$ with $\beta<8/15$ sufficiently close to $8/15$. Choose $C_1$ as in Section 3 so the opposite region is excluded. The main vacancy multiplier becomes $T/7+13/(7\beta)+o(1)<K$, and the other estimates are unchanged.

The shared example in Sections 2–4 shows why simply requiring disjointness would restrict the class of possible witnesses. All assertions about examples here are conditional. In particular this construction is not a disproof of the desired Ramsey bound.

[Lean](Erdos161Overlap.lean) checks the integer sequence, the Bernoulli estimate, the concrete margin for $c=2$, and the final constants. The construction is a written proof. After building `Erdos161Fibers.olean`, run

```sh
lake env lean -o Erdos161Overlap.olean Erdos161Overlap.lean
```

All six axiom checks use at most `propext`, `Classical.choice` and `Quot.sound`.
