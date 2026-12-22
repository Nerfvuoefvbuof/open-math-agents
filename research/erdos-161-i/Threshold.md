# How small a scale-dependent saving would suffice?

This is a written reduction for arbitrary colorings. It gives two thresholds at which even a **vanishing** normalized saving would force a fixed improvement. The proof uses hypothetical Ramsey counterexamples. It does not establish their existence or exclude them.

Write $T$ for a multiple of $64$, $A=aT^2$, $U=AT$, $N\ge2^A$, and take an integer $a\ge2^{42}$. Write
$$
Q^{\min}(s)=s q_s^{\min}+2s q_{2s}^{\min}
$$
with each minimum over both colors and every choice of [optimal pattern](Bands.md#1-statement) at its own price. Restrict attention to positive integer starts $s$ with $a/128<s$ and $2s<A/4$. Both prices $s,2s$ lie in the numerical [middle interval](Tails.md#3-an-equivalent-middle-interval-test) with the original parameters $d=1,L=2$. Only starts $s=6\cdot2^i$ pick out consecutive points of the original grid. Logarithms are in base two.

## 1. Equivalent assertions

1. There is a constant $C$ with $R_3(k,k)\le2^{Ck^2}$ for all $k$.
2. For some fixed $a$ and $c>0$, every sufficiently large admissible $T$, every $N\ge2^A$ and every coloring satisfy
   $$
   Q^{\min}(s)\le\left(\frac35-c\frac{\log s}{s}\right)U
   $$
   at **every sufficiently large integer start** in the indicated interval.
3. With the same quantifiers, for some fixed $a,c>0$, at **every sufficiently large dyadic start** $s=6\cdot2^i$ in that interval,
   $$
   Q^{\min}(s)\le\left(\frac35-\frac{c}{\sqrt{s}}\right)U.
   $$
4. For some fixed $a$ and $\delta>0$, for every sufficiently large admissible $T$, every $N\ge2^A$ and every coloring, a single color $b$ satisfies $s q_{b,s}+2s q_{b,2s}\le(3/5-\delta)U$ at **all** positive integer starts, for all optimizer choices.

In 2 and 3 the lower cutoff on $s$ is independent of $T$ and the coloring. The equivalences also hold using the omission counts $h$ instead of the local averages $q$.

By the [triple endpoint reduction](README.md#three-equivalent-statements), 1 means there is no jump at zero. If 1 holds, the incidence count supplies one color with full-pattern information cost at most $1+CT^3$. The same full pattern gives $s h_s\le1+CT^3$ at every price in that color. Taking $a$ sufficiently large gives 4, which implies 2 and 3 directly.

To prove the converses we extend the [two-layer construction at degree 210](Aligned.md). We need **arbitrarily large fixed degrees** so that the counterexample would work against every $c>0$. We also tune the group sizes and count tag placements to reduce the first-price offset to $\log T+O_g(1)$ for integer starts.

## 2. Regular hypergraphs on the tags of a group

Take any sufficiently large **fixed** integer $g$ divisible by six. Let $r$ be the least integer congruent to $5$ modulo $6$ with $\binom{r-1}2\ge g$. Both $r$ and $r+2$ are odd, coprime to three, and equal to $\sqrt{2g}+O(1)$. Also $\gcd(r,r+2)=1$.

For either group size $p\in\{r,r+2\}$ we need two triple systems, of respective degrees $g$ and $g/2$ at every vertex. Require each pair to be contained in at least three edges. To construct either system on $\mathbb Z/p\mathbb Z$, use orbits of triples under cyclic translation. Each orbit has size $p$, since a nontrivial translation stabilizing a triple would have order three. Each orbit contributes degree three by transitivity and counting incidences.

Start with all nonconstant three-term arithmetic progressions. This takes at most $(p-1)/2$ orbits. Each pair has three distinct completing vertices, using the midpoint and the two possible extensions, since two and three are units modulo $p$. Now add arbitrary unused orbits to reach the desired degree. This is possible since $3(p-1)/2\le g/2$ for sufficiently large $g$ and both target degrees are multiples of three at most $\binom{p-1}2$.

In particular, all pairs still belong to at least one edge after removing a vertex. The same remains true if two vertices are removed. A full group and a group missing just one vertex are connected when we join vertices occurring together in an edge. Their four possible sizes $r-1,r,r+1,r+2$ uniquely identify both the original size and whether a deletion occurred.

## 3. Conditional construction

Suppose 1 fails. Given $a,g$ as above, choose $C_g$ so large that
$$
(2g+1)\,2(r+2)<C_g/4.
$$
For arbitrarily large $k$ there is a coloring on $n=2^{Bk^2}$ vertices with no monochromatic $k$-set, taking any integer $B\ge 9a C_g^2$. Use a size $T$ divisible by $320$ with $C_g k\le T\le 3 C_g k$. We will choose it below. Thus $n\ge2^A$.

Make two halves, each with two layers. The first layer has $T$ tags and the second has $4T/5$. Partition each layer into groups of sizes $r,r+2$. Use fewer than $r$ groups of size $r+2$ in each layer, choosing their count modulo $r$ to make the rest divisible by $r$. This is possible for all sufficiently large counts since the sizes are coprime. Each tag is a copy of the base coloring on $n$ vertices. The total order is $N=(18T/5)n$.

In the red half a triple inside one tag uses the base coloring. A triple meeting several tags is red exactly if it uses three distinct tags in the same layer and is **not** an edge of a group system from Section 2. Use degree $g$ in layer 0 and $g/2$ in layer 1. Reverse every color in the duplicate blue half. For mixed triples use the color opposite to the name of the half used twice. Exchanging halves reverses colors, so we may target red.

Suppose that
$$
A=gs+w,\qquad \log T+K_g\le w=o(s),\qquad s=\Theta_g(T^2),
\tag{1}
$$
where $K_g$ is sufficiently large and $a,g$ remain fixed. In this construction, for **every** optimizer in **either** color we will have
$$
q_s=h_s=gT/3,\qquad q_{2s}=h_{2s}=2gT/15,\qquad
Q^{\min}(s)=\frac35(A-w)T. \tag{2}
$$

## 4. Locating the two optima

All costs in this section are $A(T-M)+\lambda h+I$ with price $\lambda=s$ or $2s$, active count $M$, omissions $h$ and information cost $I$. Filling a layer once per tag and omitting its system edges costs at most $T\log(4T)$ bits of information by prescribing all active tags in order. At price $s$ the noninformation part for layer 0 is $gsT/3$. At $2s$ for layer 1 it is $AT/5+4gsT/15$. These give total costs below $AT/2$ for large $T$, so every optimum has $M>T/2$.

By the degree bound every active position belongs to at most $g$ omissions. Every wrong triple in a surviving assignment must be omitted. In any $v$ active positions, joining positions occurring together in an omission gives maximum degree at most $2g$, hence a red clique of size at least $v/(2g+1)$ by greedy selection.

In the blue half, a red clique can use at most $r+2$ tags per layer. Three distinct tags in that layer must all be in one group, and each tag contributes fewer than $k$ vertices. Thus the blue half has fewer than $T/4$ active entries. Even one such entry makes too many wrong triples with pairs in the red half. All active entries are therefore in the red half. A pair in different layers gives a wrong triple with every other active entry. A repeated tag leaves at most $g$ active entries outside that tag, forcing a red $k$-clique inside by the greedy bound. Consequently every survivor uses distinct tags in one layer.

In any fixed layer the mandatory omissions are the induced system edges on the occupied tags. Removing one tag of a full group increases the noninformation cost by $A-\lambda D$, where $D$ is the full degree. Further deletions can only increase that increment. In particular, when $\lambda D=gs$, the first increment is $w$ and the second is at least $w+\lambda$ because every pair lies in an edge. Every omission beyond the mandatory ones costs another $\lambda$.

**At the first price.** In layer 0, a second deletion in one group or a single extra omission would already exceed the full comparison cost since $s\gg T\log T$. Thus a layer 0 survivor implies $M\ge T-T/r>4T/5$. In layer 1 the full noninformation cost is $gsT/3+wT/5$, and even the first deletion there costs $A-sg/2\ge gs/2$. Hence any layer 1 survivor forces full occupancy and exactly the mandatory omissions. The two possibilities cannot occur for the same optimizer.

**At the second price.** We must exclude layer 0 even when only some of its tags are used. Each group differs from the complete system by missing degree at most $O(\sqrt g)$. For loads $v_i$ on its groups and $y=M/T$, the number of mandatory omissions in layer 0 satisfies
$$
h\ge\sum_i\left(\binom{v_i}3-O(\sqrt g)v_i\right)
\ge (g/3)y^3T-O(\sqrt g)T.
$$
Indeed $\sum_i v_i^3\ge M^3/(T/r)^2$ by convexity, and $\sum_i v_i^2\le(r+2)M$. Thus the normalized score $M/T-(2sh+I)/(AT)$ is at most
$$
\max_{0\le y\le1}(y-2y^3/3)+O(g^{-1/2})+o_T(1)
=\frac{2}{3\sqrt2}+O(g^{-1/2})+o_T(1).
$$
This is below the full layer 1 score $8/15-o_T(1)$ for sufficiently large fixed $g$ and then large $T$. Therefore only layer 1 occurs. As at the first price, at most one deletion per group and no extra omission are possible.

## 5. Counting tag placements

For a full layer of $M_0$ tags let $b_p$ be the number of groups of size $p$ and $a_p$ the number of automorphisms of the system on such a group. Use identical systems in all groups of a given size in that layer. The number of ways to put a fixed labeled full omission pattern onto the layer is
$$
C_{\rm full}=\prod_{p\in\{r,r+2\}} b_p!\,a_p^{b_p}.
$$
Indeed the connected components determine the groups. The probability contributed by these placements is $P_0=C_{\rm full}n^{M_0}/(N)_{M_0}$ with $(N)_j$ the falling factorial. Consequently
$$
-\log P_0=(1-1/r)M_0\log T+O_g(T),
$$
since $b_{r+2}<r$ and $b_r=M_0/r+O_g(1)$.

For $z$ deletions, at most one in each group, the components still identify their original size and deletion status. There are at most $\prod b_p!$ ways to send them to the original groups. Each full component has $a_p$ identifications, and each reduced component at most $p!$. Thus for a constant $C_g'$ the total probability from this layer is bounded by
$$
P_z\le P_0(C_g' N/n)^z.
$$
For the possible optimizers just identified this counts every survivor, because other layers and extra omissions have been excluded. Whenever $z>0$, the gain in information cost is at most $z(\log T+O_g(1))$, smaller than $zw$ by choosing $K_g$ large enough. A full comparison pattern has probability at least $P_0$. Thus only full layers remain.

At $s$ the full layer 1 cost exceeds the full layer 0 comparison by at least
$$
\frac{T}{5}\left(w-(1-1/r)\log T\right)-O_g(T)>0
$$
for large $T$. This forces layer 0 at $s$ and layer 1 at $2s$.

Finally every omission is wrong in every survivor. In the [local tests](Local.md#1-what-the-tests-measure) adding it leaves zero successful replacements. Retaining the three tags permits at least $(n-T)^3$ replacements under the old constraints, whereas each relaxed count is at most $N^3$. The ratios are $O(T^3)$, below the two thresholds for large $T$. Hence $q=h$ at both prices, proving (2).

## 6. Choosing the starting prices

**All integers.** For each fixed sufficiently large $g$ divisible by six, take $T$ to be the least multiple of $320$ above $C_gk$ and
$$
s=\left\lfloor\frac{A-\log T-K_g}{g}\right\rfloor.
$$
Then $w=\log T+O_g(1)$ satisfies (1). These are middle starts for large $k$. By (2) their normalized saving obeys
$$
\frac{s}{\log s}\left(\frac35-\frac{Q^{\min}(s)}{AT}\right)
=\frac35\frac{s w}{A\log s}\longrightarrow\frac{3}{10g}.
$$
For any proposed $c>0$ in assertion 2, fix $g$ so large that $3/(10g)<c$ before taking $k$ large. This contradicts 2. Also the absolute saving equals $(3/5)T\log T+O_g(T)$, matching the leading constant of the [unconditional high-price bound](Rounding.md) at fixed $g$.

**Original dyadic grid.** Choose a large fixed integer $m$ and put $g=6am^2$. Take the least $j\ge6$ with $T_0=6m\,2^j\ge C_gk$. Put
$$
s=6\cdot2^{2j},\qquad T=T_0+320.
$$
We may take $m$ divisible by five to ensure $320\mid T$. For large $k$ these sizes are in the required range, $aT_0^2=gs$ and $w=320a(T+T_0)$ satisfies (1). Again $a/128<s$ and $2s<A/4$. In this case
$$
\sqrt{s}\left(\frac35-\frac{Q^{\min}(s)}{AT}\right)
=\frac35\frac{\sqrt{s}\,320(T+T_0)}{T^2}
\longrightarrow\frac{384}{\sqrt6\,m}.
$$
Choose $m$ so large that the limit is smaller than the proposed $c$ in 3. This contradicts 3, even for just the even dyadic indices. Both converses follow.

## 7. Consequence for the question about a uniform gap

The existing [scale-dependent bound](Pattern.md) tends to zero. The reduction shows that **a lower bound for the actual saving at either of the two indicated rates** would yield a fixed positive saving, possibly after increasing the budget coefficient. The [rounding estimate](Rounding.md) supplies the integer rate on each fixed interval of ratios $A/s$, with a constant depending on that interval. Losing that dependence is the unresolved step. None of the conditional examples here is an unconditional counterexample.
