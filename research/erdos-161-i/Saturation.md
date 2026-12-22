# How much could a middle interval cost?

**Written partial result for Erdős 161(i).** The [joint upper bound](Bands.md) has a converse conditional on failure of the quadratic Ramsey conjecture. For every fixed interval length, the worst possible normalized cost of that many consecutive intermediate scales would approach the upper bound. For the full middle interval it would approach $2$. In the other direction, a quadratic Ramsey bound makes the normalized cost tend to zero as the budget coefficient increases.

This gives a gap between two alternatives. It does **not** determine which occurs. The upper estimate is [Lean verified](Erdos161Bands.lean). The conditional construction and limiting argument here are written proofs.

## 1. Statement

Fix integers $d\ge1$ and $L\ge2$. Use $T$ positions with $32L\mid T$, $A=aT^2$ for an integer $a\ge2^{34d+8}$, and $N\ge 2^A$ vertices. Use the dyadic scales $s=6\cdot2^i$ with $i\ge0$ and retain the [middle interval](Tails.md#3-an-equivalent-middle-interval-test)

$$
ad/128<s<A/L^2.
$$

At each scale let $q_s^{\min}$ be the minimum expected number of local obstructions over both colors and all maximizers in the chosen color. Use the [definitions of the costs and averages](Bands.md#1-statement). Write $B_m(a)$ for the limit superior as $T$ tends to infinity of the supremum, over the indicated $N$, colorings and runs of $m$ consecutive middle scales, of

$$
\frac{1}{AT}\sum_{s\ \text{in the run}}s q_s^{\min}.
$$

For fixed $m$ the interval contains such runs for all sufficiently large $T$. Write $B_{\rm all}(a)$ for the corresponding quantity using every middle scale. Let

$$
C_m=\max_{0\le p<m}
\left(2-\frac{1}{3\cdot 2^p}-\frac43(4/5)^{m-1-p}\right).
$$

**Dichotomy.** The limits through integer $a$ exist and satisfy

| Alternative | $\lim_{a\to\infty}B_m(a)$ | $\lim_{a\to\infty}B_{\rm all}(a)$ |
|---|---:|---:|
| No jump at zero | $0$ | $0$ |
| A jump at zero | $C_m$ | $2$ |

In the jump case the values in the table hold for **every** indicated $a$ before taking this last limit. The lower examples can be chosen to have a permutation interchanging the two colors. Every optimum has the claimed large contributions, so the minimum over colors and ties is harmless.

In particular, it would suffice to show a fixed positive saving below $C_m$ for **one** fixed $m$ and **one** allowed $a$ in the definition of $B_m(a)$. For example, for two consecutive intermediate scales the critical constant is $3/5$. For the entire middle interval, any fixed saving below $2$ would suffice.

**Upper bounds and the no-jump case.** Summing with either fixed color and using (1) of the [joint bound](Bands.md#1-statement) gives $B_m(a)\le C_m$ and $B_{\rm all}(a)\le2$. If there is no jump, some integer $C$ gives $R_3(T,T)\le2^{CT^2}$. For $a\ge C$ the standard incidence count gives a monochromatic fraction at least $2^{-1-CT^3}$ in one color. The telescoping bound gives a full sum at most $2(1+CT^3)$ in this color. Divide by $aT^3$.

It remains to prove the lower bounds assuming a jump.

## 2. Parameters and the coloring

Fix $m,a$ and a maximizing index $p$ in $C_m$. Put $\ell=m-1-p$. We construct $p$ scales before a distinguished scale $s_0$, and $\ell$ scales after it. Our goal is to approach the following list of normalized contributions,

$$
\frac{2^i}{3}\quad(-p\le i<0),\qquad
\frac{(4/5)^i}{3}\quad(0\le i\le\ell). \tag{1}
$$

Take $\rho$ slightly below $4/5$ but above $1/\sqrt{2}$, and $x$ slightly below $1$. The strict comparisons required of them are established in Section 4. Take a large integer $g$ and, for $0\le j\le\ell$, set

$$
r_j=\left\lfloor\sqrt{2g/2^j}\right\rfloor,\qquad
g_j=\binom{r_j-1}{2}.
$$

In particular $g_j/g\to2^{-j}$ as $g$ increases with $m$ fixed. Require $r_j\ge3$ and $2^\ell x/g<1/L^2$. Choose the constants in the order $\rho,x$, then $g$, then a sufficiently large integer $C_0$, then let the size parameter $k$ tend to infinity along the sequence below.

**Base coloring.** Failure of the [quadratic bound](README.md#three-equivalent-statements) gives arbitrarily large $k$ with a coloring on $n=2^{B k^2}$ vertices having no monochromatic $k$-set, for any fixed integer $B\ge 4a C_0^2$. Indeed unboundedness of the ratios $\log_2 R_3(k,k)/k^2$ gives such a sequence by restriction.

**Aligning the scales.** Choose $s_0$ to be the least number $6\cdot2^h$ at least $ax(C_0 k)^2/g$. Take $T$ to be a nearest multiple of $32L$ to $\sqrt{g s_0/(ax)}$. Thus $C_0 k-O_L(1)\le T\le 2C_0 k$ for large $k$. We have $n\ge2^{aT^2}$ and, with $s_i=2^i s_0$,

$$
\frac{s_i}{A}\ \longrightarrow\ \frac{x\,2^i}{g}\qquad(-p\le i\le\ell).
$$

For large $k$ all these scales are in the middle interval.

**Construction.** Make two halves. In the half marked red create layers $j=0,\ldots,\ell$. In layer $j$ use

$$
T_j=r_j\left\lfloor\rho^j T/r_j\right\rfloor
$$

tags arranged in groups of $r_j$. Every tag indexes a disjoint copy of the $n$-vertex base coloring. Inside one tag use the base coloring. A triple meeting at least two tags is red exactly when it uses three distinct tags, all in a single layer, and these tags do not all belong to one group.

Use the color-reversed construction in the half marked blue. A mixed triple gets the color opposite to the mark of the half used twice. Swapping halves reverses all colors. The total number of vertices is $N=2n\sum_j T_j$, so $N\ge2^A$ and $N/n\le2(\ell+1)T$.

## 3. Why an optimizer uses just one layer

We work in red. The symmetry gives the same statements in blue. Fix $i$ and put $s=s_i$. Write the normalized score of a feasible pattern as

$$
W(S,F)=\frac{|S|}{T}-\frac{s\,h(S,F)}{AT}
-\frac{\log_2(1/p_{\rm red}(F))}{AT}.
$$

Its maximum is $1-D_T(s)/(AT)$. For $j$ fixed, use $T_j$ active positions and assign one to each tag of layer $j$ in the red half. Require every active triple except those within one group. There are $g_j T_j/3$ omissions. The prescribed assignments occur with probability at least $(n/N)^{T_j}$ under uniform injections. Thus the optimum is at least

$$
\frac{T_j}{T}\left(1-\frac{s g_j}{3A}\right)
-\frac{T\log_2(2(\ell+1)T)}{AT}. \tag{2}
$$

Use $j=i$ if $i\ge0$ and $j=0$ otherwise. For large $g$ and then large $k$, this gives a positive lower bound $\beta$, uniform over the finite list of scales, for example $\beta=\rho^\ell/3$. Consequently $|S|\ge\beta T$ at any optimum.

By the [degree bound](Bands.md#2-counting-projections-of-surviving-tuples) every position lies in at most $\Delta=\lceil2^{p+1}g/x\rceil$ omissions for all sufficiently large $k$. For any satisfying tuple, **every wrong-colored triple on active positions is an omission**. In any subset of $v$ active positions we can find a red clique of size at least $v/(2\Delta+1)$. To see this, join positions occurring together in an omitted triple. The graph has maximum degree at most $2\Delta$, so greedy independent-set selection suffices.

A red clique inside the blue half has size at most $k\sum_j r_j$. In each layer it can occupy at most $r_j$ tags, since otherwise three distinct tags would meet more than one group, giving the wrong color. Each tag contributes fewer than $k$ vertices. Choose $C_0$ so large that

$$
(2\Delta+1) k \sum_j r_j <\beta T/4
$$

for large $k$. These estimates imply the following facts for every satisfying tuple.

1. Fewer than $\beta T/4$ active entries lie in the blue half. Even one such entry gives a wrong triple with every pair from the red half. This exceeds its degree bound. All active entries are in the red half.
2. If two layers are used, take a pair of entries in distinct layers. Every third active entry gives a wrong triple with this pair, again impossible.
3. If two entries use the same tag, every entry of another tag gives a wrong triple with that pair. At most $\Delta$ entries could then be outside that one tag. Inside it the greedy bound gives a red clique of size at least $(\beta T-\Delta)/(2\Delta+1)>k$ for large $k$, a contradiction.

Thus all active entries use distinct tags in a single layer. The next step identifies which one.

## 4. Why the preferred layer changes with the scale

Suppose the active entries lie in layer $j$, with $y=|S|/T_j$. Write $v_h$ for the number of used tags in its group $h$. All triples within a group are wrong. Thus

$$
h(S,F)\ge\sum_h\binom{v_h}{3}
\ge T_j\left(\frac{r_j^2 y^3}{6}-\frac{r_j}{2}\right).
$$

The second inequality uses convexity of the cube and $\sum_h v_h^2\le r_j T_j$. Dropping the nonnegative logarithmic cost gives an upper bound on the score,

$$
W(S,F)\le \rho^j\left(y-\frac{x2^{i-j}y^3}{3}\right)
+O_m(g^{-1/2})+o_{k\to\infty}(1). \tag{3}
$$

Here $\rho,x$ stay in a fixed neighborhood of $4/5,1$, and the last error is taken with all the other parameters fixed. The bound is uniform over $0\le y\le1$. Similarly (2) attains the main term at $y=1$ up to these errors.

For $z>0$ the maximum of $y-zy^3/3$ on $[0,1]$ is $1-z/3$ for $z\le1$, and $2/(3\sqrt z)$ for $z\ge1$. Take $x>1/2$. For $i\ge0$ the intended layer $i$ has main term $\rho^i(1-x/3)$. Compare the optimal main terms of all the other layers with this value.

* For $j<i$ their ratio is
  $$
  \frac{2}{\sqrt x(3-x)}(\rho\sqrt 2)^{-(i-j)}.
  $$
  It is strictly below $1$ for $\rho>1/\sqrt2$ and $x$ sufficiently close to $1$.
* For $j>i$ the ratio is
  $$
  \rho^{j-i}\frac{1-x2^{i-j}/3}{1-x/3}.
  $$
  For $j=i+1$ it is at most $5\rho/4<1$. For $j\ge i+2$ it is at most $3\rho^2/2<1$.
* For $i<0$, compare each $j>0$ with layer zero. The second calculation applies with $x$ replaced by $x2^i$, so the ratios remain strictly below $1$.

Fix the parameters with these strict gaps before taking $g$ large. There are only finitely many comparisons, so all errors in (2)–(3) can be made smaller than the gaps. Every surviving tuple at every optimum therefore uses layer $j_*=\max(0,i)$.

**All tags of this layer are used.** Write $j=j_*$. Leaving out $b$ tags can remove at most $b g_j$ of the within-group triples. Relative to the all-tag comparison, the increase in deletion cost minus the largest possible saving in omissions is at least $b(A-sg_j)$. The ratio $s g_j/A$ is bounded away from $1$ on the lower side for large $g,k$, since $x<1$ was fixed. One unused tag would therefore cost more than the entire $O_m(T\log T)$ logarithmic term in (2). This is impossible. One extra omission would also cost more than that logarithmic term, since $s$ is a fixed positive fraction of $A$ up to vanishing rounding errors. Consequently every optimum has exactly

$$
|S|=T_j,\qquad h_s=g_j T_j/3.
$$

## 5. The local average attains the omission count

Each surviving tuple has exactly $h_s$ wrong triples among the active positions. They are precisely its within-group triples. Since they must all be omitted, **each omitted triple is wrong for every surviving tuple**.

Fix such a tuple and an omitted triple. In the [local test](Local.md#1-what-the-tests-measure), the count after adding this triple is $J=0$. Keeping the three entries in their respective tags gives at least $(n-T)^3$ replacements satisfying all existing constraints, even after excluding values in the inactive positions. Each of the two relaxed counts is at most $N^3$. Their ratios to the surviving count are at most $(N/(n-T))^3=O_m(T^3)$, which is below both $16\cdot2^{3sT}$ and $16\cdot2^{3A}$ for large $k$. Thus all omitted triples pass the local obstruction test at every survivor, and $q_s=h_s$.

The same proof works simultaneously in both colors. The normalized contribution at $s_i$ approaches, first as $k$ grows and then as the approximation in $g$ is improved,

$$
\frac{s_i q_{s_i}^{\min}}{AT}
=\frac{s_i}{A}\frac{g_{j_*}T_{j_*}}{3T}
\ \longrightarrow\
\begin{cases}
x2^i/3 & i<0,\\
x\rho^i/3 & i\ge0.
\end{cases}
$$

By choosing $\rho$ and $x$ as close as desired to $4/5$ and $1$ from below at the outset, we approach (1). Its sum is

$$
\frac{1-2^{-p}}3+\frac13\sum_{i=0}^{\ell}(4/5)^i
=2-\frac1{3\cdot2^p}-\frac43(4/5)^\ell=C_m.
$$

This proves the conditional lower bound for every fixed $m$. Since $B_{\rm all}(a)\ge B_m(a)$ and $C_m\to2$, it also proves the conditional lower bound for the full middle interval.

**Remaining issue.** The examples require base colorings beyond every fixed quadratic exponent. Their existence is exactly what is undecided. The dichotomy makes a strict improvement on a finite interval a sufficient target, but supplies no such improvement.
