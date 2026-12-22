# A cumulative bound for arbitrary triple colorings

**Partial result for Erdős 161(i).** Fix an arbitrary red-blue coloring of triples. One color satisfies the desired cumulative bound for an initial interval of scales. The same color works for every shorter interval and for all maximizing choices. The interval can extend through a constant times $a\log_2 a$ for the parameter $a$ of the [scale criterion](Local.md#4-an-equivalent-bound-across-scales). The full list extends to just below $3at^2$.

The [Lean proof](Erdos161Rows.lean) establishes the multipartite estimate, the tuple count, the comparison of the local average with the number of omissions, the telescoping inequality and the explicit initial interval. A [separate written argument](Tails.md) controls the other end of the sum in both colors at one of several tuple sizes.

## 1. The bound

For $n\ge t$, use all ordered injections of $t$ positions into the $n$ vertices. Choose a color $b$. For a family $F$ of triples of positions let $p_b(F)$ be the probability that every member is of color $b$. For $F\subseteq\binom S3$ let $h(S,F)=\binom{|S|}3-|F|$.

At scale $s=6\cdot 2^i$ and positive integer weight $R$, maximize

$$
R^{|S|} p_b(F) 2^{-s h(S,F)}.
$$

Let $h_s$ denote the number of omissions at any such maximum. Let $q_s$ be the expected number of [local obstructions](Local.md#1-what-the-tests-measure) there, using $B=2^s$. The average is over tuples satisfying $F$. By the local bound, $\frac34 h_s\le q_s\le h_s$. The Lean file gives both inequalities in `le_imbalance` and `imbalance_le`.

**Theorem.** Let $d,m\ge1$, $t\le dm$ and $n\ge\max(t,M)$ where

$$
M=2^{2^{34d}m^2}.
$$

There is a color $b$ such that for every $R\ge1$, every last scale $u=6\cdot2^K$, and every choice of maximizers in that color,

$$
\sum_{s\le u}s q_s
\ \le\ 2\left(1+2^{34d}m^2 t+u\,t^2(m-1)\right). \tag{1}
$$

This is `Rows161.aggregate`. The stronger estimate with $h_s$ follows by the same argument. The color may depend on $d,m,t$ and the coloring.

**Cubic budget.** For $t\ge1$, put $m=\lceil t/d\rceil$, take $a\ge2^{34d+6}$ an integer and set $R=2^{at^2}$. Then

$$
\sum_{s\le u}s q_s \le \frac{a}{8}t^3
\quad\text{whenever}\quad
32u\le ad\ \text{ or }\ m=1. \tag{2}
$$

Indeed $m\le t$, $d(m-1)\le t$ and $1\le 2^{34d}t^3$. The first two terms inside the parentheses of (1) total at most $at^3/32$. The last is at most $at^3/32$ in the indicated range. This is `Rows161.prefix_budget`, which uses the inequalities on $m$ directly.

When $a\ge 2^{40}$ we can take $d=\lfloor(\log_2 a-6)/34\rfloor$. This gives the full list if $t\le d$. For larger $t$ the initial bound still holds through $ad/32$.

**A bound at any cutoff.** For $u\ge 2^{34}$ take $d=\min(t,\lfloor(\log_2 u)/34\rfloor)$ and $m=\lceil t/d\rceil$. If the floor is at most $t$ then $m\le 2t/d$, so (1) is $O((1+u/\log_2 u)t^3)$. Otherwise $m=1$, and the same estimate follows from the increase of $2^{34x}/x^2$ on positive integers by comparing $t$ with the floor. For smaller $u$ use $q_s\le\binom t3$. This optimization is a written consequence. The color may change with the cutoff.

## 2. A multipartite estimate

A triple is transversal if its three vertices lie in three different parts. Every $M$-vertex set contains $d$ disjoint parts of $m$ vertices each with **all transversal triples of one color**. Triples using a part twice are unrestricted.

The proof draws on the construction in [Conlon, Fox and Sudakov, Theorem 2](https://arxiv.org/pdf/0901.3912#page=3). Here the first vertex can keep a different list of colors from the other vertices in its row. We postpone choosing the final parts and count choices of one representative from every row. The resulting coefficient of $m^2$ in $\log_2 M$ is at most $2^{34d}$. No claim of priority is intended.

### Building the rows

Set

$$
r=2^{4d},\qquad B_0=r^3m,\qquad Q=2^{rB_0},\qquad P=2Q(Q B_0)^{B_0}.
$$

Build $r$ disjoint ordered rows $X_i$ of size $B_0$. For $i<j<k$ we want

$$
c(x,y,z)=g(x,j)\quad(x\in X_i,\ y\in X_j,\ z\in X_k). \tag{3}
$$

Suppose the previous rows have union $S$ and the remaining pool is $U$. Reserve $Q B_0$ vertices $I$ in $U$. For every $z\in U\setminus I$, assign each $y\in I$ the list $(c(w,y,z))_{w\in S}$. There are at most $Q$ lists. At least $B_0$ vertices of $I$ have the same list for this $z$. Record a set $Y$ of exactly $B_0$ of them and their list.

There are at most $Q(Q B_0)^{B_0}$ possible records. If $|U|\ge P$, at least half the pool was outside $I$. Some common record therefore occurs for at least $|U|/P$ choices of $z$. Take its $Y$ as row $j$, use its list for $g(w,j)$ and retain those choices of $z$ as the next pool. Earlier requirements survive because all the new vertices came from the old pool.

Starting with $P^r$ vertices suffices. Since $\log_2 B_0\le B_0$,

$$
\log_2(P^r)
\le r(1+rB_0+(rB_0+B_0)B_0)
\le4r^2 B_0^2=4r^8m^2\le2^{34d}m^2.
$$

### Selecting parts from the rows

Independently sample one uniform representative $x_i$ from each $X_i$. Color the pair $i<j$ by $g(x_i,j)$. The elementary graph Ramsey bound on $r$ rows guarantees a monochromatic set of $2d$ rows. There are at most $2r^{2d}$ choices of this set and its color. For some fixed $I_0$ and $b$ the corresponding event has probability at least $1/(2r^{2d})$.

For $i\in I_0$ let

$$
Y_i=\{x\in X_i:\ g(x,j)=b\text{ for every }j\in I_0\text{ with }j>i\}.
$$

Each row restricts only its own representative. The event just counted has probability exactly $\prod_{i\in I_0} (|Y_i|/B_0)$. If $d$ of these sets had size below $m$, the product would be at most $r^{-3d}<1/(2r^{2d})$. Keep $d$ rows with $|Y_i|\ge m$ and choose $m$ vertices from each $Y_i$. Equation (3) gives the result.

The Lean proof counts the assignments directly in `Rows161.select_rows` and assembles the embedding in `Rows161.multipartite`.

## 3. From one pattern to a cumulative estimate

Assign the $t$ positions to distinct slots in a fixed $d$ by $m$ array. Let $H$ consist of the triples meeting three different rows. For a missing triple, specify a position, another position of the same row and the third position. This gives

$$
h([t],H)\le t(m-1)t.
$$

Every $M$-set contains an injection satisfying $H$ in some color by Section 2. Choose an $M$-set uniformly, then a uniform ordered injection into it. The resulting injection into the full vertex set is uniform. Within the $M$-set there are at most $M^t$ possible injections, and at least one works. Hence for one fixed color $b$,

$$
p_b(H)\ \ge\ \frac1{2M^t}=2^{-1-2^{34d}m^2t}.
$$

This is `Rows161.pattern_count`. In particular both the positions and the color are fixed before any scale or optimizer is selected.

Put $A=\log_2 R$ and define the cost

$$
D(v)=\min_{S,F:\,p_b(F)>0}
\left(A(t-|S|)+\log_2(1/p_b(F))+v\,h(S,F)\right).
$$

At $v=s$ its minimizers are exactly the original maximizers. Evaluating one at $s/2$ gives $s h_s\le2(D(s)-D(s/2))$. Sum over $s=6,12,\ldots,u$ and use $D(3)\ge0$. Evaluating $D(u)$ on $H$ proves (1). The Lean lemma `Rows161.telescope` works directly with integer powers of two, so no approximation of logarithms is needed.

**Limit.** The term for triples using a part twice grows linearly with the last scale. Taking $d=t$ removes this term, at the price of a coefficient $2^{34t}$ in the density estimate. Taking fixed $d$ controls the coefficient but leaves a growing contribution from omissions. The [comparison between tuple sizes](Tails.md) addresses the largest scales separately.

## Verification

In the [pinned checkout](README.md#verification-and-sources), after building the threshold dependency, run

```sh
lake env lean -o Erdos161Multiplicity.olean Erdos161Multiplicity.lean
lake env lean -o Erdos161Structure.olean Erdos161Structure.lean
lake env lean -o Erdos161Local.olean Erdos161Local.lean
lake env lean Erdos161Rows.lean
```

All six axiom reports in the new file list only `propext`, `Classical.choice` and `Quot.sound`. The asymptotic optimization of (1) and the separate comparison between tuple sizes are written proofs.
