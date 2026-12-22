# Growing intervals from the link graphs

For a vertex $z$ its red link graph joins $w,y$ when $\{w,y,z\}$ is a red triple. Extend the coloring on repeated vertices by blue, so $z$ is isolated and there are no loops.

**Theorem.** Fix any integer $a\ge 2^{42}$ and let $A=aT^2$, $N\ge 2^A$. Suppose the neighborhood VC dimension of each red link graph is at most $D=D(T)\ge1$, with $D=o(T)$. For all sufficiently large $T$ there is one color such that, at **every** positive integer starting scale

$$
s\le\frac{a}{160}\log_2(T/D),
$$

all optimizer choices satisfy

$$
s q_s+2s q_{2s}\le s h_s+2s h_{2s}\le0.55AT.
$$

Here the dimension in one graph is the largest size of a set $S$ on which every subset occurs as $S\cap N(y)$ for some vertex $y$. In particular a bound $D\le T^{1-\eta}$ for fixed $0<\eta\le1$ gives a cutoff of $a\eta\log_2(T)/160$. For fixed $a$ these cutoffs tend to infinity. The hypotheses restrict the coloring. The [exception theorem](Separation.md) applies to every coloring.

[Lean](Erdos161Traces.lean) verifies the finite result in Section 1. A [second Lean proof](Erdos161VC.lean) verifies the deduction from neighborhood VC dimension with the exact binomial sum. The asymptotic estimates and Section 3 are written proofs.

## 1. Finite counting theorem

Use the [cost and local obstruction averages](Bands.md#1-statement). Take positive integers $T,d,m,q$, and let

$$
R=2^{4d},\quad L=R^3 m,\quad H=RL,\quad P=2\cdot 2^H(q L)^L.
$$

Suppose $T\le dm$ and for every set $S$ of at most $H$ vertices and every vertex $z$ there are at most $q$ distinct lists

$$
(c(\{w,y,z\}))_{w\in S}
$$

as $y$ varies. The lists available can depend on $z$ and $S$. Suppose also that $N\ge2T^2$, $\max(T,P^R)\le2^B\le N$, and

$$
4\left(2+BT+\binom T3+K T^2(m-1)\right)\le aT^3. \tag{1}
$$

Then one color satisfies the displayed $0.55AT$ bound for every integer $s\le K$ and all optimizer choices. This is `Trace161.growing` for the averages. The omission version follows from the same cover and [the cost bound](Prefix.md#1-a-finite-theorem-for-a-fixed-coloring).

**Building one row.** Start with any $2^B$ vertices. Given the remaining pool $U$ with $|U|\ge P$ and the union $S$ of earlier rows, reserve $qL$ vertices in $U$. For each remaining $z$ some $L$ of the reserved vertices $y$ have the same list. Record those $L$ vertices and that list. There are at most $(qL)^L 2^H$ records. At least half the pool is outside the reserve. Some common record therefore leaves at least $|U|/P$ choices for $z$. Keep its $L$ vertices as a new row and retain those choices as the pool. This is `Trace161.limited_step`.

The important distinction is between the $q$ possibilities **at one fixed** $z$ and the $2^H$ possible lists **over all** $z$. Only the former count is raised to the power $L$.

**Completing the count.** After $R$ steps, the triple color on rows $i<j<k$ depends only on the particular vertex in row $i$ and the index $j$. The [representative argument](Rows.md#selecting-parts-from-the-rows) extracts $d$ rows with $m$ vertices in each, all triples from three distinct rows of one color. Any $T$ of these vertices have at most $T^2(m-1)$ triples using a row more than once. Thus every $2^B$-set has the error guarantee required in [the initial interval argument](Lists.md#4-conclusion). These steps are `Trace161.build`, `parts` and `covers`. The bound follows from (1) and `Lists161.quarter`.

## 2. Choosing the parameters

All logarithms below are in base two. For $G=T/D\to\infty$ take

$$
d=\lfloor(\log G)/32\rfloor,\quad m=\lceil T/d\rceil,\quad
K=\lfloor a(\log G)/160\rfloor.
$$

Eventually $d\ge1$, $R\le G^{1/8}$, $T\le H\le 2TG^{1/2}$. By the Sauer–Shelah bound we may use

$$
q=\sum_{i=0}^{D}\binom Hi\le(eH/D)^D.
$$

The finite implication with this exact sum is `LinkVC161.interval`. The proof bounds the number of different intersections of a family with an anchor set in `LinkVC161.restrict_count` and passes from intersections to color vectors in `LinkVC161.patterns`.

For completeness, split a family on $H$ coordinates at its last coordinate. The union of the two projected families has dimension at most $D$ and their intersection has dimension at most $D-1$, since a set shattered in the intersection can be enlarged by the last coordinate. Induction with Pascal's identity gives the sum, with a family of dimension zero having at most one member. Weighting the binomial expansion by $(D/H)^i$ gives the second inequality.

Consequently $\log q=O(D\log G)$, and

$$
\begin{aligned}
\log(P^R)&=R(1+H)+H(\log q+\log L)\\
&=O\left(T G^{5/8}+T^2\frac{\log G}{\sqrt G}
             +T G^{1/2}\log T\right)=o(T^2).
\end{aligned}
$$

Here $G\le T$. Take $B=\lceil\log(P^R)\rceil+\lceil\log T\rceil$. Then $BT=o(T^3)$ and $K(m-1)/T\le a/5+o(1)$. Since $1/6+a/5<a/4$, (1) holds eventually. This proves the theorem. The bound on $a$ is kept compatible with the other notes.

## 3. A second class

Suppose vertices are ordered, each pair has one of $q$ labels, and the triple color is a fixed function of the three pair labels in increasing vertex order. Put $D'=\max(1,\log_2 q)$. If $D'=o(T)$, the same conclusion holds through $a\log_2(T/D')/160$, even when the individual links have large neighborhood dimension.

In each step reserve the **first** $qL$ vertices of the pool. For each later $z$, some $L$ reserved vertices have a common pair label to $z$. Keep a common record of these vertices and the label. The loss per step is at most $2q(qL)^L$. Between any earlier and later row the pair label now depends only on the earlier row. Thus a triple meeting rows $i<j<k$ has color depending only on $i,j$. The same extraction and error count apply. With $G=T/D'$ the logarithm of the total loss is again $o(T^2)$ by the estimates above.

[The matrix argument](Matrices.md) gives a different condition directly on the family of link graphs and a necessary structure in any failure.

## Reproduction

Use the Lean checkout in [the project notes](README.md#verification-and-sources). Compile local imports to `.olean` files first. The last steps for this module are

```sh
lake env lean -o Erdos161Prefix.olean Erdos161Prefix.lean
lake env lean -o Erdos161Lists.olean Erdos161Lists.lean
lake env lean -o Erdos161Traces.olean Erdos161Traces.lean
lake env lean -o Erdos161VC.olean Erdos161VC.lean
```

All eight axiom reports in the two new files contain only `propext`, `Classical.choice` and `Quot.sound`.
