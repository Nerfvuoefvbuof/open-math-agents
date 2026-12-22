# A two-color obstruction to degree 78

This is a restriction on **simultaneous first-price equality** for arbitrary colorings. No hypothesis at the second price is needed. The argument combines the single-coordinate projection estimate with a coupling of the two uniform survivor distributions.

## 1. The result

Let $A=78s+w$, $K=2^w$, $0\le w<s$, $T>0$, and $N\ge T$. Take a [first-price optimizer](Bands.md#1-statement) in each color. Suppose both use every position and their systems of omitted triples are 78-regular. In each system mark the positions **outside** components that are complete triple systems on 14 vertices. Let $E$ be the sum of the two marked counts, counting both colors. Put
$$
\epsilon=26T2^{-s}<1,\qquad D=(N-T+1)(1-\epsilon).
$$
Then
$$
\boxed{\displaystyle NK\ \ge\ D\left(\frac T7+\frac{E}{182}-\frac{76}{7}\right).} \tag{1}
$$

For $A=aT^2$, $s=(A-w)/78$, $w=\log_2 T+O(1)$ and $N\ge2^A$, this implies, for large $T$,
$$
\frac T7+\frac{E}{182}<K+11.
\tag{2}
$$
In particular, if $87360\mid T$ and $w\ge6$, both $K$ and $T/7$ are multiples of 64. Thus **simultaneous saturation forces $T\le7K$**. If $K-T/7$ stays bounded, all but a bounded number of positions in each color belong to complete 14-point components. These conclusions hold even when some omissions have the target color in some survivors.

At the two-price equality in [the earlier test](Fourteen.md), the degree hypothesis follows from the rounded bound. For the **original** sizes there, $K/T\to18/5$. Equation (2) does not settle those sizes. A second choice of weights below gives $T<7(K+6)$. The [neighboring-size test](Boundary.md) explains why a small change in the threshold in (1) would suffice for the full problem.

## 2. How large can a set of interchangeable positions be?

Work in one color and write $H$ for the omitted triples. Call two positions twins when their transposition preserves $H$. Including reflexivity gives an equivalence relation, since conjugating one transposition by another gives the third within a triple of positions. Each class admits every permutation within it.

A complete 14-point component is a twin class. Its vertices have already used all $\binom{13}2=78$ incident edges. No outside vertex can be a twin of an inside vertex. Conversely a class of size at least 14 containing any internal edge must be such a component.

Consider all other classes of size at least 14 and let $d$ count their positions. Each incident edge meets such a class in exactly one position. Indeed an edge using two members and one outsider would give the outsider at least $\binom{14}2=91$ edges. Both other endpoints of each incident edge belong to classes of size at most six. If one of their classes had size at least seven, permuting this endpoint and the member of the large class would give the other endpoint at least $14\cdot6=84$ edges. This includes the case when the two endpoints are twins.

Let $l$ count the positions in classes of size at most six. Counting the two endpoints gives $78l\ge2\cdot78d$. Let $c$ count positions in complete 14-point components and $m$ count positions in classes of size 7 through 13. Assign each coordinate a weight $a_i$ as follows.

| Class | Weight per position |
| --- | --- |
| Complete 14-point component | $1/14$ |
| Other class of size at least 14 | $0$ |
| At most six positions | $1/7$ |
| Seven through thirteen positions | $1/13$ |

Every class has total weight at most one, and every position has weight at most $1/7$. In one color the total is
$$
r=\frac c{14}+\frac l7+\frac m{13}
\ \ge\ \frac T{14}+\frac{d+l+m}{182}.
$$
Write $R$ for the combined weight across both colors. Then $T/7+E/182\le R\le2T/7$.

## 3. Updating one position

Call a survivor exact if every omission is of the opposite color. Write $X$ for the family of all surviving injections and $Y$ for the exact ones. Adding an omitted requirement to the optimizer leaves at most $2^{-s}|X|$ survivors. Consequently $|Y|\ge(1-\epsilon)|X|>0$.

For $x$ uniform on $Y$ let $A_i(x)$ be the set of possible values of coordinate $i$ that leave the tuple in $Y$ when all other entries are fixed. Put $z_i(x)=1/|A_i(x)|$. Forgetting coordinate $i$ gives the projection $\pi_i$. The [projection inequality](Erdos161Bands.lean) (`Match161.drop`) and degree 78 give
$$
\mathbb E z_i=\frac{|\pi_iY|}{|Y|}
\le\frac{|\pi_iX|}{(1-\epsilon)|X|}
\le\frac K D. \tag{3}
$$

At any fixed $x$, if a vertex $v$ lies in both $A_i(x)$ and $A_j(x)$, then $i,j$ are twins. For any pair of positions outside $\{i,j\}$, the triple formed by their two values and $v$ is the same in both replacements. Exactness makes its color determine the omission status of both triples of positions. This proves invariance under the transposition, including triples containing both positions, which the transposition fixes.

At $x$ define an unnormalized measure on new vertices by
$$
f_x(v)=\sum_{i:v\in A_i(x)} a_i z_i(x).
$$
It has total mass $r$. For fixed $v$ the contributing weights sum to at most one by the twin property. Weighted Cauchy–Schwarz, summing over $v$, and (3) give
$$
\sum_v f_x(v)^2\le\sum_i a_i z_i(x),
\qquad \mathbb E\sum_v f_x(v)^2\le rK/D.
\tag{4}
$$

## 4. Coupling the two colors

A red and a blue survivor have at most 19 vertices in common. Indeed if they have $u>0$ common vertices, fix one of them. Each triple through it in the common set is omitted in at least one of the two patterns. Thus $\binom{u-1}2\le156$, whereas $\binom{19}2=171$.

Among all joint distributions of a uniform exact red survivor and a uniform exact blue survivor choose one maximizing the expected number of common vertices. A maximum exists since the space of couplings is a nonempty compact polytope. Denote a paired state by $(x,y)$ and its two new-vertex measures by $f_x,g_y$.

In each color update coordinate $i$ with probability $a_i/R$ and draw its new value uniformly from its exact fiber. Use the remaining probability to do nothing. The coordinate probabilities are independent of the individual state. Each resampling preserves the uniform distribution on its exact family, as it resamples from the conditional uniform distribution.

Conditional on $(x,y)$, couple these two updates so that, for each $v$, both actively draw $v$ with probability
$$
\frac{\min(f_x(v),g_y(v))}{R}.
$$
This is possible by allocating the common masses first, then coupling the residual laws. Treat inactivity separately from a draw. Once a vertex is drawn, choose the coordinate with the stipulated conditional law. The two marginals therefore stay uniform.

An old common vertex can be lost only if one of its coordinates was chosen for update. The expected number of chosen coordinates holding old common vertices is at most $2\cdot19/(7R)$. If both active draws give the same $v$, count one common vertex in addition to the old common vertices whose coordinates were untouched on both sides. There is no double counting, since the updated tuples are injections. Writing $G(x,y)$ for $R$ times the conditional expected change in intersection size, we obtain
$$
o(x,y):=\sum_v\min(f_x(v),g_y(v))\le G(x,y)+38/7.
$$
Maximality of the original coupling gives $\mathbb E G\le0$, hence $\mathbb E o\le38/7$.

## 5. Charging the combined mass to the host

The sum of the pointwise maxima is $R-o$. By Cauchy–Schwarz,
$$
R^2-2Ro\le(R-o)^2\le N\sum_v\big(f_x(v)^2+g_y(v)^2\big).
$$
Average and apply (4) to each marginal. It follows that
$$
R^2-2R\cdot38/7\le NRK/D.
$$
Dividing by $R$ proves (1). To obtain (2), use $R\le2T/7$ and $(1-D/N)T=o(1)$. In particular the loss from replacing $D/N$ by one in $(D/N)(R-76/7)$ is eventually less than $1/7$.

One can change the weights when the patterns are known. If neither admits any transposition, use weight one everywhere. Then $R=2T$ and $38/7$ becomes 38, giving $NK\ge D(2T-76)$. This uses no product structure of the survivor families.

## 6. A smaller additive loss

If the aim is only to exclude simultaneous degree 78, we can charge a common vertex less by accounting for the other common vertices on its incident triples. The result for large $T$ in the regime of (2) is
$$
\boxed{T<7(K+6).} \tag{5}
$$

Start with weight $1/14$ per position in both colors and split it evenly over the 78 incidences at that position. For each vertex in a class of size **greater** than 14, give its share on each incident edge to the other two endpoints, half to each. By Section 2 at most one endpoint makes this transfer, and only classes of size at most six receive weight. The large classes now have weight zero, recipients have weight at most $1/14+1/28=3/28$ per position, and every class has total weight at most one. The combined weight is exactly $R=T/7$.

Consider a paired state with $u$ common vertices, $0\le u\le19$. An omitted triple entirely within the common set cannot increase its total weight, since any transfer on it stays within that set. On all other omissions an incidence at a common vertex can gain at most $1/(28\cdot78)$. Across the two systems the number of these latter incidences is
$$
u\left(156-\binom{u-1}2\right)
$$
for $u>0$, since by exactness each triple in the common set is omitted on exactly one side. Consequently the combined weight on the common vertices is at most
$$
\frac{2u}{14}+\frac{u(156-\binom{u-1}2)}{28\cdot78}
\le\frac{11}{4}.
$$
For $u=0$ this is immediate. For $1\le u\le19$ the numerator after clearing the denominator $28\cdot78$ has maximum 5985, below 6006.

In Section 4 this replaces $38/7$ with $11/4$. Section 5 now gives $NK\ge D(T/7-11/2)$. Since $(1-D/N)T=o(1)$, this proves (5). In particular, if $T$ is a multiple of 70 and $K$ ends in 4 in decimal notation, the first multiple of 70 greater than $7K$ is excluded. The extra term involving $E$ in (1) comes from the original weights and is a separate bound.

## 7. Verification

[Lean](Erdos161Capacity.lean) verifies the weight inequality, the squared-mass bound from the fiber data, the numerical intersection cap, the finite check of the common weight, the state and averaged inequalities given the coupling estimates, and the last rounding steps. The twin-class analysis and the existence and update of the coupling are written mathematics. The earlier [projection lemma](Erdos161Bands.lean) and [subset restrictions](Equality.md) are also formalized.

After building `Erdos161Equality.olean`, run

```sh
lake env lean -o Erdos161Capacity.olean Erdos161Capacity.lean
```

The nine axiom checks use at most `propext`, `Classical.choice` and `Quot.sound`.
