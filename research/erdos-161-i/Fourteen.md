# A strict test using groups of fourteen

This is an explicit case of the [rate reduction](Threshold.md). It gives a test at **one prescribed integer price per size** on a sparse sequence. The normalized saving already available at these prices has the correct leading term under the hypothesis of a jump. Any strict improvement at the stated boundary would decide the problem. The test uses all integer prices, with no assertion that these prices lie on the original dyadic grid.

## 1. The test

Put $L=87360=\operatorname{lcm}(2240,78)$. For positive integers $j$, let
$$
w=78j,\qquad
T=L\left(\left\lceil\frac{5\cdot 2^w}{18L}\right\rceil-1\right).
$$
Thus $T$ is the largest multiple of $L$ strictly below $5\cdot 2^w/18$. For a fixed integer $a\ge2^{42}$ put
$$
A=aT^2,\qquad s=(A-w)/78.
$$
For large $j$ the two prices $s,2s$ are positive integers inside the numerical middle interval. Also $w=\log_2(18T/5)+o(1)$ and $2wT+2<s$.

For **every** coloring on $N\ge 2^A$ vertices, in each color and at every choice of the two optimizers,
$$
5(sq_s+2sq_{2s})\le 5(sh_s+2sh_{2s})\le234sT. \tag{1}
$$
This follows from the [rounding bound](Rounding.md#1-two-different-rounding-steps).

**Criterion.** No jump at zero is equivalent to the assertion that for some such $a$, for all sufficiently large $j$, all $N\ge 2^A$ and every coloring, some color and some optimizer choices give
$$
5(sq_s+2sq_{2s})<234sT. \tag{2}
$$
There is no required margin in (2). The same equivalence holds for the omission counts $h$.

There is a further restriction on failure. Equality in (1) for the local averages forces $h_s=26T$, $5h_{2s}=52T$, and every position to be active with omitted degree **exactly 78** at $s$. Indeed $3h_s\le78T$ by the degree cap. Substituting equality of the pair cost into $s h_s+5s h_{2s}\le AT+1$ gives
$
s(78T-3h_s)\le2wT+2<s.
$
The nonnegative integer in parentheses must vanish. Summing the degrees gives the remaining assertions. This implication is `Fourteen161.rigid`. In particular it would suffice to find a color and an optimum with one position of degree below 78 at the prescribed price $s$. The construction below would force every optimum to have degree 78 throughout.

If there is no jump, take $a$ sufficiently large in the [full-pattern incidence argument](Threshold.md#1-equivalent-assertions) to get a cost below $0.5AT$ in one color throughout. This gives (2). We prove the converse by constructing equality conditional on a jump.

## 2. A small design

Use fourteen points numbered $0,\ldots,13$. Declare the signs on pairs with point $13$ positive. On the remaining pairs $i,j$ let the sign be positive when $i-j$ modulo $13$ belongs to $\{1,3,4,9,10,12\}$ and negative otherwise. Take as edges the triples with positive product of the three signs.

This is symmetric and each pair has exactly six completing vertices. These assertions are checked by finite computation in [Lean](Erdos161Fourteen.lean). Thus each vertex belongs to $13\cdot6/2=39$ edges. The complete triple system on fourteen points has degree $78$ and twelve completions for each pair.

In **either** system any isomorphism between systems with one point deleted extends uniquely to an isomorphism of the full systems. The image of the missing point is forced. For each remaining pair, the number of completions it has lost can be read by subtracting its new count from its fixed original count. This determines every triple containing the deleted point.

## 3. Equality if the quadratic Ramsey bound fails

Suppose there is a jump and fix $a$. Use arbitrarily large $k$ admitting a base coloring on $n=2^{Bk^2}$ vertices without a monochromatic $k$-set, now with $B\ge a(2^{79}\cdot20000)^2$. Choose the first $j$ with $T\ge20000k$. For large $k$ this gives $T<2^{79}\cdot20000k$, since successive sizes have ratio tending to $2^{78}$. Hence $n\ge2^A$.

Use exactly the halves and coloring rules of [Section 3 of the construction](Threshold.md#3-conditional-construction). Layer 0 has $T$ tags in groups of fourteen using the complete system. Layer 1 has $4T/5$ tags in groups of fourteen using the degree-39 design. These group counts are integers. Each tag contains a copy of the base coloring. The duplicate half reverses colors and $N=(18T/5)n$.

We check the points in the general proof that depend on taking $g$ large or adding a large constant to $\log_2 T$.

* Both full-layer comparisons still have cost below $AT/2$. The [argument locating survivors](Threshold.md#4-locating-the-two-optima) applies because $(2\cdot78+1)\cdot28<20000/4$. Thus each survivor uses distinct tags in a single layer. At $s$, a survivor from layer 0 can have at most one deletion per group and no extra omissions. A survivor from layer 1 would have to fill the entire layer with exactly its prescribed omissions. These possibilities have different active counts.
* At $2s$, a group of layer 0 can use at most ten tags since the degree cap is $39$ and $\binom{10}2=45$. Filling each group to ten maximizes its score before information costs, since $\binom92=36<39$. Thus the normalized score there is at most
  $$
  \frac{10}{14}\left(1-\frac{2s\cdot36}{3A}\right)
  \ \longrightarrow\ \frac{45}{91}<\frac8{15}.
  $$
  The right side is the limiting full layer 1 score, forcing layer 1. Again only one deletion per group and no extra omissions are possible.
* By the extension property in Section 2, each group with a point missing has at most as many identifications into its original group as a full group. Thus in the [placement count](Threshold.md#5-counting-tag-placements), for $z>0$ deletions one has $P_z/P_0\le(N/n)^z=(18T/5)^z<2^{wz}$. The information saved is strictly less than the deletion cost $wz$. Every winning layer must therefore be full.
* At $s$ the full layer 1 cost exceeds the layer 0 comparison by at least $(T/5)(w-(13/14)\log_2 T)-O(T)>0$ for large $T$. This uses the same placement count with all groups of size fourteen.

Consequently every optimizer has the claimed layer and precisely the mandatory omissions. As in the general construction, each omission is wrong in every survivor and its replacements within the same tags give the two ratio tests. Thus in both colors and for all ties,
$$
q_s=h_s=26T,\qquad q_{2s}=h_{2s}=\frac{52}5T.
$$
This gives equality in (1), contradicting (2). In particular the saving is exactly
$$
\frac35AT-(s q_s+2s q_{2s})
=\frac35wT
=\frac35T\log_2 T+\frac35T\log_2(18/5)+o(T)
$$
in these hypothetical examples.

The [Lean module](Erdos161Fourteen.lean) verifies the finite design, the non-strict bound and the necessary equality conditions under the stated arithmetic conditions. The equivalence and the hypothetical construction are written proofs. The strict inequality in (2) is unresolved.

After building [Erdos161Rounding.lean](Erdos161Rounding.lean), run

```sh
lake env lean -o Erdos161Fourteen.olean Erdos161Fourteen.lean
```

The symmetry checks use no axioms. The degree count, rounding application and equality analysis use only `propext`, `Classical.choice` and `Quot.sound`.
