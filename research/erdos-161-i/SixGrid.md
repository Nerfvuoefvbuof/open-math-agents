# A polynomial-size example with simultaneous overlap

This example tests the host-size assumption. It satisfies all fourteen local counts, has a cover of density at most $6/t$ and has no blue $t$-clique. Its size is $\Theta(t^6)$, well below the exponential size required in the [local Ramsey question](Cover.md#1-statements-and-quantifiers). Both directions of overlap in the [repeated-hit argument](Reciprocal.md) can be large here.

## 1. The rule and the exact blue clique number

Take an integer $a\ge4$ divisible by four. The $n=a^6$ vertices are words of length six over $\{1,\ldots,a\}$, in lexicographic order. For distinct words let $f(x,y)$ be the first differing position. For $x<y<z$ set $j=f(x,y)$. Give red precisely when
$$
f(x,z)<j,\qquad x_j=z_j.
$$
This uses a coordinate coincidence as in the [earlier grid](Diffuse.md#5-one-point-per-group-can-still-destroy-the-gain), related to the [Cooper–Mubayi construction](https://arxiv.org/pdf/1312.0813#page=2). A red triple has $j\ge2$, so it can be assigned to $xy$. The graph of pairs agreeing in their first coordinate covers all red triples. Each pair has at most $a^5$ assigned receivers since $z_j=x_j$.

**The largest blue clique has size $6(a-1)+1$.** In a blue set each word $x$ must be the last occurrence of its value in at least one coordinate. Otherwise take a later word $y$ maximizing $j=f(x,y)$ among later words, and take a later word $z$ agreeing with $x$ at $j$. The latter exists by the supposition. Its first difference from $x$ must be earlier than $j$ by maximality and agreement. Therefore $z>y$, producing a red triple. There are $6a$ coordinate-value pairs, and the last word uses six of them, proving the upper bound. For equality take all words with at most one coordinate below $a$. For each nonfinal word, the first mismatch with every later word is at its unique nonmaximum coordinate, preventing red.

Thus $t=6a-4$ gives no blue $t$-clique. The covering density is $(a^5-1)/(a^6-1)<1/a<6/t$.

## 2. The fourteen tests

Let $R_d(v,q)$ be an upper bound for the number of red triples lying completely in a prefix class containing $v$ selected words with $d$ coordinates left, plus those with two selected words there and one of $q$ selected later words outside this prefix. At depth zero only $v=0,1$ are possible and the count is zero.

For $d\ge1$ split into nonempty children in increasing order of the next coordinate value, with sizes $a_i$ and later totals $b_i=\sum_{j>i}a_j$. Use the maximum over all ordered positive compositions of $v$ of
$$
\sum_i R_{d-1}(a_i,q+b_i)+q\max_i a_i b_i .
$$
Set $R_d(0,q)=0$ and omit impossible child states. The sum handles the case that the two earliest words belong to the same child. If they differ at the next coordinate, the third word must be outside the prefix and match the first one's child at that coordinate. Each outside word can match at most one child. This proves the upper bound, allowing even more children than the alphabet when computing it.

The [integer certificate](check_grid.py) checks this recursion in two ways for all $v+q\le28$. The first maximizes with and without one bonus. The second records each possible maximum product $a_i b_i$ separately. The resulting blue lower bounds are $\binom v3-R_6(v,0)$.

| $v$ | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| Blue lower bound | 76 | 99 | 127 | 157 | 193 | 233 | 280 | 333 | 392 | 457 | 530 | 608 | 694 | 790 |
| Required | 3 | 42 | 81 | 120 | 159 | 198 | 237 | 276 | 338 | 416 | 494 | 572 | 650 | 728 |

Run the check with

~~~sh
python check_grid.py
~~~

At seven coordinates this particular upper estimate on red triples is inconclusive.

## 3. Where the overlap occurs

Use $m=a$ first-coordinate rows of size $H=a^5$. In each of the first $a/2$ rows choose a source pair $xy$ with $x_2\le a/2<y_2$. Use receivers $z$ in the last $a/2$ rows with $z_2=x_2$. All these incidences are forced. Each such pair has $H/2$ receivers in this subfamily. Each receiver with $z_2\le a/2$ in the last half of the rows gets assignments from all $a/2$ first rows, with $a^4 H/2$ source pairs in each. For each indicated $x,z$ at least $H/2$ partners of $x$ send to $z$. Thus the sum of squares in [condition (2)](Reciprocal.md#1-statement) is $\Omega(mH^4)$.

The interaction with a single destination can still be small. In the whole construction a pair reaches at most $H/a$ vertices in any different row. For a fixed $x$, any outside $z$ appearing with it in an assigned pair must agree with $x$ in some position $2,\ldots,6$ if $x$ is the earlier endpoint. If it is the later endpoint and the first mismatch with the earlier endpoint is $j$, the earlier word agrees with $z$ at $j$. For each such $j$, at most $H/a$ possible partners have that prescribed value. These two bounds give $\sum_{z\in V_i}u_{xz}=O(H/a)$ for an outside row, using [the weights in Reciprocal](Reciprocal.md#1-statement). In the other direction, for fixed receiver $x$ at most $5H/a$ earlier endpoints in any one source row can match it at a position after the first. Thus $\sum_{z\in V_i}u_{zx}=O(H/a)$ as well. Condition (3) holds.

Both (4) and (5) fail. For three points in distinct rows sharing the same second coordinate at most $a/2$, every earlier point has at least $H/2$ partners sending to the later point. Each of the three weights $v$ is at least $1/2$. There are $\Omega(a^3\cdot a\cdot a^{12})=\Omega(mH^3)$ such triples. For each of the $\Omega(mH^2)$ displayed source pairs, a positive fraction of ordered pairs in its displayed receiver list lie in different rows with that same second coordinate, hence have weight at least $1/2$. This contributes $\Omega(mH^4)$ to (5). All vertex weight sums are $O(H)$ by the per-row bounds and all lists have size at most $H$, so the fixed cutoffs in those conditions do not prevent these estimates.

The example therefore shows why the weighted triangles and within-list interactions need attention together. It gives no obstruction at $n\ge2^{t^2}$.
