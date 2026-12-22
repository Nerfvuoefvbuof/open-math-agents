# A fixed budget for a longer initial interval

**Unconditional partial result for Erdős 161(i).** Fix an integer $a\ge2^{42}$ before seeing the coloring. Let $T\ge1$, $A=aT^2$, and $N\ge 2^A$. For every two-coloring of the triples on $N$ vertices, there is **one color** in which
$$
s q_s+2s q_{2s}\le s h_s+2s h_{2s}\le \frac{11}{20}AT
\quad\text{for every positive integer}\quad
s\le \frac{a\log_2 a}{8}. \tag{1}
$$
The conclusion holds for all optimizer choices in that color. At $a=2^{42}$ it includes every pair starting at $s\le5.25a$, so in particular it covers some pairs in the [intermediate interval](Tails.md#3-an-equivalent-middle-interval-test). For fixed $a$ the cutoff is independent of $T$. The full question includes first scales growing with $T$.

The [Lean file](Erdos161Lists.lean) verifies the conditional counting inequalities and the deduction of (1) from the coverage and numerical inequalities below. The row construction, collision estimate and parameter choices are written proofs. This argument uses the [earlier row approach](Rows.md) and the idea of copying list entries, as in [Mubayi, Section 2](https://arxiv.org/pdf/2611.33108#page=3).

## 1. Making a color constant on three lists

We use tuples of independent uniform entries from a finite set, allowing repetitions. Extend the triple coloring to repeated entries arbitrarily, for example by assigning red to them.

Suppose an event $P$ has positive probability. For a particular list of $d$ slots, assume that after fixing the slots outside the list to a configuration $y$, the assignments allowed by $P$ are all $d$-tuples drawn from one common set of size $a_y$. The set may depend on $y$. Empty fibers are permitted. Consider a new test on one slot and the exterior, with $b_y$ choices passing. The size of $P$ is $M=\sum_y a_y^d$. If under $P$ the first slot passes with probability at least $1/R$, then
$$
M\le R\sum_y b_y a_y^{d-1}
\quad\Longrightarrow\quad
M\le R^d\sum_y b_y^d. \tag{2}
$$
Indeed Hölder bounds the sum on the left by $(\sum_y b_y^d)^{1/d}M^{1-1/d}$. Equivalently, conditional on $P$, all $d$ slots pass with probability at least $R^{-d}$. This is `Lists161.copy`.

Take three disjoint lists of lengths $m,n,p$, each with the stated property under the **same event** $P$. Choose a color that occurs with probability at least $1/2$ on their first entries under $P$. First copy the test along the first list. Next, the test on a single slot of the second list asks for the chosen color with **every** first-list slot and the first slot of the third list. Finally test a slot of the third list against every pair from the first two. Each application of (2) uses the original $P$, with earlier tests built into the new single-slot test. Thus all $mnp$ triples have that color with conditional probability at least $2^{-mnp}$. This is the three-step inequality `Lists161.rectangle`. The three lists need not be independent under $P$.

## 2. A multipartite count

For $d,m\ge1$ set
$$
R_d=\binom{2d-2}{d-1},\qquad r=2R_d,\qquad L=2mr=4R_dm.
$$
On a host of size $2^{L^2}$ there exist $d$ disjoint groups of $m$ vertices, all triples meeting three different groups having a common color.

Take $r$ rows of $2m$ entries each, sampled independently with replacement. For each pair of rows $i<j<r$, numbered from $1$, we will impose a single color on all triples choosing one entry of row $i$, one of row $j$, and one of **any** row after $j$. Process pairs by increasing $j$, breaking ties by increasing $i$.

Let $P$ consist of the conditions imposed so far. It has positive probability by induction. The three lists for the new step are rows $i,j$ and the concatenation of the rows after $j$. For either individual row every previous condition uses at most one slot of that row in each triple and treats its slots identically. For the concatenated list the same is true because the second row of each previous pair has index at most $j$. Its future condition treats every slot after $j$ alike. Fixing the exterior of any one list therefore leaves an unrestricted product of copies of one admissible set, or no assignments. Section 1 applies.

The probability that all final conditions hold is at least
$$
2^{-\sum_{i<j<r}(2m)^3(r-j)}
=2^{-\binom r3(2m)^3}\ge 2^{-L^3/6}.
$$
In the equality the sum counts each three-row choice once.

Read slots in row order, calling a slot repeated if its value has appeared earlier. The probability of at least $L/4$ repeats is at most
$$
2^L\left(L\,2^{-L^2}\right)^{L/4}<2^{-L^3/6}
$$
for $L\ge8$. For the bound choose the repeat locations and condition successively on the past. The strict inequality follows from $1+(\log_2 L)/4<L^2/12$. The only smaller possible $L$ is $4$, where $d=m=1$ is immediate.

Hence the conditions hold for some assignment with fewer than $L/4$ repeats. At least $r/2=R_d$ rows have $m$ or more fresh entries each. Color each row pair by its imposed color, assigning any color when the second row is the last one. The ordinary graph Ramsey bound $R_2(d,d)\le R_d$ gives $d$ rows all of whose pairs have one color. This bound follows by induction from $R_2(i,j)\le R_2(i-1,j)+R_2(i,j-1)$ with the usual boundary value one. Choose $m$ fresh entries in each selected row. They are globally distinct, and each transversal triple has the color assigned to its first two rows.

## 3. Covering sets at the required budget

Put $z=\log_2 a$ and take
$$
D=\left\lceil z/4+1/8\right\rceil,\qquad
d=\min(T,D),\qquad m=\lceil T/d\rceil,\qquad
B=(4R_dm)^2,\qquad M=\lfloor az/8\rfloor .
$$
In every set of $2^B$ vertices take the groups from Section 2. Select $T$ of their vertices, with at most $m$ in a group. Any triple that fails to have the transversal color uses at least one same-group pair. There are at most $T(m-1)/2$ such pairs. Thus the [covering hypothesis](Prefix.md#1-a-finite-theorem-for-a-fixed-coloring) holds with $r_*=\lfloor T^2(m-1)/2\rfloor$ errors, assuming $B\le A$. Here $T\le L$ since $4R_d\ge d$ and $dm\ge T$.

We verify the stronger estimate
$$
2+BT+\binom T3+M r_*\le AT/4. \tag{3}
$$
In particular the host is large enough. We use
$$
R_d^2\le\frac{16^{d-1}}{3d-2}.
$$
This holds at $d=1$. For the induction multiply by $(4-2/d)^2$ and use $(2d-1)^2(3d+1)\le4d^2(3d-2)$, whose two sides differ by $d-1$.

Let $u=D-z/4$, so $1/8\le u<9/8$ and $D\ge11$. If $T>D$, then $m\le 2T/D$ and $m-1<T/D$. It follows that
$$
\frac{BT+M r_*}{AT}
\le\frac{64\cdot16^{u-1}}{(3D-2)D^2}+\frac14-\frac{u}{4D}.
$$
For these parameters
$$
256\cdot16^{u-1}\le \frac{19}{20}u(3D-2)D.
$$
It suffices to check $D=11$ and $u=1/8,9/8$ by monotonicity in $D$ and convexity of the left side in $u$. At the endpoints the left sides are $16\sqrt 2$ and $256\sqrt 2$, while the right sides are $6479/160$ and $58311/160$. The resulting slack below $1/4$ is at least $u/(80D)\ge1/(640D)$. This covers $(2+\binom T3)/(AT)\le3/a$, since $a\ge2^{42}$ and $D\le z/4+9/8$.

If $T\le D$, then $m=1$ and $r_*=0$. The sequence $R_t/t$ is nondecreasing by its consecutive ratios. Thus
$$
\frac{B}{A}\le \frac{16R_D^2}{aD^2}
\le \frac{16\sqrt2}{(3D-2)D^2}<1/100,
$$
which also gives (3).

## 4. Conclusion

Use the [finite estimate](Prefix.md#1-a-finite-theorem-for-a-fixed-coloring) with first-scale cutoff $M$ and $r_*$ errors. In its notation $C_0+M r_*\le AT/4-1$. Thus one color works simultaneously for every $s\le M$ with
$$
5(s h_s+2s h_{2s})\le 2(AT+1)+3(AT/4-1)\le 11AT/4.
$$
This last deduction is `Lists161.quarter`. It proves (1). The [cumulative version](Erdos161Prefix.lean) also gives a color with total weighted imbalance at most $AT/2$ through the same cutoff $M$.

The missing range persists. Taking more groups improves the error bound, but the host exponent in this construction grows exponentially in the group count. That prevents taking $d\to\infty$ with $a$ fixed.
