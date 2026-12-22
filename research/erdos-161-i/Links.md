# Erdős 161(i) · How extensions of monochromatic sets can fail

**Partial result.** Suppose the zero-density threshold for triples has a different asymptotic order from the threshold at some fixed positive density below $1/2$. The [Lean proof](Erdos161Links.lean) shows that the same coloring must exhibit two kinds of failure, for **both colors and on every sufficiently large subset**. One is a local color imbalance. The other concerns nearly the entire weight of a family of monochromatic sets.

The [earlier reduction](README.md) identifies the remaining question with the boundedness of $\log R_3(k,k)/k^2$. This note does not decide that question. Section 4 explains why the local imbalance alone cannot decide it. The [range of the weighted test](Range.md) is studied separately.

## 1. Two restrictions on a coloring

Fix one color $b$ on the triples of $n$ vertices. Call a set a clique if all its triples have color $b$. This includes sets of fewer than three vertices. Suppose there is no clique of size $k\ge 2$.

For a clique $T$ define $U(T)$ to be the vertices outside $T$ that extend it to a clique. Write $L(T)=|U(T)|$. For $J\subseteq T$, let $Q(T,J)$ consist of ordered pairs $(y,z)\in U(T)^2$ such that for every $w\in J$, the vertices $y,z$ are distinct and $wyz$ has color $b$. In particular $Q(T,\varnothing)=U(T)^2$ includes the diagonal. For nonempty $T$, $Q(T,T)$ counts exactly the ordered pairs that extend $T$ together.

### Almost all the weight fails at one size

For $n\ge 2$ and any integer $D\ge 2$, put $a=16D^k$ and $R=a^{4k}$. Give each clique of size $r$ weight $L(T)^{2k-r}$ and let $M_r$ be the sum of these weights. Then **some $1\le r<k$** satisfies both

$$
M_r\ge n^{2k}R^{-r}
\quad\text{and}\quad
\sum_{\substack{|T|=r,\ T\ \mathrm{clique}\\
 D^k|Q(T,T)|\ \ge\ L(T)^2}}
 L(T)^{2k-r}<a^{-k}M_r .
$$

Thus a clique sampled proportionally to its weight has probability less than $(16D^k)^{-k}$ of passing even the weak test that a $D^{-k}$ fraction of its ordered extension pairs work together. The sampling favors cliques with many possible next vertices. The theorem is `Link161.concentration`.

### A common test on three equally large sets

Suppose $n\ge 2^{90k^2}$. There is a clique $S$ of size at most $k-2$, a subset $J\subseteq S$, and three possibly overlapping sets $X,Y,Z\subseteq U(S)$ of the same size $m\ge n\,2^{-64k^2}$.

Consider the ordered triples $(x,y,z)\in X\times Y\times Z$ for which $y\ne z$ and $(y,z)\in Q(S\cup\{x\},J)$. The test requires that $x,y$ extend $S$ together, that $x,z$ do so too, and that $wyz$ have color $b$ for every $w\in J$. In particular all three vertices are distinct.

Among these tested triples, the number of triples of the opposite color exceeds the number of color $b$ by at least

$$
2^{-51k}m^3 .
$$

The denominator here counts **all** ordered triples in the three sets. The theorem is `Link161.inverse`. The constants are explicit and have not been optimized.

## 2. What a jump would force

The theorem `Link161.hereditary` applies the two bounds to the original density question. If there is a jump at zero for triples, then for every $A$ and every lower cutoff $K$ there are $k\ge\max(2,K)$ and $N\ge 2^{Ak^2}$ with a two-coloring of triples having no monochromatic $k$-set. **Every restriction to at least $2^{90k^2}$ vertices**, in either choice of color, satisfies both conclusions above. The value of $D$ can be chosen after the restriction. The witnesses, including $r$, may differ with the restriction and color.

Indeed the failure of the quadratic Ramsey bound gives such colorings for arbitrarily large $k$ by finite Ramsey theory. Restriction cannot introduce a previously absent clique. The first statement about the coloring is proved in `Link161.far_from_quadratic`, and the simultaneous conditions are packaged in `Link161.hereditary`.

### A finite converse and the order of the quantifiers

Write $W(c,b,k,D)$ for the weighted condition of Section 1. For $n,k,D\ge2$ the [Lean file](Erdos161Links.lean) also proves

$$
\big(\forall D\ge2,\ W(c,b,k,D)\big)
\quad\Longleftrightarrow\quad
\text{there is no clique of color } b \text{ of size } k+1.
$$

A single $D$ with $D^k\ge n^2$ suffices on the left. The statements are `Link161.all_tests_iff` and `Link161.concentrated_iff`. For the forward implication, a $(k+1)$-clique gives a subset $T$ of each size $1\le r<k$ with $|Q(T,T)|\ge 2$. That $T$ passes the test and contributes at least one unit of weight. But $(16D^k)^k\ge n^{2k}\ge M_r$, contradicting the strict upper bound on the passing weight. Conversely if there is no $(k+1)$-clique then every $k$-clique has zero extensions. This still gives $M_k=0$ in the argument below.

Thus **a jump is equivalent** to the following statement. For every $A,K$ there are $k\ge\max(2,K)$, $n\ge\max(2,2^{Ak^2})$, and **one coloring** with $W(c,b,k,D)$ for both colors and every integer $D\ge2$. This is `Link161.jump_iff_tests`. In the converse direction a quadratic Ramsey bound with exponent $B$ would force a monochromatic $(k+1)$-set when $A=4B$, since $(k+1)^2\le4k^2$.

How far can the range of $D$ be shortened? The [separate written argument](Range.md) proves that testing $D=2^{Ck}$ for arbitrarily large constants $C$ suffices, even allowing a different coloring for each $C$. It also constructs an example satisfying all the tests up to $2^{hk}$ for one small absolute $h>0$ in both colors on every large restriction, despite the presence of large monochromatic cliques.

## 3. Proof outline

**From one layer to the next.** For nonempty $T$,

$$
|Q(T,T)|=\sum_{x\in U(T)}L(T\cup\{x\}).
$$

Write $q=2k-r$. When $D^k|Q(T,T)|\ge L(T)^2$, the elementary power mean bound gives

$$
L(T)^q\le a^{q-1}\sum_{x\in U(T)}L(T\cup\{x\})^{q-1}.
$$

Summing over the passing sets counts each larger clique at most $r+1$ times. Since $a^k a^{q-1}(r+1)\le R$, the inequality $M_r\le R M_{r+1}$ holds whenever at least $a^{-k}$ of the weight passes. The initial step holds directly because every singleton has $n-1$ extensions. Since $M_0=n^{2k}$ and $M_k=0$, there must be a first step where this inequality fails. That proves the concentration assertion.

**Locating a common failure.** For this part use the stronger passing test $D^r |Q(T,T)|\ge L(T)^2$. When it fails, add the elements of $T$ one at a time to $J$, starting from the empty set. At the first failure, with $x$ the element being added and $S=T\setminus\{x\}$, one has

$$
L(T)^2\le D^{|J|}|Q(T,J)|,\qquad
D|Q(T,J\cup\{x\})|<|Q(T,J)|.
$$

The theorem `Link161.clique_or_obstruction` finds the **same** $S,J$ for at least $n/R^4$ distinct vertices $x\in U(S)$, each with $L(S)\le a^6 L(T)$ and $n\le R^4 L(T)$.

Here is the mass estimate behind this step. For each $S$ with $r-1$ elements set $f_S(x)=L(S\cup\{x\})$ if such a failure occurs for some $J\subseteq S$, and set it to zero otherwise. If no common witness exists, at most $an/R^4$ vertices pass both size cutoffs for $f_S$, since $2^{|S|}\le a$. Splitting at $R^2 L(S)=n$ gives

$$
4R\sum_{x\in U(S)} f_S(x)^q
\ \le\ L(S)^{q+1} + (n/R)^{q+1}.
$$

For small $L(S)$ the second term suffices. Otherwise the exceptional vertices number at most $L(S)/(8R)$ and every other $f_S(x)$ is at most $L(S)/a^6$. Use $a^{6q}\ge 8R$. If the previous steps have succeeded, summing the error term costs at most $M_{r-1}$, since $r-1\le q+1$ and $n^{2k}\le R^{r-1}M_{r-1}$. Each failing $T$ was counted at least once. Thus the failing weight is at most $M_{r-1}/(2R)\le M_r/2$. The passing weight advances the induction, contradicting $M_k=0$.

**Equalizing the three sets.** Take $D=4$, let $X$ be the common witnesses and put $V=U(S)$. Each $x\in X$ has at least $|V|^2/(a^{12}4^k)$ tested pairs before excluding the diagonal. Fewer than one quarter survive adding $x$. Removing at most $|V|$ diagonal pairs leaves signed excess at least $|V|^2/(4a^{12}4^k)$ under the stated size assumption. Sum over $x$. Keeping the $|X|$ best rows and then the $|X|$ best columns preserves the average. The estimates $R^4\le 2^{64k^2}$ and $4a^{12}4^k\le 2^{51k}$ give the bounds.

## 4. A limitation of the common test

This section is an **informal construction**, separate from the Lean proof. It shows that both colors can have the common failure on every large subset while the coloring still has large monochromatic sets. The concentration condition excludes this example.

Fix $D\ge 4$. On an ordered set of $N$ vertices, independently assign each pair one of four labels $r_0,r_1,q_0,q_1$ with probabilities $1/8,1/8,3/8,3/8$, respectively. Write $P$ for the labels. On $i<j<\ell$ use the following rule for the triple color.

* If $P(i,j)=r_b$, give the triple color $b$ exactly when $P(i,\ell)=r_b$ and $P(j,\ell)=q_b$. In the other cases give it color $1-b$.
* If $P(i,j)=q_b$, give the triple color $1-b$.

One can fix a labeling where every two disjoint sets of size at least $L=\lceil 4096\ln N\rceil$ see all four label proportions within $1/32$ of their probabilities. Indeed for sizes $u,v\ge L$ the probability of any deviation on one pair of sets is at most $8\exp(-uv/512)$ by Hoeffding's inequality. Since $uv\ge L(u+v)/2$, summing over at most $N^{u+v}$ choices at each size gives a total below one for large $N$. The same proportion estimates hold inside any set of size at least $2L$ by averaging over balanced bipartitions.

Now take either color $b$ and any ordered subset $W$ of size $m$ with $t=\lfloor m/(2^{14}D)\rfloor\ge 64L$. Use the first $t$ vertices as one block, the next $t$ as a second, and the rest as a third. Some $w$ in the first block has at least $t/16$ neighbors of label $r_b$ in the second and at least $m/32$ in the third. For each block fewer than $L$ candidates can fail its bound, by the cross-set estimate. Let $B$ be these neighbors in the third block.

Take $S=J=\{w\}$. At least $t/32$ of the selected second-block vertices $x$ have at least $|B|/4$ neighbors of label $q_b$ in $B$. For each such $x$, put $T=\{w,x\}$ and $u=L(T)$ in the restriction to $W$. Then $u\ge m/128$. The members of $U(T)$ later than $x$ all satisfy $P(w,y)=r_b$ and $P(x,y)=q_b$. At most $2t\le u/(64D)$ members are earlier.

For two later members $y<z$, the condition $c(w,y,z)=b$ is exactly $P(y,z)=q_b$. Every such pair gives $c(x,y,z)=1-b$. The within-set estimate on later members, whose number $h$ is at least $(1-1/(64D))u$, gives at least $(11/32)h(h-1)>u^2/4$ ordered tested pairs. Fewer than $u^2/(4D)$ ordered pairs have an earlier member, so the first-loss inequalities hold. The size cutoffs hold as well for $k\ge3$, since $t/32\ge m/(2^{20}D)$ and $a=16D^k$.

This proves coexistence of the local witnesses for both colors on every such $W$. Yet a set with all pair labels equal is automatically monochromatic on triples. The elementary four-color graph Ramsey bound guarantees such a set of size proportional to $\log N$. To see this, repeatedly take a vertex and retain its largest single-label neighborhood. Among $4s$ successive choices some label is used at least $s$ times, and those vertices have that common pair label. Starting with $4^{4s}$ vertices suffices.

In particular take $N=2^{k^3}$ and $D=4$. For all sufficiently large $k$, every $m\ge 2^{90k^2}$ satisfies $t\ge64L$. Section 3 then gives the balanced three-set discrepancy in both colors on **every** subset of the required size. Nevertheless the coloring contains a monochromatic set of size $\Omega(k^3)$.

### Why concentration distinguishes the example

Keep $N=2^{k^3}$ and any such $m$. Test concentration with $D=64$. Fix either color $b$. Use only pairs of label $q_{1-b}$, so a clique of this label automatically has triple color $b$. In every reservoir of size $v\ge\max(2L,4)$ the ordered density of those pairs, including the diagonal in the denominator, is at least $(11/32)(1-1/v)>1/4$. Hence at least $v/8$ vertices have at least $v/8$ such neighbors.

Choose one of those vertices, then restrict the reservoir to its neighbors of that label. After $r<k$ steps there are at least $m^r8^{-r(r+1)/2}$ ordered choices of an $r$-clique $T$, each leaving a reservoir of size at least $m8^{-r}$. All reservoirs are large enough for the density estimate. In particular $L(T)\ge m8^{-r}$, and every ordered pair of the chosen label in the last reservoir extends $T$ together. Thus

$$
|Q(T,T)|\ge \tfrac14 m^2 64^{-r} \ge 64^{-k}L(T)^2.
$$

Each unordered clique is counted at most $r!$ times, and the total weight of all $r$-cliques is at most $m^{2k}/r!$. The fraction of weight passing the test is therefore at least

$$
8^{-r(r+1)/2-r(2k-r)}
\ \ge\ 8^{-2k^2}=64^{-k^2}>(16\cdot 64^k)^{-k}.
$$

This holds for every $1\le r<k$. The local witnesses coexist, but the strong concentration required by a jump fails in both colors. The construction in [Range.md](Range.md) addresses the stronger test using different pair labels and extra random triple colors.

## Reproduction

Use the [same pinned checkout](README.md#verification-and-sources) as for the earlier file. After building the threshold dependency, put both Lean files in the project root and run

```sh
lake env lean -o Erdos161Multiplicity.olean Erdos161Multiplicity.lean
lake env lean Erdos161Links.lean
```

The eight axiom reports in the extension use only `propext`, `Classical.choice` and `Quot.sound`. This is a local verification. No full proof has been submitted to Left to Solve.
