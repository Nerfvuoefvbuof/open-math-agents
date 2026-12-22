# Joint bounds for consecutive scales

**Partial result for Erdős 161(i).** For arbitrary triple colorings, one can bound an entire interval of $m$ consecutive scales by a constant $C_m$ times the budget, with at most one extra bit in the budget. For example, three consecutive scales cost at most $61/75$ of this enlarged budget, an improvement over adding the three individual bounds. The estimate holds separately in each color.

[Lean](Erdos161Bands.lean) verifies the bound including its dependence on $m$. A second [Lean proof](Erdos161Matching.lean) gives a [one-scale test equivalent to the open endpoint](Matching.md). The [conditional sharpness argument](Saturation.md) is written mathematics. It shows that if the quadratic Ramsey bound fails, the constants below can be approached even when charging only the smaller average at each intermediate scale.

## 1. Statement

Let $t\ge1$ and $n\ge2t^2$. Use all injections of $t$ positions into $n$ vertices. For a target color $b$, let $p(F)$ be the probability that every triple in a family $F$ of positions has color $b$. For $S\subseteq[t]$ and $F\subseteq\binom S3$ write $h(S,F)=\binom{|S|}3-|F|$. Fix a positive integer $A$. The application uses $A=at^2$.

For $s>0$ minimize over $p(F)>0$ the cost

$$
D(s)=\min_{S,F}\left[A(t-|S|)+\log_2(1/p(F))+s\, h(S,F)\right].
$$

Take any minimizer $S_s,F_s$ at each scale. Write $h_s=h(S_s,F_s)$ and let $q_s$ be the expected number of [local obstructions](Local.md#1-what-the-tests-measure) with $R=2^A$ and $B=2^s$. It satisfies $q_s\le h_s$. For $s\ge4$ we also have $q_s\ge3h_s/4$.

**Theorem.** For any integer $u\ge1$ and $m\ge1$, put $s_i=u2^i$, $0\le i<m$. Then

$$
\sum_{i=0}^{m-1} s_i q_{s_i}
\ \le\ \sum_{i=0}^{m-1}s_i h_{s_i}
\ \le\ C_m(At+1),
\qquad
C_m=\max_{0\le j<m}
\left(2-\frac{1}{3\cdot2^j}-\frac43\left(\frac45\right)^{m-1-j}\right).
\tag{1}
$$

The theorem `Match161.band` states the bound on the averages with a witness $j$. Its proof first bounds the sum with $h_{s_i}$. The original dyadic sequence is obtained by taking $u=6\cdot2^p$.

| Number of scales $m$ | Maximizing $j$ | $C_m$ |
|---:|---:|---:|
| 1 | 0 | $1/3$ |
| 2 | 0 | $3/5$ |
| 3 | 0 | $61/75$ |
| 4 | 0 | $123/125$ |
| 5 | 1 | $863/750$ |
| 8 | 1 | $46369/31250$ |

For one scale the sharper $s q_s\le At/3$ holds whenever $n\ge t$. The constants $C_m$ increase to $2$, as seen by taking $j$ near $m/2$. Thus (1) alone does not give the [required middle interval bound](Tails.md#3-an-equivalent-middle-interval-test).

## 2. Counting projections of surviving tuples

Fix $s$ and an optimum $S,F$. Write $X$ for the set of injections satisfying $F$. For each position $i$ let $d_i$ count the omitted triples on $S$ containing $i$. Deleting $i$ from $S$ and dropping every incident constraint cannot decrease the number of satisfying injections. The deletion costs $A$ if $i\in S$, and saves $s d_i$. Thus $s d_i\le A$ for every active position, and

$$
3s h_s\le A|S|.
$$

These estimates are `degree_bound` and `cap`. Above $A/2$ the omitted triples form a matching.

We can also keep track of how many more injections become possible after a deletion. Let $\pi_i X$ denote the distinct assignments on the other $t-1$ positions. Each one extends to at least $n-t+1$ injections once all constraints at $i$ are dropped. Comparing scores at the optimum gives

$$
2^{s d_i}(n-t+1)|\pi_i X|
\le 2^{A\,\mathbf 1_{i\in S}} |X|.
$$

Multiply over all positions. The discrete Loomis–Whitney inequality gives $|X|^{t-1}\le\prod_i|\pi_i X|$. Consequently

$$
2^{3s h_s}(n-t+1)^t\le 2^{A|S|}|X|. \tag{2}
$$

The Lean file proves the projection inequality by induction, applying finite Hölder to the slices at one coordinate. It then proves (2) in `project_bound`.

Write $(n)_t=n(n-1)\cdots(n-t+1)$. For $n\ge2t^2$ we have $(n)_t\le n^t\le2(n-t+1)^t$, for instance by Bernoulli's inequality. Substitution in (2) yields the crucial improvement

$$
D(s)+2s h_s\le At+1. \tag{3}
$$

The logarithmic cost already spent on making the tuple family rare is included in $D(s)$. A bound on the omitted degrees alone would miss it.

## 3. Optimizing the sum

Let $U=At+1$, $v_i=s_i h_{s_i}$ and $x=v_0$. Comparing optimizers at successive scales shows $h_{s_{i+1}}\le h_{s_i}$, so $v_{i+1}\le 2v_i$. Testing the optimum at $s_i$ at the preceding scale gives $D(s_i)-D(s_{i-1})\ge v_i/2$ for $i>0$. Since $D(s_0)\ge x$,

$$
P_i=x+\frac12\sum_{r=1}^i v_r\le D(s_i).
$$

In particular $x\le U/3$ and $P_i+2v_i\le U$. There are now two bounds on the same quantity,

$$
P_i\le 2^i x,\qquad
P_i\le\tfrac45 P_{i-1}+\tfrac15 U\quad(i>0).
$$

The first sums $v_i\le2^i x$. The second uses $v_i=2(P_i-P_{i-1})$. Iterating the second bound from each possible index $j$ gives

$$
\sum_{i=0}^{m-1}v_i=2P_{m-1}-x
\le\min_{0\le j<m}
\left[2U-2(4/5)^{m-1-j}(U-2^j x)-x\right].
$$

As $x$ ranges from $0$ to $U/3$, consecutive affine functions on the right exchange order at $x=U/(3\cdot2^{j+1})$. The minimum is affine between successive such points. Its maximum occurs at an endpoint of one of these intervals. The value at zero is zero. Substituting $x=U/(3\cdot2^j)$ gives exactly (1).

The formal proof uses integer powers in place of logarithms up to the final optimization. The lemmas `pay` and `combine_cost` show that $2P_i+4v_i\le2U$. The lemma `window` proves the numerical maximization over real variables.

## 4. Removing the one-bit correction for large sets

This last refinement is a written consequence. Instead of 1 in (3) use the exact loss $\eta=\log_2((n)_t/(n-t+1)^t)$. When $n\ge2t^2$, summing $\log_2(1+j/(n-t+1))$ over $0\le j<t$ gives $\eta\le2t^2/n$. The same proof yields $C_m(At+\eta)$.

Since $C_m$ has denominator dividing $3\cdot10^{m-1}$ and the sum with $h_{s_i}$ is an integer, for $n>12t^2\cdot10^{m-1}$ this implies the exact bound $C_m At$. Indeed the added term is smaller than the distance to any strictly larger integer.

For the Lean build commands see [verification](Matching.md#verification).
