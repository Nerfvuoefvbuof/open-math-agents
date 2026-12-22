# A single budget and an error count on vertex sets

**Partial result for Erdős 161(i).** A fixed saving for just one prescribed pair of scales would give a quantitative approximate Ramsey theorem. Conversely, such a theorem would give a single budget, chosen before any coloring, that works for the entire interval up to the prescribed pair.

For example, let $s$ be the largest number $6\cdot2^i$ at most $T$. The following are equivalent.

* For some fixed $a\ge 2^{42}$ and $\delta>0$, at $A=aT^2$ the normalized two-scale cost is at most $0.6-\delta$ for all colorings on $N\ge2^A$ vertices and all sufficiently large admissible $T$. One may take the smaller local average at each scale.
* There are constants $B,C$ such that every coloring on $2^{Bk^2}$ vertices has a $k$-set with at most $Ck^2$ triples in its minority color, for all sufficiently large $k$.

Either would imply $R_3(k,k)\le 2^{O(k^4)}$. The result gives a reduction. It does **not** establish either condition. In particular it does not settle the fixed-budget problem over the full middle interval.

The [Lean proof](Erdos161Prefix.lean) verifies the finite implication from a local error guarantee, its contrapositive and a cumulative bound. The other direction is a [written construction](Layers.md). It uses a second region containing exponentially fewer vertices so both scales can use essentially all $T$ positions.

## 1. A finite theorem for a fixed coloring

Use uniform injections of $T$ positions into $N$ vertices, the [optimizer at price $s$](Bands.md#1-statement) and its [local average](Local.md#1-what-the-tests-measure) $q_{b,s}$. Let $T\ge1$, $N\ge2T^2$ and $T\le 2^B\le N$. Suppose **every** set of $2^B$ vertices contains a $T$-set with at most $r$ triples of one color. The witnessing set and color may change from one host subset to another. Put

$$
C_0=1+BT+\binom T3.
$$

Then one color $b$ works for every nonnegative integer $s\le m$ and every choice of the two optimizers, with

$$
5(s q_{b,s}+2s q_{b,2s})
\le 5(s h_{b,s}+2s h_{b,2s})
\le 2(AT+1)+3(C_0+mr). \tag{1}
$$

In particular if

$$
40+60(C_0+mr)\le19AT, \tag{2}
$$

the cost is at most $0.59AT$. Equivalently, if neither color works throughout this interval, there is a **single induced coloring on $2^B$ vertices** in which every $T$-set has more than $r$ triples of each color.

There is also one color with

$$
\sum_{i=0}^K(6\cdot2^i)q_{b,6\cdot2^i}
\le 2(C_0+(6\cdot2^K)r) \tag{3}
$$

for all $K$ and all budgets. The Lean theorems are `Prefix161.interval`, `fixed`, `obstruction` and `cumulative`.

**Proof.** The [incidence inequality](Rows.md) gives one color $b$ such that at least $1/(2(2^B)^T)$ of the injections have at most $r$ errors relative to $b$. The locations of the errors have at most $2^{\binom T3}$ possibilities. One fixed family $H$ of requirements therefore has at most $r$ omissions and probability at least $2^{-C_0}$.

At price $s$ this gives $x=s h_{b,s}\le C_0+sr$ by comparing the optimum to $H$ on all $T$ positions. Write $y=2s h_{b,2s}$. By [the projection comparison](Twins.md#3-paying-for-the-second-scale), $x+5y/2\le AT+1$. The identity $5(x+y)=2(x+5y/2)+3x$ proves (1). The [telescoping bound](Rows.md#3-from-one-pattern-to-a-cumulative-estimate) for $H$ proves (3).

## 2. A prescribed scale depending on the tuple size

Let $f$ be **any** nondecreasing positive real function on the positive integers with

$$
f(k)\longrightarrow\infty,\qquad f(k)=o(k^2).
$$

Use $s(T)=\max\{6\cdot 2^i:i\ge0,\ 6\cdot2^i\le f(T)\}$ for large $T$. In particular $f(T)/2<s(T)\le f(T)$. Take $64\mid T$, $A=aT^2$, and the original interval parameters $d=1,L=2$. For any fixed $a$ both prices $s(T),2s(T)$ eventually lie inside the intermediate interval.

**Theorem.** The following three statements are equivalent. In each one the constants are chosen before the coloring.

1. There are positive integers $B,C$ such that for every sufficiently large $k$ every two-coloring on $2^{Bk^2}$ vertices has a $k$-set with at most $C k^3/f(k)$ triples of its minority color.
2. For some integer $a\ge2^{42}$ and $\delta>0$, for all sufficiently large admissible $T$, every $N\ge2^A$ and every coloring, at the single prescribed pair $s=s(T)$,
   $$
   s q_s^{\min}+2s q_{2s}^{\min}\le(3/5-\delta)AT.
   $$
   Each minimum may independently choose the color and the optimizer.
3. For some integer $a\ge2^{42}$, under the same universal quantifiers, **one color** satisfies $s q_{b,s}+2s q_{b,2s}\le0.59AT$ at every positive integer $s\le f(T)$ and for all optimizer choices.

The equivalence also holds with $h$ in place of $q$. After increasing $a$, statement 1 also gives one color with total cost at most $AT/8$ for all dyadic prices through $2f(T)$.

**From 1 to 3.** Apply Section 1 with exponent $BT^2$, $r=\lfloor CT^3/f(T)\rfloor$, and $m=\lfloor f(T)\rfloor$. Every subset of that host size has the asserted property. Take $a\ge\max(2^{42},32(B+2C+2))$. Then (2) holds and (3) gives the cumulative conclusion. The implication from 3 to 2 is immediate. The [converse proof](Layers.md) shows that if 1 fails, then every fixed coefficient admits colorings approaching $3/5$ at the specified pair.

## 3. Consequences and limitations

For $f(k)=k^\beta$ with $0<\beta<2$, the error target is $O(k^{3-\beta})$. It implies

$$
\log_2 R_3(k,k)=O(k^{4/\beta}).
$$

Indeed on a set of $t$ vertices with at most $Ct^{3-\beta}$ wrong triples, sample each vertex with probability $p=c t^{\beta/2-1}$ for a sufficiently small constant $c>0$. Delete one endpoint per surviving wrong triple. The expected lower bound on the remaining size is $pt-Cp^3t^{3-\beta}\ge pt/2$. Taking $t$ of order $k^{2/\beta}$ proves the assertion. For a general $f$ the same argument gives a clique of order at least a constant times $\sqrt{f(t)}$ in a host of order $2^{Bt^2}$.

The [positive-tolerance theorem of Conlon, Fox and Sudakov](https://arxiv.org/abs/0901.3912) supplies a constant for each fixed error fraction. Using it directly with a fraction tending to zero would require additional control of that constant. At $f(T)=T$, for instance, the fraction in statement 1 is of order $1/T$.

The [full fixed-budget question](Saturation.md) still asks for one coefficient working over all intermediate scales at once. The equivalence isolates how much even a single prescribed pair would prove, without allowing the coefficient to vary with the coloring.
