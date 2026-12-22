# A saving depending on the scale, with no exceptional start

**Partial result for Erdős 161(i).** Fix an integer $a\ge 2^{42}$ once. Let $A=aT^2$, $U=AT$, $N\ge2^A$. For all sufficiently large $T$, every two-coloring of the triples has **one color** $b$ such that for **every positive integer** $s$, including all choices among tied optimizers,

$$
Q_b(s):=s q_{b,s}+2s q_{b,2s}
\ \le\ \frac35 U-\max\left\{\delta(s)U,\ 0.19T\log_2 T\right\}. \tag{1}
$$

An explicit choice is
$$
d=\max(4,\lceil 32s/a\rceil),\qquad
R=2^{16^d},\qquad
k=\lceil 12R/d\rceil,\qquad
\Lambda=k^d,\qquad
\delta(s)=(1000\Lambda)^{-2}.
$$

Thus **every fixed finite interval**, however long, has a fixed positive normalized saving at the same $a$. For example on $1\le s\le K$ use $\min_{1\le v\le K}\delta(v)$. The saving can be extremely small. The [previous initial interval](Lists.md) has a much better constant where it applies. The [one-exception estimate](Separation.md) retains its stronger constant away from the exceptional start. The new theorem controls that start too, at a weaker threshold. Since $\delta(s)\to0$, this leaves open a fixed positive saving uniform over starts growing with $T$.

The [Lean file](Erdos161Pattern.lean) checks the deficit inequality, the disjointness count and the two list inequalities used below. The full proof of (1) is written mathematics. It uses the [pattern-copying method of Mubayi, Section 3, Lemma 4](https://arxiv.org/pdf/2611.33108#page=9). We apply the inequality to a single specified **exact** coloring of the crossing triples. This avoids raising the cost to the reciprocal of a sparse clique density.

## 1. A near maximum gives a frequent exact pattern

Use the [cost and notation](Bands.md#1-statement). At the first price $s$ put $M=|S_s|$, $I=\log_2(1/p(F_s))$, $E=A(T-M)+I$, $h=h_s$. A survivor is a uniform injection conditional on satisfying $F_s$. Write $J$ for the expected number of the $h$ omitted triples that actually agree with the target color. With $x=sh$ and $y=s h_{2s}$,

$$
3x+E\le U+1,\qquad x+5y+E\le U+1.
$$

The first inequality is projection at $s$. The second follows by projection at $2s$ and $D(2s)\ge D(s)+s h_{2s}$. An omitted triple agreeing with the target cannot pass the [local obstruction test](Local.md#1-what-the-tests-measure). Thus $Q_b(s)+sJ\le x+2y$, giving

$$
5Q_b(s)+5sJ+3E\le3(U+1). \tag{2}
$$

In Lean, `ExactCost161.deficit` gives an integer upper bound for $E$ still satisfying (2), using the common denominator from [the size comparison](Sizes.md).

Fix $s$ and abbreviate $\delta=\delta(s)$. Assume
$$
T\ge4R,\qquad\delta U\ge1,\qquad Q_b(s)>(3/5-\delta)U \tag{3}
$$
for some color and some optimizer choices. Then (2) gives $E\le3\delta U$, $J\le2\delta U/s$. In particular $M\ge T/2$.

At least half of the survivors have at most $4\delta U/s$ agreements among the omitted triples. Each choice of these agreements determines the entire coloring on the active positions. Put $z=\sqrt\delta$. The number of choices is at most

$$
\sum_{i\le 4\delta U/s}\binom hi
\le z^{-4\delta U/s}(1+z)^h\le2^{5zU}.
$$

Indeed $h\le U/(3s)$ by the degree bound, $\log_2(1+z)\le2z$ and $z\log_2(1/z)\le1$. Hence one exact labeled coloring on the active positions occurs with unconditional probability at least $2^{-I-1-5zU}$ in an injection. With independent sampling **with replacement** it occurs with probability at least $2^{-7zU}$, since an independent $T$-tuple is injective with probability at least $1/2$ and $I+2\le5\delta U$. For this sampling extend the original coloring to repeated vertices in any fixed way.

## 2. Copying and enlarging lists

Take $R$ disjoint lists of $m=\lfloor T/(2R)\rfloor$ active positions, ignoring any unused positions. Keep just the prescriptions involving three different lists. They hold under independent sampling with probability at least $2^{-7zU}$.

For one list, fix the entries $y$ of all other lists. If an exterior condition fails, set every $f_i(y)=0$. Otherwise let $f_i(y)$ count choices at position $i$ satisfying its prescriptions. A crossing triple uses at most one position of the chosen list. Thus the number of successful assignments is $\sum_y\prod_i f_i(y)$. By Hölder,
$$
\left(\sum_y\prod_i f_i(y)\right)^m
\le \prod_i\sum_y f_i(y)^m.
$$
For at least one $i$, copying its entire set of prescriptions to each slot of this list leaves at least as many successful assignments. This is `ExactCost161.copy_exact`. This operation preserves equality of prescriptions on lists already processed. After processing each list the prescribed color depends only on the three list indices.

The chosen $R$ suffices for a monochromatic set of $d$ indices in this coloring. For clarity, build $r=4^d$ representatives successively, retaining after each choice a largest class of unused vertices with fixed colors to the new representative and each earlier representative. At step $j$ at most $2^{j-1}$ classes occur. The remaining size after $j$ steps is at least $R/2^{\binom j2}-j$, so the construction succeeds. Color each pair of representatives by its color to later vertices, arbitrarily for a pair ending at the last one. The ordinary graph Ramsey bound $\binom{2d-2}{d-1}\le r$ gives the required $d$ indices.

Keep only these $d$ lists and their mutual crossing conditions, of some color $b'$. Their probability is still at least $2^{-7zU}$. Enlarge each list in turn to $k$ times its length. If the current success probability is $p$, the new one is at least $p^k$. Indeed for a uniform exterior let $f$ be the fraction of a single slot's allowed values, zero if the exterior fails. Then $\mathbb E f^{mk}\ge(\mathbb E f^m)^k$. This is `ExactCost161.lengthen` in count form.

Since $m\ge T/(4R)$, the enlarged lists each have room for $L=\lceil 2T/d\rceil$ entries. Keep just that many in each. The probability all transversal triples have color $b'$ is at least
$$
2^{-7zU\Lambda}\ge 2^{-U/100}. \tag{4}
$$

## 3. Returning to the original tuple size

There are $dL$ independent slots with $2T\le dL\le3T$. If fewer than $T$ distinct vertices occur, at least $T$ slots repeat an earlier value. Exposing in order and taking a union bound over repeat locations gives probability at most $2^{3T}(3T/N)^T\le2^{-U/2}$. Comparing with (4), some **fixed** choice of $T$ slots is injective and satisfies its own crossing conditions with probability at least $2^{-U/100-1-3T}$. Indeed each successful sample with $T$ distinct entries supplies such a choice and there are at most $2^{3T}$ choices.

Condition these slots on being injective. This can only increase that lower bound for their crossing conditions. Take the $T$ positions all active, requiring precisely the transversal triples in color $b'$. This pattern leaves at most $T^2(L-1)/2$ omissions, by choosing a same-list pair and then a third position. At **every** price $v\le s$ it gives

$$
D_{b'}(v)\le U/100+1+3T+sT^3/d\le U/16.
$$

Here $s/d\le a/32$. The [two-price estimate](Twins.md#3-paying-for-the-second-scale) now bounds **every** pair of optimizers in this color by
$$
v h_{b',v}+2v h_{b',2v}
\le \tfrac25(U+1)+\tfrac35D_{b'}(v)\le0.44U. \tag{5}
$$

In particular $b'$ must be the color opposite to the one in (3). The use of the actual local average in (2) matters. A near maximum of the omission count alone does not give the bound on $J$ used here.

## 4. Selecting a single color

First consider just starts satisfying $T\ge4R(s)$ and $\delta(s)U\ge1$, with required saving $\delta(s)U$. If each color has any violating optimizer pair, take the **larger** of the two violating starts. By (3)–(5) some color is below $0.44U$ there and throughout the earlier interval, contradicting one of the violations. This proves the assertion for every fixed finite interval without using any asymptotic entropy argument.

For the full assertion (1) we record the needed consequence of [the logarithmic saving proof](Saving.md). For fixed $a$ and sufficiently large $T$, if a color at a start $s$ has
$$
s h_s+2s h_{2s}>3U/5-0.19T\log_2 T, \tag{6}
$$
then some color has $D_{b'}(s)\le U/16$. Here the quantifier about the smaller starts is important, so we spell out how the earlier proof gives this consequence.

* By (2) in [Saving, Section 1](Saving.md#1-what-near-equality-would-force), using its notation $E_0=U-3s h_s\ge I-1$, (6) forces $E_0\le T\log_2 T$ for large $T$ and $I\le(19/60)T\log_2 T+O(1)$. All positions are active. This uses only the color in (6).
* If $s\ge T^{2/3}$, [Sections 2 and 3](Saving.md#3-larger-scales) already give $I\ge(1/3-o(1))T\log_2 T$ for that color, a contradiction.
* For $s\le T^{2/3}$, the only use of a near maximum in the other color occurs in [Section 4.1](Saving.md#41-a-nearly-constant-pattern-would-give-a-cheap-competitor). If the density claim there fails, that section constructs some color $b'$ with $D_{b'}(s)\le(3+o(1))\binom T3+O(T\log_2^3 T)\le U/16$. If the density claim holds, Section 4.2 again gives $I\ge(1/3-o(1))T\log_2 T$, impossible. The lower restriction $s\ge128$ there follows from $3s h_s\le sT^3/2$ and the bound on $E_0$.

Since $D_{b'}$ is nondecreasing, (5) follows for all earlier starts in this case too.

Finally, if $\delta(s)U\ge0.19T\log_2 T$ then for all large $T$ the two size conditions in (3) hold automatically. Indeed $\delta(s)U\ge1$, and eventually $T\ge a$ so $T^4\ge U\ge(1000\Lambda)^2$, which implies $T\ge4R$ by $k\ge12R/d$, $R\ge d^2$, $d\ge4$. Thus every violation of (1) gives (5) throughout the earlier interval, via either (3) or (6). The larger-start argument now proves (1) for one color across all starts and all ties.

## 5. What remains

With $a$ fixed, a sequence approaching $3/5$ simultaneously in both colors must escape every bounded range of starting prices. The copying proof pays $\Lambda$ for expansion after Ramsey selection. Its reciprocal tends to zero. A bound that keeps a positive normalized saving for unbounded starts would go beyond (1). The [fixed-budget reduction](Prefix.md#2-a-prescribed-scale-depending-on-the-tuple-size) explains the consequence for a single prescribed growing pair.

For the finite Lean results, compile [Erdos161Sizes.lean](Erdos161Sizes.lean) and its dependencies first, then run

```sh
lake env lean -o Erdos161Pattern.olean Erdos161Pattern.lean
```

The four axiom reports list only `propext`, `Classical.choice` and `Quot.sound`.
