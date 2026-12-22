# A larger scale-dependent saving by random copying

This strengthens [the earlier estimate](Pattern.md) for arbitrary colorings. It uses the same fixed coefficient $a\ge2^{42}$, $A=aT^2$, $U=AT$ and $N\ge2^A$. All logarithms are in base two. For sufficiently large $T$ one color $b$ satisfies, simultaneously for all positive integer starts $s$ and all optimizer choices,
$$
s q_{b,s}+2s q_{b,2s}\le\frac35 U-
\max\{\delta_*(s)U,\ 0.19T\log T\}, \tag{1}
$$
where
$$
d=\max(4,\lceil 8s/(5a)\rceil),\qquad R=2^{16^d},\qquad
B=\binom R d,\qquad \delta_*(s)=\frac{1}{10^6B}.
$$

For orientation, the earlier formula used $\lceil32s/a\rceil$ in the maximum defining $d$, then paid for enlarging $d$ selected lists. Here every group keeps its original length. A factor $B$ enters when we require a favorable selection of representatives. The new bound still tends to zero. The [rate reduction](Threshold.md) would need substantially more.

The proof combines [the deficit estimate](Pattern.md#1-a-near-maximum-gives-a-frequent-exact-pattern) with a weighted version of the copying inequality in [Mubayi, Section 3](https://arxiv.org/pdf/2611.33108#page=9). The [Lean file](Erdos161Weighted.lean) verifies the logarithmic averaging inequality and the selection by fraction. The application to colorings is a written proof.

## 1. A weighted description of a near maximum

Fix a start $s$. For now suppose $T\ge2R$, and put $\delta=\delta_*(s)$ with $\delta U\ge1$. Suppose for some color $b$ and some choices at $s,2s$ the local cost exceeds $(3/5-\delta)U$. Use the first optimum on active positions $S$, with $M=|S|$, required triples $F$ and omitted triples $H=\binom S3\setminus F$. Let $I=\log(1/p(F))$ and let $J$ count the expected agreements with $b$ on $H$ in a uniform injection satisfying $F$. By [inequality (2) of the previous proof](Pattern.md#1-a-near-maximum-gives-a-frequent-exact-pattern),
$$
A(T-M)+I+sJ\le 1+(5/3)\delta U\le3\delta U.
$$

Independently sample the $M$ active entries with replacement, assigning any color on repeated vertices. For each triple give the sampled entries the following weight according to the **prescription** on their positions.

| Position triple | Actual color $b$ | Actual color opposite to $b$ |
| --- | ---: | ---: |
| In $F$ | $1$ | $0$ |
| In $H$ | $2^{-s}$ | $1$ |

The expected product of the weights, called its mass here, is at least
$$
\tfrac12\,2^{-I}\,\mathbb E[2^{-sZ}\mid F, \text{ injective}]
\ \ge\ 2^{-1-I-sJ}\ge2^{-4\delta U}.
$$
Here $Z$ is the number of actual agreements on $H$. We restricted to injective samples, which have probability at least $1/2$, and used convexity. This does not require fixing the exact agreement set.

## 2. Random copying

Partition the $M$ positions uniformly into $d$ labeled lists of fixed sizes differing by at most one. Each list is nonempty since $M\ge(1-3\delta)T$ and $T\ge2R$. Keep only the weights on triples from three different lists, increasing the mass.

Choose one representative slot uniformly and independently in each list. For each list in turn, copy the representative's prescriptions to every slot of that list. This changes the weight functions on the position triples. The vertex entries remain independently sampled.

For one list of size $m$, the old mass has the form $\sum_y\prod_i f_i(y)$, summing over exterior entries $y$. Indeed take the conditional average over slot $i$ of the product of the weights meeting it, then multiply by the $m$th root of the product of the exterior probability and all weights missing this list. No triple uses two slots of the list. The mass after copying $i$ equals $\sum_y f_i(y)^m$. By Hölder,
$$
\frac1m\sum_i\left(-\log\sum_y f_i(y)^m\right)
\le -\log\left(\sum_y\prod_i f_i(y)\right).
$$
Positivity of the original mass ensures positivity of every copied mass. This is `Weighted161.copy_log` up to the choice of logarithm base.

Consequently the expected final negative log mass is at most $4\delta U$. Each final crossing prescription is the original one on the three representatives. By randomizing the partition, their underlying set is a uniform $d$-subset of $S$.

Every $R$-subset contains a $d$-set on which all prescriptions are the same by the [elementary triple Ramsey bound](Pattern.md#2-copying-and-enlarging-lists). Double count pairs consisting of such a $d$-set and a containing $R$-set to see that at least a $1/B$ fraction of the $d$-sets work. Since negative log mass is nonnegative, some such selection has cost at most $4B\delta U=4\cdot10^{-6}U$. This is the averaging step in `Weighted161.choose_good`.

More generally the same conclusion holds for **any** favorable event on representative sets with probability at least $1/B$. In the next step we allow as favorable every $d$-set with at most $ad^3/(10000s)$ triples of its less frequent prescription.

## 3. Using the selected lists at their original lengths

Discard the minority prescriptions. Interpret the majority as color $b'$ by taking $b'=b$ for $F$ and the opposite color for $H$. Replace each remaining weight by $1$ on $b'$ and $2^{-s}$ on its opposite. This can only increase mass. The surviving product is $2^{-sZ'}$ where $Z'$ counts the errors relative to $b'$ among the retained crossing positions.

If at least $T/1000$ slots repeat an earlier vertex, the probability of that event is at most
$$
2^T(T/N)^{T/1000}\le2^{-U/2000}
$$
for large $T$, by exposing the slots in order. As weights are at most one, at least half the previous mass remains on the other samples. Each such sample has an injective subset of at least $M-T/1000$ slots. Discarding constraints outside this subset increases the product. Taking a union bound over at most $2^T$ choices and conditioning the chosen slots on being injective, we obtain a **fixed** set of at least $M-T/1000$ active slots with weighted mass at least $2^{-4\cdot10^{-6}U-1-T}$ under a uniform injection.

There are at most $2^{\binom T3}$ possible sets of errors among retained triples. For one such set $E$, the negative log probability of exactly that set, plus $s|E|$, is at most
$$
4\cdot10^{-6}U+1+T+\binom T3.
$$
Keep all retained crossing requirements except $E$. Their information cost is at most the negative log probability just used. Fill the unused tuple positions as inactive slots. Further omissions on the active slots come from two sources.

* Since the lists are balanced, the number of triples using a list twice is at most $T^2(\lceil M/d\rceil-1)/2\le T^3/(2d)$. Their price is at most $5U/16$.
* Since every list has size at most $2T/d$, all discarded minority prescriptions together cost at most $s(2T/d)^3ad^3/(10000s)=0.0008U$.

The inactivity cost is at most $(3\delta+0.001)U$. Consequently
$$
D_{b'}(s)\le
(4\cdot10^{-6}+5/16+0.0008+3\delta+0.001)U+1+T+\binom T3
<0.315U
$$
for large $T$. By monotonicity of $D$ and the [two-price comparison](Twins.md#3-paying-for-the-second-scale), at all $v\le s$ and for every pair of optimizers in this color,
$$
v h_{b',v}+2v h_{b',2v}
\le \tfrac25(U+1)+\tfrac35D_{b'}(s)<0.59U. \tag{2}
$$

## 4. Simultaneity and the obstruction

When $\delta_*(s)U\ge0.19T\log T$ and $T$ is sufficiently large, both size conditions in Section 1 hold. Indeed $T\ge a$ eventually, so
$$
T^4\ge U\ge10^6B\ge10^6\binom R4\ge (2R)^4.
$$
Here $4\le d\le R/2$. A violation of (1) in this case gives (2). When the logarithmic term is larger, [the simultaneous logarithmic argument](Pattern.md#4-selecting-a-single-color) gives a color with cost at most $0.44U$ throughout the earlier interval. If both colors violated (1), possibly at different prices and with different ties, apply the relevant conclusion to the larger of the two violating starts. This contradicts one of the violations.

There is a useful restriction even without the explicit Ramsey bound. Suppose $0<\eta\le10^{-6}$, $\eta U\ge1$ and some color exceeds $(3/5-\eta)U$ at $s$. In its first optimizer consider the two-coloring of the active **positions** by $F$ and $H$. If no color satisfies (2) throughout the earlier interval, then for **every** $d$ with $8s/(5a)\le d\le M$, $d\ge4$, fewer than a $10^6\eta$ fraction of $d$-subsets have minority count at most $ad^3/(10000s)$. Indeed a fraction at least that large gives a favorable copy with negative log mass at most $4\cdot10^{-6}U$ by Sections 1–2 with $\eta$ in place of $\delta$, without invoking Ramsey or $T\ge2R$. The proof of Section 3 then applies unchanged.

In particular, a uniform lower bound on that fraction for near-maximal optimizers would imply the desired fixed saving at the starts for which such $d$ exist. Sparsity alone leaves room for that fraction to be small. The obstruction refers to patterns on positions, which carry the extra optimizer conditions.

## 5. Why a degree bound alone does not give a uniform fraction

The property in Section 4 is substantially stronger than a bound on the omitted degrees. Here is an obstruction to obtaining a fixed favorable fraction from those degrees alone. This is an example of a **pattern on positions**. It need not arise as an optimum and is not a counterexample to a Ramsey bound.

Take a large square $D$, $s=2aD$ and $T$ a sufficiently large multiple of $\sqrt D$. Partition $T$ positions into $\sqrt D$ equal groups. Leave no omissions between groups. Inside a group omit every triple independently with probability $1-\eta$, where $\eta=(\log D)/D$. With positive probability the following hold simultaneously.

* Every omitted degree lies in $[(1-2\eta)A/s,A/s]$.
* For **every** $d\ge 8s/(5a)$ up to $T$, the fraction of $d$-sets with minority count at most $ad^3/(10000s)$ is at most $2^{-\Omega(D^2\log D)}$.

Indeed the maximum possible degree is $\binom{T/\sqrt D-1}2\le A/s$ and its ratio to $A/s$ tends to one for fixed $D$. For each position the actual degree has the binomial law with this number of trials and probability $1-\eta$. By Chebyshev's inequality the chance that a fixed position violates the lower bound is $O_D(T^{-2})$, so all degrees work with probability tending to one.

On any fixed $d$-set with $d\ge 16D/5$, let $C=\binom d3$ and $W$ count triples inside a group. Balancing the group loads minimizes $W$, so $W\ge(1-o_D(1))C/D$ uniformly in $d$. To see this, use $W\ge\sqrt D\binom{\lfloor d/\sqrt D\rfloor}3$ and $d/\sqrt D\to\infty$. The favorable threshold is $d^3/(20000D)\le C/(1000D)$.

If omissions are below threshold, at least $W/2$ of the potential omissions were deleted. This has probability at most $2^W\eta^{W/2}$. If required triples are below threshold, then $W\ge C-C/(1000D)$ and a binomial variable $X$ counting deleted omissions has to be below half its mean $\mu=\eta W$. This has probability at most $\exp(-\mu/8)$, for instance by applying Markov to $2^{-X}$ and using $\mathbb E2^{-X}\le\exp(-\mu/2)$. Both probabilities are at most $2^{-\Omega(d^3\log D/D)}$.

Average over each $d$-set, then sum these bounds over all $d\ge 16D/5$. The expected sum of favorable fractions is at most $2^{-\Omega(D^2\log D)}$, by a geometric bound. With probability at least half the sum is at most twice this expectation, as required. One may keep the original dyadic grid by taking $a=3\cdot2^j$ and $D$ a power of four.

Thus the selection step has to use additional information about optimizers to get a uniform positive fraction. In particular, the estimate from the number of favorable representative sets alone need not approach either of the [sufficient rates](Threshold.md).

## Reproduction

After compiling through [Erdos161Pattern.lean](Erdos161Pattern.lean), run

```sh
lake env lean -o Erdos161Weighted.olean Erdos161Weighted.lean
```

Both axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`.
