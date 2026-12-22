# A sharper bound when the price is large

Fix a color and any optimal patterns at the integer prices $s,2s$. Use $T$ positions, $N\ge 2T^2$ vertices, an integer budget $A$, and the [usual definitions](Bands.md#1-statement)
$$
P=s h_s+2s h_{2s},\qquad Q=s q_s+2s q_{2s}.
$$
Here $P$ counts omitted triples with their prices and $Q\le P$ counts the expected local obstructions with the same prices. Write $A=gs+w$ with $0\le w<s$. All logarithms are to base two.

**High-price bound.** Suppose $T,g\ge1$ and $L$ is a nonnegative integer with
$$
2gT\le2^s,\qquad 32(g+2)2^L\le T,\qquad 6LT+6<s.
$$
Then, separately for both colors and for every choice among ties,
$$
Q\le P\le\frac35(A-L)T. \tag{1}
$$

For instance, for fixed $a>0$, integer $A=aT^2$ and $s=\Theta(T^2)$ with $s\le A$, this gives
$$
Q\le\frac35AT-\frac35T\log T+O(T).
$$
Take $L=\lfloor\log(T/(32(g+2)))\rfloor$. The conclusion also applies with growing $g$ when the three displayed hypotheses hold. For $T^{1+\epsilon}\le s\le aT^2$ at fixed $0<\epsilon<1$, it saves at least $(3\epsilon/5)T\log T-O_a(T)$. These are written consequences of (1).

The [Lean proof](Erdos161Rounding.lean) verifies the finite inequalities below. The [conditional construction](Threshold.md) attains the leading constant $3/5$ in the logarithmic saving for infinitely many fixed values of $g=\lfloor A/s\rfloor$, with $A/s$ approaching $g$ from above, if the quadratic Ramsey bound fails. The normalized saving in (1) vanishes.

## 1. Two different rounding steps

The degree bound at $s$ gives an integer degree of at most $g$, so
$$
3h_s\le gT.
$$
As in [the previous comparison](Twins.md#3-paying-for-the-second-scale), optimality at the first price and projection at the second give $s h_s+5s h_{2s}\le AT+1$. Taking twice this inequality plus the degree bound multiplied by $s$ gives
$$
5P+wT\le3AT+2. \tag{2}
$$
These are `Round161.rounded_degree` and `offset`.

Now $5P$ and $3gsT$ are both multiples of $s$. By (2) the former exceeds the latter by at most $2wT+2$. Thus
$$
2wT+2<s\quad\Longrightarrow\quad
5P\le3gsT=3(A-w)T. \tag{3}
$$
This is `Round161.lattice`. The divisibility argument is applied to $P$ because the averages in $Q$ need not be integers.

## 2. Covering all remainders

* For $w\le L$ the [replacement count](Twins.md#1-the-bound) gives $20gP+3AT\le12gAT+8g$. Our size condition gives $4LT+3\le sT$, hence $12gLT+8g\le3AT$. This proves (1).
* For $w>L$ and $2wT+2<s$, (3) gives (1).
* Otherwise $2wT+2\ge s>6LT+6$, so $wT>3LT+2$. Use (2).

These last deductions are `Round161.high` and `high_q`. After compiling the dependencies through [Erdos161Separation.lean](Erdos161Separation.lean), run

```sh
lake env lean -o Erdos161Rounding.olean Erdos161Rounding.lean
```

The five axiom checks report only `propext`, `Classical.choice` and `Quot.sound`.
