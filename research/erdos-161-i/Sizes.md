# A fixed budget at three nearby tuple sizes

**Unconditional partial result for Erdős 161(i).** Fix a positive integer $m$, put $T=20m$ and take $N\ge2T^2$. Choose the integer budget $A$ and a dyadic grid $s=u2^i$, $i\ge0$, in advance, with $19mA\ge10000$ and $u\ge1$.

For every coloring there is one size
$$
t\in\{0.90T,0.95T,T\}
$$
at which **both colors**, all grid starts and all choices of optimizers satisfy
$$
s q_s+2s q_{2s}\le s h_s+2s h_{2s}\le0.59At. \tag{1}
$$

The same $A$ is used at all three sizes. For example take $A=aT^2$ fixed in advance and $u=6$. Selecting a smaller size changes the ratio $A/t^2$. The choice of size may depend on the coloring. Section 3 gives a separate comparison when the ratio is kept fixed instead.

The [Lean proof](Erdos161Sizes.lean) checks (1) using a common ambient tuple with a cap on the number of active positions. Section 1 explains the equivalent omission-count formulation at ordinary tuple sizes. Section 3 is a written proof.

## 1. Comparing sizes with a common budget

For a fixed color and size $r$, use the [minimum cost](Bands.md#1-statement) $D_r(s)$, with $r$ in place of the tuple size there. Equivalently, take an ambient tuple of $T\ge r$ positions, allow $|S|\le r$ and minimize
$$
A(r-|S|)+I(F)+s h(S,F),\qquad I(F)=\log_2(1/p(F)).
$$
The law of any $j$ specified entries in a uniform injection is a uniform injection on those $j$ positions. Thus relabeling the active entries gives exactly the same feasible information costs and omission counts at either size. This correspondence also takes optima to optima in both directions. The local replacement tests can use different numbers of free positions. The omission bound implies the stated bound for local averages in either formulation by $q_s\le h_s$.

Put $x=s h_s$, $y=s h_{2s}$, $P=x+2y$, $e=D_r(s)-x$ and $U=Ar+1$. By projection and the comparison between prices,
$$
3x+e\le U,\quad x+5y+e\le U,\quad
5P\le2(U-e)+3x\le3(U-e).
$$
Moreover $D_r(2s)\ge e+x+y\ge(4P-U)/3$. A violation $P>0.59Ar$ therefore gives
$$
x>\frac{19}{60}Ar-\frac23,\qquad
e<\frac1{60}Ar+1,\qquad
D_r(2s)>\frac{34}{75}Ar-\frac13. \tag{2}
$$

In Lean, `Size161.Opt` expresses the cap. `Size161.bits` uses the integer $w$ equal to the floor of the base-two logarithm of $2^{A|S|}|X|/(N-T+1)^T$, with $X$ the set of surviving ambient injections. The common denominator lets the proof compare integer bounds without rounding loss at each price. The corresponding nonnegative cost $Ar+1-w$ bounds $e$ from above.

## 2. Two sizes cannot both fail

Let $0.90r\le l\le0.95r$, $Ar\ge10000$ and $\alpha=l/r$. Suppose the **same color** violates (1) at starts $s$ for $r$ and $v$ for $l$. These starts may differ. In addition to (2), we have $z=v h_{l,v}>(19/60)Al-2/3$.

**If $v\le s$**, restrict the first optimum at size $r$ to $l$ positions. One can retain at most $\alpha^3 h_{r,s}$ omissions. For a uniform restriction the survival probability of any triple is at most $\alpha^3$. Equivalently, repeatedly remove a position of maximum omitted degree, as in `Size161.shrink`. With $j$ positions remaining this leaves at most a fraction $1-3/j\le(1-1/j)^3$ of the omissions for $j\ge3$. There are no omissions when $j<3$. The inactivity cost and information cost do not increase. Hence

$$
z\le D_l(v)\le e+\alpha^3 x
\le \frac{\alpha^3}{3}(Ar+1)
  +\left(1-\frac{\alpha^3}3\right)(Ar/60+1).
$$

The right-hand side is strictly below $(19/60)Al-2/3$. Indeed use $\alpha^3\le(19/20)^2\alpha$ and $\alpha\ge9/10$. The coefficient difference is at least
$$
\frac9{10}\left(\frac{19}{60}-\frac{59}{180}\left(\frac{19}{20}\right)^2\right)-\frac1{60}>\frac1{500},
$$
which absorbs $1+2/3$ since $Ar\ge10000$.

**If $v\ge2s$**, pad the smaller optimum with inactive positions. By projection at $v$,
$$
D_r(2s)\le A(r-l)+D_l(v)\le Ar+1-2z.
$$
Using $l\ge0.90r$ this contradicts the last lower bound in (2).

The two cases exhaust starts on a common dyadic grid. The Lean theorems are `Size161.separated_sizes` and `two_sizes`. All three pairwise ratios of the proposed sizes lie in the stated range. A color can exclude at most one size, so two colors leave at least one size. This proves (1), formalized in `three_sizes` and `all_pairs`.

## 3. Keeping the coefficient fixed instead

Fix $a\ge1$ and the same host coloring with $N\ge 2T^2$, and now set the budget at size $r$ to $A_r=ar^2$. For all sufficiently large $T$, for each color **one single dyadic start** accounts for every possible violation of the $0.59$ bound throughout
$$
0.65T\le r\le T.
$$
There may be no violations. This conclusion does not permit an independent change of the host coloring for each size.

Suppose that $l\le r$ are in the interval, with violating starts $v$ at $l$ and $s$ at $r$ in the same color. Put $\alpha=l/r$, $W=ar^3$, $B=al^2$, $A=ar^2$, so that $Bl=\alpha^3 W$. Use (2) at the respective sizes. If $v\le s/2$, the same restriction argument gives
$$
\frac{19}{60}Bl-\frac23 < z
\le e+\alpha^3 x/2
\le W/60+1+\alpha^3(W+1)/6.
$$
This is impossible for large $T$ since $1/(60\cdot0.65^3)+1/6<19/60$.

For $v\ge2s$, let the smaller first optimizer have $j$ active positions, information cost $I$ and $w=Bj-I+1$. Write $P_l$ for its pair cost in omissions. By projection at $v$ and comparison with $2v$,
$$
3z\le w,\qquad 5P_l\le2w+3z,\qquad
w\ge5P_l/3.
$$
Use that optimizer at size $r$ and price $2s$, leaving other positions inactive. Since $Bj\ge w-1$ and $z\le w/3$,
$$
\begin{aligned}
W-D_r(2s)&\ge Aj-I-z\\
&\ge \alpha^{-2}(w-1)-z\\
&\ge (\alpha^{-2}-1/3)(5P_l/3)-\alpha^{-2}.
\end{aligned}
$$
As $P_l>0.59\alpha^3W$, the coefficient of $W$ in the last lower bound is at least
$$
\frac{5\cdot0.59}3(0.65-0.65^3/3)>0.549.
$$
But (2) gives $W-D_r(2s)<(41/75)W+1/3$, a contradiction. Thus $v=s$. Applying this to any pair of violations proves the claim, including the case of equal sizes.

This still allows a common exceptional start. At the prescribed size the [scale-dependent estimate](Pattern.md) gives a saving at every start. Whether it can be made uniform in the scale remains open.

## Reproduction

Compile the imports through [Erdos161Separation.lean](Erdos161Separation.lean), then run

```sh
lake env lean -o Erdos161Sizes.olean Erdos161Sizes.lean
```

The eight axiom checks report only `propext`, `Classical.choice` and `Quot.sound`.
