# Why the two-start threshold is 6/11

This is a written proof. It extends the [two-layer construction](Layers.md) to three layers and uses the same hypothetical base colorings. It gives a conditional sharpness statement for the [unconditional tradeoff](Separation.md), with no claim that the base colorings exist.

## 1. An equivalence

Fix a nondecreasing $f(k)\to\infty$ with $f(k)=o(k^2)$. Take $64\mid T$, $s=s(T)$ the largest $6\cdot2^i\le f(T)$, $A=aT^2$ and $N\ge2^A$. Write $q_w^{\min}$ for the minimum over colors and optimal patterns at price $w$, and put $Q_w^{\min}=w q_w^{\min}+2w q_{2w}^{\min}$.

The following are equivalent.

1. For some positive integers $B,C$, for every sufficiently large $k$, every coloring on $2^{Bk^2}$ vertices contains a $k$-set with at most $Ck^3/f(k)$ triples of its minority color.
2. For some integer $a\ge2^{42}$ and $\delta>0$, for all sufficiently large admissible $T$, all such $N$ and all colorings,
   $$
   \min(Q_s^{\min},Q_{2s}^{\min})\le (6/11-\delta)AT.
   $$
3. For some integer $a\ge2^{42}$ and $\delta>0$ with the same universal quantifiers, $Q_s^{\min}\le(3/5-\delta)AT$.

One may use $h$ throughout in place of $q$. The [previous theorem](Prefix.md#2-a-prescribed-scale-depending-on-the-tuple-size) proves the equivalence of 1 and 3. It also gives 1 implies 2, since after increasing $a$ a single color has cumulative dyadic cost through $2f(T)$ at most $AT/8$. This already covers the first pair. All constants are fixed before the coloring.

We prove the converse in a form that describes a whole segment of the line in the tradeoff. If 1 fails, for **every** fixed $a\ge2^{42}$ and $1/2<\theta<3/5$ the two ratios can be made arbitrarily close, simultaneously, to

$$
\left(\theta,\frac65(1-\theta)\right).
$$

Taking $\theta=6/11$ gives two equal coordinates and contradicts 2.

## 2. Three choices of layer

Assume 1 fails. Use [Sections 1 and 2 of the construction](Layers.md#1-the-host-coloring), including $T=3200k$, $g=A/s$, the base coloring on $n=2^{Bk^2}$ vertices, the tag count $D$ and the reversal of colors between halves. The constants $B,C$ there guarantee that $k$ entries in one tag would incur more than $gT/3$ wrong triples.

Write $t=1-\theta$ and $p=3-5t=5\theta-2$, so $2/5<t<1/2$, $1/2<p<1$. Fix $x<1$ sufficiently close to $1$ depending on $\theta$. Replace the two layers in each half by three, with

$$
(b_0,b_1,b_2)=(1,2t,8t/5),\qquad
(r_0,r_1,r_2)=x(p,t,2t/5).
$$

In each layer take $J_j=\lceil\sqrt{s/(2ar_j)}\rceil$ groups and $D$ tags per group, each tag of size $\lfloor n\,2^{-(1-b_j)A}\rfloor$. In the red half all triples meeting more than one layer are blue. Keep all other coloring rules unchanged. The host still has at least $2^A$ vertices. The halves are exchanged by a color-reversing bijection.

For price $\lambda s$, $\lambda=1,2,4$, and active fraction $y=M/T$, the comparison functions are

$$
F_{j,\lambda}(y)=b_j y-\lambda r_j y^3/3,\qquad 0\le y\le1.
$$

The balanced full assignment in layer $j$ gives score $W\ge F_{j,\lambda}(1)-o(1)$, where $W=M/T-(I+\lambda s h)/(AT)$ and $I$ is the information cost.

## 3. Checking the winners

For each $\lambda=2^j$ the unique largest value among the three functions occurs in layer $j$ at $y=1$.

* At price $s$ all three are increasing. At $x=1$ layer 0 ties layer 1 at the top, with layer 2 strictly lower. For $x<1$ the difference of the first two scores is $(1-2t)(1-x)>0$.
* At $2s$ the last two functions are increasing. At $x=1$ both reach $4t/3$. The maximum in layer 0 is $2/(3\sqrt{2p})<4t/3$, since $8t^2(3-5t)>1$ for $2/5<t<1/2$ by differentiation. Layer 1 beats layer 2 for $x<1$ by $2t(1-x)/5$.
* At $4s$, first take $x=1$. The maxima for layers 0 and 1 are their maxima at $2s$ divided by $\sqrt2$, by optimizing their cubics. The layer 2 value at $1$ is $4/5$ of $4t/3$, strictly larger.

All strict comparisons persist for $x$ sufficiently close to $1$ by continuity. In each winning layer $r_j<b_j/\lambda$, giving strict increase up to $1$.

## 4. Transferring the local count

Here are the changes to [Sections 3 through 6](Layers.md#3-why-a-surviving-tuple-uses-one-layer). The lowest winning score at $x=1$ is $16t/15>2/5$, so every optimizer has $M>2T/5$ for large $T$. The same degree bound gives $h\le gT/3$.

* Target red. If at least $T/4$ entries belong to the blue half, one blue layer contains at least $T/12$. Since $2T/32<T/12$, the same three-group count forces a group of size at least $T/32$. Its repeated-tag pairs give $\Omega(T^3/D)$ wrong triples, impossible. Now more than $3T/20$ entries are in the red half. A single blue entry violates the degree bound. If multiple red layers are occupied, the largest contains at least $M/3$, again giving a degree violation anywhere else.
* The cap of $T/8$ per group, the bound $o(\sqrt g)$ per tag and $O(\sqrt g)$ per group follow unchanged. In particular $M-2v$ is bounded below by a positive multiple of $T$ for every group load $v$. The lower bound (1) of [Section 4](Layers.md#4-the-winning-layer-and-the-number-of-omissions) applies. Its balanced-load estimate is uniform on $M>2T/5$ since $T/J_j\to\infty$.
* Take the smallest index $i$ used by a survivor. The information bound $I\ge(1-b_i)AM-O(T\log T)$ gives $W\le F_{i,\lambda}(y)+o(1)$. The strict comparisons force $i=j$, $M/T\to1$, $h=(r_j/3+o(1))gT$ and $I=(1-b_j)AM+o(AT)$. Later layers have conditional mass $o(1)$ by the fixed positive gap $b_j-b_{j+1}$ when $j<2$.
* In [Section 5](Layers.md#5-no-group-can-be-nearly-empty) the increment estimate uses only $r_j<b_j/\lambda$, proved above. Every group in a winning-layer survivor therefore has at least $T/(2J_j)$ entries. The moves, codegree count and two ratio tests in [Section 6](Layers.md#6-counting-local-obstructions) now give $q_{\lambda s}=(1-o(1))h_{\lambda s}$ uniformly over all optimizers.

Consequently the two normalized ratios equal

$$
\left(\frac{r_0+2r_1}{3},\frac{2r_1+4r_2}{3}\right)+o(1)
=x\left(\theta,\frac65(1-\theta)\right)+o(1).
$$

First choose $x$ close enough to $1$, then take $k$ sufficiently large along the base sequence. The same estimates apply independently to either color and to all ties at the shared price. This proves the equivalence.
