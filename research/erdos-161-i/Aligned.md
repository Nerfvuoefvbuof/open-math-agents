# Two consecutive intermediate scales at nearby tuple sizes

**Conditional result for Erdős 161(i).** The fixed saving [near exact divisibility](Twins.md) need not extend to tuple sizes a bounded distance away if the quadratic Ramsey conjecture fails. The construction below also yields a test on one prescribed pair of dyadic scales at each of a sequence of sizes. This is a written argument. It does not establish the existence of the required base colorings.

## 1. A test on the original grid

Take an integer $p\ge42$ and put $a=1260\cdot 2^p$. For $j\ge6$ let

$$
T_0=2^j,\qquad s=6\cdot 2^{p+2j},\qquad
T=3520\left\lceil\frac{T_0+64}{3520}\right\rceil,\qquad A=aT^2.
$$

Both $T_0,T$ are multiples of $64$ and $64\le T-T_0\le3520$. Both $s,2s$ lie in the middle interval with $L=2$ and interval parameter $1$ for large $j$ at either size. At the smaller size $aT_0^2=210s$ exactly, so [the fixed saving](Twins.md#1-the-bound) applies with $g=210$. At the larger size

$$
w=A-210s=a(T-T_0)(T+T_0)=\Theta_a(T).
$$

**Criterion.** No jump at zero is equivalent to the following assertion.

> For some $p\ge42$, for all sufficiently large $j$, every $N\ge2^A$ and every coloring, there is a color and a pair of optimizers at size $T$ satisfying
> $$
> s q_s+2s q_{2s}<126sT.
> $$

One may replace the two averages $q$ by the omission counts $h$. The target is exactly $\frac35(A-w)T$. A strict inequality suffices. In particular this asks for a saving of order $T^2$ from $3AT/5$ on these prescribed pairs. The [general entropy argument](Saving.md) gives a saving of order $T\log T$.

If there is no jump, choose $C$ with $R_3(T,T)\le2^{CT^2}$ and $a$ of the indicated form with $a\ge10(C+1)$. The [incidence bound](README.md#three-equivalent-statements) gives one color with a full pattern of logarithmic cost at most $1+CT^3$. Therefore $s h_s+2s h_{2s}\le2(1+CT^3)<126sT$ for large $j$.

For the other direction assume a jump. We will get equality at $T$ for **every** optimizer in both colors, for arbitrarily large $j$ and each indicated $p$. The same coloring, host and scales at $T_0$ satisfy the fixed saving in both colors.

## 2. Two layers with exactly matching degrees

Use the two-layer form of the [conditional construction](Saturation.md#2-parameters-and-the-coloring), with fixed group sizes. Set $C_0=200000$. Failure of the quadratic bound gives arbitrarily large $k$ with a coloring of $n=2^{B k^2}$ vertices with no monochromatic $k$-set, where $B=16a C_0^2$. Take $T_0$ to be the smallest power of two at least $C_0 k$. Then $C_0k\le T\le3C_0k$ for large $k$ and $n\ge2^A$.

In the red half form two layers as follows.

| Layer | Number of tags | Tags per group | Degree within a full group |
|---|---:|---:|---:|
| First | $T$ | $22$ | $\binom{21}2=210$ |
| Second | $4T/5$ | $16$ | $\binom{15}2=105$ |

The divisibility of $T$ makes both partitions possible. Each tag gets a copy of the base coloring on $n$ vertices. A triple meeting multiple tags in the red half is red exactly when it meets three distinct tags in the same layer and these tags are not all in the same group. Reverse the colors in a duplicate half. Mixed triples have color opposite the name of the half used twice. Thus $N=(18T/5)n$ and swapping halves reverses colors.

The proof works whenever $s=\Theta(T^2)$ and $10\log_2 T\le w=A-210s=o(s)$. All logarithms below have base two. For a full layer one may assign one position to each tag, requiring all active triples except the within-group triples. Prescribing the tags in one fixed order costs at most $T\log(4T)$ bits. At scale $s$ the first layer's cost before this logarithmic term is $70sT$. At $2s$ the second layer's corresponding cost is $(98s+w/5)T$. Both complete costs are less than $AT/2$ for large $T$. Thus any optimizer at either scale uses more than $T/2$ active entries.

## 3. Locating every survivor

Target red. At either scale every active position has omitted degree at most $210$. In every satisfying tuple all wrong triples among the active entries are omitted. Any subset of $v$ active entries therefore contains a red clique of size at least $v/421$, by greedily avoiding positions that occur together in an omission.

A red clique inside the blue half uses at most $22+16$ tags, since within either layer it can use at most two tags or only tags from one group. Each tag contributes fewer than $k$ entries. Thus fewer than $421\cdot38k<T/4$ active entries lie in the blue half. Even one there would form a wrong triple with every pair in the red half, exceeding its degree bound. So all are in the red half. A pair in different layers would give a wrong triple with every other active entry. A repeated tag would leave at most $210$ active entries outside that tag, giving a red $k$-clique inside by the greedy bound. Thus active tags are distinct and in one layer.

For scale $2s$ the sharper cap is $105$. If $v$ tags are used within a group, each has at least $\binom{v-1}2$ omissions there, so $v\le16$. The first layer can then use at most $16$ tags per group. At a price $\lambda\in\{s,2s\}$, adding the next tag to $v$ already present reduces the cost without the logarithmic term by $A-\lambda\binom v2$ if only the mandatory omissions are used. This is positive up to the allowed capacities.

At $s$, even filling the second layer gives cost at least $(70s+w/5)T$, larger than the first layer's comparison cost since $w\ge10\log T$. At $2s$, even using $16$ of each $22$ tags from the first layer costs at least

$$
\left(6A+2s\binom{16}3\right)T/22
=(2380s+6w)T/22,
$$

larger than the second layer's comparison cost. This forces the first layer at $s$ and the second at $2s$ for every survivor.

## 4. Counting tag placements exactly

In the chosen layer write $M$ for its full tag count, $r$ for the group size, $q=M/r$ and $\lambda$ for its scale. Deleting the first tag from any full group costs exactly $A-\lambda\binom{r-1}2=w$ before logarithmic costs. Deleting a second tag in the same group costs at least $w+20s$. Each extra omission costs at least $s$. Because $s\gg T\log T$, comparison with the prescribed full pattern rules out both a second deletion in any group and any extra omission.

Thus if $z$ tags are missing, the active pattern omits exactly the within-block triples in $q$ blocks, each of size $r$ or $r-1$. All blocks have at least three positions. The omitted triples determine the blocks as their connected components. Every survivor must use precisely this partition into groups, by the preceding constraints. Conversely every bijection of the blocks with the groups and every injection of each block into its group's tags works. Both possible block sizes admit $r!$ injections. Inactive entries are unrestricted outside the used vertices. The probability of the pattern is therefore

$$
p_z=\frac{q!(r!)^q n^{M-z}}{(N)_{M-z}},\qquad
\frac{p_z}{p_0}\le (N/n)^z < (4T)^z.
$$

The gain in logarithmic cost is at most $z\log(4T)$, strictly less than $zw$ for $z>0$. This proves full occupancy in both optimizers.

Every omission is wrong for every survivor. In the [local tests](Local.md#1-what-the-tests-measure) the count after adding the triple is zero. Keeping its three tags fixed gives at least $(n-T)^3$ replacements satisfying the other constraints, while each relaxed count is at most $N^3$. Their ratios are $O(T^3)$, below both test thresholds for large $T$. Therefore every omission contributes to the local average. By symmetry this holds in both colors, and

$$
q_s=h_s=70T,\quad q_{2s}=h_{2s}=28T,\quad
s q_s+2s q_{2s}=126sT.
$$

This proves the converse.

## 5. Allowing all integer scales

For comparison, keep $A=aT^2$ and the same sizes but allow the first scale to be the integer

$$
s=\left\lfloor\frac{A-10\log T}{210}\right\rfloor.
$$

Then $10\log T\le w<10\log T+210$. The construction still works, so **conditional on a jump**, the saving from $3AT/5$ is only $O(T\log T)$ along this sequence. Thus the [uniform entropy bound](Saving.md) would have the right order for arbitrary integer scales. This rounding need not preserve the original dyadic grid. The preceding dyadic construction gives $O(T^2)$ there.
