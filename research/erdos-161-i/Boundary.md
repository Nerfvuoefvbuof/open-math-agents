# Two neighboring sizes at the degree-78 threshold

This written argument gives a sharper equivalent test for the [triples endpoint](README.md#three-equivalent-statements). It also explains the remaining gap in the [two-color bound](Capacity.md).

## 1. What is ruled out and what remains

For odd positive integers $j$, set $w=78j$ and $K=2^w$. Consider the two consecutive multiples of 70 on opposite sides of $7K$,
$$
T_-=7(K-4),\qquad T_+=7(K+6).
$$
Indeed $K\equiv4\pmod{30}$ since $78j\equiv2\pmod4$ and powers of two modulo 30 repeat with period four from exponent one. In particular $210\mid T_-$. At either size $T$ take a fixed integer $a\ge2^{42}$ divisible by 78, $A=aT^2$, $N\ge2^A$, $s=(A-w)/78$. For large $j$ the prices $s,2s$ are positive integers and $2wT+2<s$. The sizes have different budgets and prices. This test uses integer prices and does not need $64\mid T$.

* **At $T_+$**, for every coloring at least one color has **no** first-price optimizer with omitted degree 78 at every position. This follows from [the simultaneous bound](Capacity.md#6-a-smaller-additive-loss). In particular, the [two-price inequality](Fourteen.md#1-the-test) is strict in that color for every optimizer choice.
* **At $T_-$**, if both colors attain degree 78 everywhere, fewer than $182(4+11)=2730$ positions in the two patterns combined lie outside complete 14-point components, by [the stability bound](Capacity.md#1-the-result). The [host estimate](Host.md) also gives two nearly monochromatic sets of opposite colors, each occupying asymptotically half the host.
* Ruling out simultaneous equality at $T_-$ for **some fixed** $a$ and all sufficiently large odd $j$ would prove $R_3(k,k)\le 2^{Ck^2}$ for some $C$. In fact, it is enough to rule out the case where both systems are **entirely** disjoint unions of complete 14-point components and the two-price bound is an equality in both colors. The hypothesis can be narrowed further to the explicit patterns below.

For the reverse implication, if the quadratic Ramsey bound holds, one color has full-pattern information at most $1+CT^3$ by the [incidence argument](Threshold.md#1-equivalent-assertions). For sufficiently large fixed $a$ this is less than $26sT$. Thus every first-price optimizer in that color has fewer than $26T$ omissions. This works at both sizes.

We prove the forward implication by constructing equality **conditional on failure of the quadratic Ramsey bound**. This is not an unconditional coloring with equality. Throughout the construction logarithms are base two.

## 2. A coloring under the failure hypothesis

Assume the quadratic Ramsey bound fails. Fix $a$, take an integer $B_0\ge a(2^{157}\cdot1000000)^2$, and choose arbitrarily large $k$ with a coloring on $n=2^{B_0 k^2}$ vertices having no monochromatic $k$-set. Take the first odd $j$ with $T=T_-\ge1000000k$. For all sufficiently large $k$, $T<2^{157}\cdot1000000k$ since consecutive sizes along odd indices have ratio tending to $2^{156}$. Hence $n\ge2^A$.

Write
$$
b=T/2,\quad M=13T/15,\quad P=Tb/7,\quad d=A-72s=6s+w,
\qquad n'=C_0 Pn\,2^{-d}
$$
where $C_0>4\cdot14!$ is a fixed integer. All tag counts below are integers since $210\mid T$. Also $n'$ is integral, $n'\le n$ for large $T$, and $n'\ge2^{72s}$.

Use two halves, each with two layers. Tags are disjoint sets of vertices.

| Layer in one half | Groups | Tags per group | Vertices per tag |
| --- | ---: | ---: | ---: |
| 0 | $T/14$ | $b$ | $n$ |
| 1 | $M/14$ | $14$ | $n'$ |

Thus the host has $N=Pn+2Mn'$ vertices, and
$$
N/n=P+o(1),\qquad N/n'=2^d/C_0+2M.
\tag{1}
$$

In each group of layer 1, label its 14 tags by $\mathbb Z/14$. Let $J$ consist of all translates of $\{0,1,i\}$ for $2\le i\le13$ and of $\{0,2,4\}$. There are eleven orbits from the first list, since only $i=2,13$ duplicate an orbit, and one more from the last triple. Each has size 14 and contributes degree three. So $J$ has degree 36. Each pair has at least two completions, since a triple containing a cyclically adjacent pair belongs to $J$. For a nonadjacent pair one can use either neighbor of its first point.

In the red half apply the following rules.

* Within one tag use the base coloring or its restriction to $n'$ vertices.
* A triple spanning both layers is blue.
* In layer 0 a triple on three distinct tags is blue exactly when they belong to one group. With exactly two tags it is **red** when the tags belong to one group and blue otherwise.
* In layer 1 a triple on three distinct tags is blue exactly when it is an edge of $J$ in one group. A triple on exactly two tags is blue.

Reverse the colors in the duplicate blue half. For triples spanning the two halves use the color opposite to the name of the half used twice. It suffices by symmetry to target red.

## 3. Locating the active entries

For a pattern on $m$ active positions with $h$ omissions and information $I$ its cost at price $u$ is $A(T-m)+uh+I$. At price $s$ use fourteen distinct tags in each group of layer 0 and omit all within-group triples. This costs $26sT+O(T\log T)$, since prescribing those tags in order costs at most $T\log(N/n)$. At $2s$ use every tag in layer 1 once and omit its copies of $J$. That costs at most
$$
A(T-M)+24sM+M\log(N/n')=AT-48sM+O(T).
$$
The two normalized comparison costs tend to $1/3$ and $7/15$, both below $12/25$. Thus every optimizer has $m>13T/25$ for large $T$.

Each position has omitted degree at most 78 at $s$ and 39 at $2s$. A wrong triple in any surviving assignment must be omitted. In any $v$ active positions the graph joining pairs in omissions has maximum degree at most 156. Greedy independent selection gives a red clique of size at least $v/157$. In particular any one tag holds at most $157k$ active entries.

In the blue half, layer 0 has at most $\max(b,314k+78)$ entries. If more than one group is occupied, pick two tags in different groups. Every entry outside those tags in that layer makes a wrong triple with the chosen pair. If a single group is occupied and a tag is repeated, its repeated pair gives a wrong triple with each entry outside that tag. Otherwise there are at most $b$ entries. In layer 1 of this half a red clique meets at most fourteen tags, since three distinct tags spanning groups give a wrong triple. Hence that layer has at most $157\cdot14k$ entries. Together the blue half holds fewer than $51T/100$ entries for large $T$, since $b=T/2$ and $k\le T/1000000$. More than $T/100$ entries therefore lie in the red half. A single entry in the blue half would make too many wrong triples with pairs from the red half, so none is present.

In the red half a pair from different layers would make a wrong triple with every other active entry. All active entries are therefore in one layer. Repeated tags in layer 1 leave at most 78 entries outside the tag, impossible. In layer 0 a repeated tag leaves at most 78 entries outside its group. Within the group, two distinct occupied tags leave at most 78 entries outside those two tags, so the group has at most $314k+78$ entries, also impossible. Thus every survivor uses distinct tags in one layer.

## 4. The two competing costs

For a given winner choose a layer providing at least half the survivor probability. Restricting to it changes the information cost by at most one bit. In layer 0 the information is nonnegative. In layer 1 the information for its contribution is at least $dm-O(T\log T)$, since there are at most $M^m$ assignments to tags, each of probability $(n')^m/(N)_m$. Here $(N)_m=N(N-1)\cdots(N-m+1)$, and (1) gives the estimate. In particular the effective reward for an occupied tag in layer 1 is $A-d=72s$ up to the indicated total error.

At $s$ the degree cap limits layer 0 to fourteen entries per group. The first deletion from fourteen raises the noninformation cost by $A-78s=w$. Every subsequent deletion from the same group adds at least $w+s$, because the degree drops below 78. Each extra omission beyond the mandatory within-group triples costs $s$. Since $s\gg T\log T$, a winning layer 0 has only groups of size 13 or 14 and no extra omissions.

For layer 1 at $s$, the full comparison including $dM$ in place of information has cost
$$
AT-60sM=26sT+wT.
$$
Removing even one tag raises this expression by at least $72s-36s=36s$. Each extra omission costs $s$. Thus a winning layer 1 would have to be full, with exactly its prescribed omissions.

At $2s$, layer 0 can use at most ten tags per group, since $\binom{10}2=45>39$. The score $Av-2s\binom v3$ increases through $v=10$. Its maximum per group after division by $14A$ tends to
$$
\frac{10-120/39}{14}=\frac{45}{91}<\frac{8}{15},
$$
where $8/15$ is the limiting normalized score $48sM/(AT)$ of the full layer 1 comparison. This excludes layer 0. In layer 1 the first deletion per group costs $72s-2s\cdot36=0$ in the estimate with $dm$ in place of information. The second costs at least $2s$ because every pair lies in an edge of $J$. Extra omissions cost $2s$ each. Thus only groups of size 13 or 14 with exactly their mandatory omissions remain possible.

In all these cases the chosen layer in fact accounts for **all** survivors. A winning layer 0 at $s$ uses at least $13T/14>M$ positions. A winning layer 1 at either price would have maximum omitted degree 36 and at least $13M/14>10T/14$ active positions. In layer 0 such a pattern could use at most ten per group since $\binom{10}2>36$.

## 5. Counting placements and breaking the tie

All remaining patterns have connected components given by the groups. This follows even after one deletion in $J$, since each surviving pair still has a completion. Put $q=T/14$. In layer 0 the full labeled pattern has
$$
q!\,(b)_{14}^{q}
$$
placements on tags. With $z$ groups short by one, its placement count is divided by $(b-13)^z$. Relative to the full comparison probability the probability ratio is therefore at most
$$
\left(\frac{N/n}{b-13}\right)^z.
$$
By (1),
$$
\frac{N/n}{b-13}=\frac T7+\frac{26}{7}+o(1)<\frac T7+4=K.
$$
Thus for $z>0$ the information saved is less than $wz$, so vacancies cannot win.

In layer 1 write $q'=M/14$ and let $u$ be the number of automorphisms of $J$. Its full placement count is $q'!\,u^{q'}$. Each group short by one has at most $14!$ identifications into its assigned group. Thus for $z>0$ the ratio to the full comparison probability is at most
$$
(14!N/n')^z<2^{dz}
$$
by (1). At price $2s$ the actual noninformation cost increases by $A-72s=d$ per missing tag. Again no vacancy can win.

It remains to choose the layer at price $s$. The two full probabilities are the placement counts above times $n^T/(N)_T$ and $(n')^M/(N)_M$, respectively. Indeed the same localization and degree arguments apply directly to these two patterns, since both use more than $13T/25$ positions and each excludes the other layer. Hence their information costs are
$$
I_0=\frac{13}{14}T\log T+O(T),\qquad
I_1=dM-\frac M{14}\log T+O(T).
$$
For the first equality use $\log(b)_{14}=14\log b+O(1/b)$ and $N/n\sim Tb/7$. For both, $\log q!=q\log q+O(q)$ and similarly for $q'$. The layer 1 cost minus the layer 0 cost at $s$ is
$$
wT-\frac{M+13T}{14}\log T+O(T)
=\frac1{105}T\log T+O(T)>0
$$
because $M=13T/15$ and $w=\log T+O(1)$. Thus layer 0 wins at $s$ and layer 1 wins at $2s$, including every tie among optimal patterns.

## 6. Equality and the unresolved step

Every mandatory omission is wrong in every survivor. In the [local tests](Local.md#1-what-the-tests-measure), adding an omitted constraint leaves zero survivors. Keeping the three tags gives at least $(n-T)^3$ replacements at $s$ and $(n'-T)^3$ at $2s$. Both relaxed counts are at most $N^3$. The ratios are at most $2^{O(\log T)}$ and $2^{3d+O(1)}$, respectively, below the stated thresholds at the corresponding prices. Consequently in both colors and for every optimizer,
$$
q_s=h_s=26T,\qquad q_{2s}=h_{2s}=12M=52T/5.
$$
Thus $5(sq_s+2sq_{2s})=234sT$. The second optimizer here has degree **36**, so the [induced degree-39 conclusion](Equality.md#2-equality-in-a-subset) cannot be inferred about that optimizer just from the joint equality.

This proves the conditional implication in Section 1. The same construction works at the [original sizes](Fourteen.md#1-the-test), which are also multiples of 210, with more slack in the vacancy estimate. It leaves open whether the base colorings required at the start of Section 2 exist. Passing from strictness at $T_+$ to strictness at $T_-$ is also unresolved. No monotonicity of that kind has been used.

## 7. Finite checks

[Lean](Erdos161Boundary.lean) verifies the symmetry, pair coverage and degree of $J$, the residue and two sizes, the vacancy estimate for $T\ge372$ when $N/n-P\le1$, and the cancellation giving the $1/105$ margin. For the last identity it uses $w$ as the logarithm in the placement terms. Replacing $w$ by $\log T$ there costs $O(T)$ since $w=\log T+O(1)$. The asymptotics and the optimization and coloring arguments above are written proofs.

After building `Erdos161Capacity.olean`, run

```sh
lake env lean -o Erdos161Boundary.olean Erdos161Boundary.lean
```

The eight axiom checks use at most `propext`, `Classical.choice` and `Quot.sound`.
