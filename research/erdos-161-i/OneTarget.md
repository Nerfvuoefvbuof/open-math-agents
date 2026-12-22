# A single destination for every crossing error

An exact version of [concentration of the crossing triples](Sparse.md#8-near-equality-concentrates-the-completions-of-a-pair) leads to two off-diagonal Ramsey questions. Write $R_3(m,t)$ for the least size forcing a red $m$-clique or a blue $t$-clique in every coloring of triples.

* **Conditional example.** If there is no constant $C$ with $R_3(4,t)\le 2^{Ct^2}$ for all sufficiently large $t$, then both colors can attain two-price equality with exact concentration. A single directed cycle through all the parts on each side suffices.
* **Partial converse.** If $R_3(19,t)\le 2^{Ct^2}$ for all sufficiently large $t$, then for sufficiently large fixed budget coefficient $a$ the sparse exact template with the part sizes and crossing bound of Section 6 is incompatible with simultaneous first-price costs of at least $26sT$. The proof gives an unconditional restriction on the frequency of red 19-cliques in its parts.

With the additional second-price count, the [small-clique test](Cliques.md) gives a sufficient hypothesis with 16 in place of 19, or 15 for a single directed cycle.

Neither Ramsey hypothesis is assumed in the other implication. In particular the construction gives no unconditional example, and the two implications leave a gap between 4 and 19.

## 1. The exact template

Use the [smaller test](Boundary.md#1-what-is-ruled-out-and-what-remains). For odd positive $j$ put
$$
w=78j,\qquad K=2^w,\qquad T=7(K-4),\qquad q=T/14.
$$
Take a fixed integer $a\ge 2^{42}$ divisible by 78, $A=aT^2$, $s=(A-w)/78$ and $N\ge 2^A$. All logarithms are base two. At price $p$ the [cost](Bands.md#1-statement) of a pattern on $z$ active positions with $h$ omitted triples is
$$
A(T-z)+ph+I,
$$
where $I$ is minus the logarithm of the probability that a uniform injection satisfies all required triples of the target color.

Let $Z$ be the disjoint union of $q$ parts $B_i$ in the host. Assign each part a successor $B_{\sigma(i)}$ different from itself and a graph $G_i$ on its vertices. In the **red template** the blue triples contained in $Z$ and meeting more than one part are exactly
$$
\{x,y,z\},\qquad xy\in E(G_i),\qquad z\in B_{\sigma(i)}.
\tag{1}
$$
Thus every edge of $G_i$ has the **whole** successor as its set of outside blue completions in $Z$. All triples meeting three parts are red. There is no condition on triples inside one part. Interchange colors for the blue template.

The construction realizes (1) on disjoint red and blue regions of size $(1/2-o(1))N$ each with equal parts in each region. For every fixed admissible $a$ it gives arbitrarily large test sizes $T$ under the first hypothesis. In both colors **every optimizer** has the [two-price counts](Boundary.md#6-equality-and-the-unresolved-step)
$$
q_s=h_s=26T,\qquad q_{2s}=h_{2s}=52T/5.
$$
At the first price the omitted system consists of $q$ disjoint complete triple systems on fourteen positions each. In each region the minority density is $(196+o(1))/T^2$ and the fraction of all triples that are crossing minority triples is $(2205/2+o(1))/T^3$.

## 2. Construction without additional crossings

Use [the parameter choice in Batches](Batches.md#2-parameters) with $m(t)=4$. In brief, let $F$ tend to infinity through integers. For each $F$ choose an integer $B_0\ge a(2^{157}F)^2$ and then an arbitrarily large $t$ with a coloring of $n=2^{B_0t^2}$ vertices containing neither a red four-set nor a blue $t$-set. Take the first odd $j$ with $T\ge Ft$. Consecutive $T$ along these odd indices have ratio tending to $2^{156}$, so $T<2^{157}Ft$ for large $t$, $t=o(T)$ and $n\ge 2^A$.

Each half of the host has two layers. In the main layer use $q$ groups with
$$
b=\lfloor (8/15)T-5000t\rfloor
$$
tags per group and $n$ vertices per tag. In particular $b\ge T/2$ eventually. There are **no subtags**. Set
$$
P=Tb/7,\qquad M=13T/15,\qquad d=A-72s,\qquad
n'=C_0 Pn\,2^{-d},\qquad N=Pn+2Mn',
$$
where $C_0>4\cdot14!$ is a fixed integer. As in [Boundary](Boundary.md#2-a-coloring-under-the-failure-hypothesis), the rare layer in each half has $M/14$ groups of fourteen tags, each tag of size $n'$. Here $210\mid T$, $2^{72s}\le n'\le n$ and $n'$ is integral for large $T$. Also $N/n=P+o(1)$ and $N/n'=2^d/C_0+2M$.

In the red half use the base coloring within each tag, restricted to $n'$ vertices for rare tags. Retain the [rare layer of Boundary](Boundary.md#2-a-coloring-under-the-failure-hypothesis) with its degree-36 system $J$ on each group of fourteen. Triples meeting both layers are blue. In the main layer arrange the groups in a directed cycle. Within each group orient the pairs of tags by **any tournament**.

* Three distinct tags in one group give blue.
* Two vertices in tag $i$ and one in a different tag $j$ of the same group give blue exactly if $i\to j$.
* Triples across groups give red except when two entries share a tag and the third lies in the successor group. Exactly these exceptions give blue.

Reverse colors in the second half. A triple crossing halves has the color opposite to the name of the half used twice. The main layer of each half now has (1) in its own color, with $G_i$ the union of the complete graphs on its tags. The proof also works for any permutation of the groups without fixed points.

## 3. Locating the survivors

Target red by symmetry. At the two prices the full main and full rare comparisons of [Batches, Section 4](Batches.md#4-localizing-a-winner) still cost at most
$$
26sT+O(T\log T),\qquad AT-48sM+O(T)
$$
respectively. They use one entry per prescribed tag, so no new constraint affects them. Since $A=78s+w$, every optimizer has $z\ge (8/15)T-o(1)$ active positions. Deleting one position bounds its omitted degree by $D=78$ at $s$ or $D=39$ at $2s$. In any survivor every wrong triple is omitted. The graph joining pairs in omissions has maximum degree at most 156, so any $v$ positions contain a red clique of size at least $v/157$. A tag therefore contains at most $157\cdot4$ entries in the red half and $157t$ in the blue half.

In the blue half, two occupied main groups give at most $314t+78$ main entries. Indeed a fixed pair from different groups makes a wrong triple with every entry outside their two tags. If just one group is occupied, consider the tournament on tags of size at least two in this placement. Every out-neighbor contributes a wrong triple through a fixed vertex of the source tag, using a pair in the neighbor. Thus the maximum outdegree is at most 78 and the tournament has at most 157 vertices. At most one tag has size at least fourteen, since the pairs of a tag that large give at least $\binom{14}2>78$ wrong triples through a single entry of any in-neighbor. Hence the main layer has at most $b+157\cdot12+157t$ entries in this case.

A red clique in the blue rare layer meets at most fourteen tags, giving at most $157\cdot14t$ active entries in that layer by the same independent selection. Our choice of $b$ leaves a number of red-half entries tending to infinity. A single blue-half entry would form too many wrong triples with pairs of them. All entries therefore lie in the red half, in a single layer since any mixed-layer pair there makes a wrong triple with every other entry. A repeated rare tag would leave at most 78 entries outside itself, also impossible. The remaining issue is repetition in the main layer.

## 4. A finite charge bound for arbitrary tournaments

Write $H(v)=\binom v3$ and $C(v)=\binom v2$. For a group with $v$ entries and $u$ entries in its successor let $h_*$ count its internal wrong triples plus its wrong triples with two entries in this group and one in the successor. Within the main layer these charges count each wrong triple once. An occupied tag of size $r$ has at least
$$
\lambda(r)=\left\lfloor 3H(r)/10\right\rfloor
$$
internal blue triples. Indeed every five-set contains at least three blue triples, since all five of its four-sets need a blue triple and one triple covers only two of them. Averaging over five-sets gives the bound for $r\ge5$. For $r=4$ it requires one blue triple and for smaller $r$ it requires none.

Choose a largest tag, of size $r$. A remaining tag of size $y$ gives either $C(r)y$ or $r C(y)$ blue triples meeting just those two tags, according to the tournament. Both counts are at least $r C(y)$ since $r\ge y$. Additionally, one vertex of the largest tag with two vertices from distinct remaining tags always gives blue. Summing gives at least $r C(v-r)$ blue triples between the largest tag and the rest. Its pairs also give $u C(r)$ blue triples in the successor direction. Thus $h_*\ge F_u(v)$ by induction, with
$$
F_u(0)=0,\qquad
F_u(v)=\min_{1\le r\le v}
\left[\lambda(r)+u C(r)+r C(v-r)+F_u(v-r)\right].
\tag{2}
$$
The actual largest tag is one candidate in this minimum. Allowing the remaining sizes in the recurrence to exceed $r$ only weakens the lower bound.

For the two prices put
$$
(D,B,U)=(78,14,728)\quad\text{or}\quad(39,10,270),\qquad
f(v)=Dv-H(v),\qquad P_*(v)=f(\min(v,B)).
$$
Here $U=f(B)$ is the maximum of $f$ on the nonnegative integers, since $f(v+1)-f(v)=D-C(v)$. We claim
$$
Dv-h_*\ \le\ U+P_*(v)-P_*(u).
\tag{3}
$$

First, $F_0(28)=751>78\cdot28/3$ and $F_0(21)=298>39\cdot21/3$. An arbitrary subset of 28 or 21 entries within one group would already have too many internal wrong triples for its degree cap. It therefore suffices to take $v\le27$ or $v\le20$, respectively. We can cap $u$ at 13 or 10, respectively, because $P_*$ is constant above that point and the charge can only increase with $u$ for fixed entries in the group.

* For $v=0$ the left side is zero. Equality holds exactly when $P_*(u)=U$. This local equality is possible, so empty groups must be considered in the cycle argument.
* In the rectangle $v\le B,\ u\ge B-1$ let $r_i$ be the tag sizes. At most $\sum_i [H(r_i)+C(r_i)(v-r_i)]$ internal triples can be red since three distinct tags give blue. Using $H(r_i)=C(r_i)(r_i-2)/3$ gives
$$
h_*\ge H(v)+(u-v+2)\sum_i C(r_i).
$$
Here $u-v+2\ge1$. This proves (3), strictly for any repetition. With distinct tags equality requires $P_*(u)=U$.
* For positive $v$ outside that rectangle the [integer certificate](check_one_target.py) evaluates (2). The minimum of $U+P_*(v)-P_*(u)-Dv+F_u(v)$ over these $v$ for each successive $u$ starting at zero is given below.

| $D$ | $u$ | Minimum margins in order |
| --- | --- | --- |
| 78 | $0,\ldots,13$ | 19, 161, 239, 273, 274, 256, 224, 184, 143, 101, 64, 34, 12, 13 |
| 39 | $0,\ldots,10$ | 15, 80, 106, 107, 94, 74, 52, 31, 14, 9, 6 |

Thus (3) holds with equality only when $v\le B$, all entries are in distinct tags and $P_*(u)=U$. Sum around the cycle. The potentials cancel and extra omissions can only lower the score, so
$$
Dz-h\le Uq.
\tag{4}
$$
In case of equality each group must have potential $U$ by equality in (3) at its predecessor. This rules out empty groups. At $D=78$ every group then has thirteen or fourteen distinct tags, and at $D=39$ every group has ten distinct tags. In either case all and only the within-group triples are omitted.

Run the certificate from this directory using `python check_one_target.py`. It checks the cutoffs, the potential maxima, the empty and rectangle arithmetic, and all the displayed margins with integers. The [Lean certificate](Erdos161OneTarget.lean) checks the lower table separately. It verifies the initial zero, the inequality against every possible term in (2), both cutoffs, and strictness outside the rectangle for positive loads. These inequalities suffice by induction without needing to prove that a minimizing term realizes every table entry. The combinatorial and asymptotic arguments are written proofs.

## 5. Optimizers and densities

Equation (4) and its equality conditions supply precisely the main-layer estimate in [Batches, Section 6](Batches.md#6-winning-patterns-and-densities), with $n_0=n$. Here is how the two costs and the placement counts apply.

For an optimizer take a layer contributing at least half its survivor probability. Using just that contribution increases information by at most one bit. In the main layer the score before information is $p(Dz-h)+wz$. At price $s$, strict loss in (4) costs at least $s$ against the full main comparison because $z\le T$. This exceeds its $O(T\log T)$ information cost. At $2s$ the main score divided by $AT$ is at most
$$
\frac{2s\cdot270q+wT}{AT}=\frac{45}{91}+o(1)<\frac8{15},
$$
so the rare comparison wins against it.

The rare-layer calculation of [Boundary, Section 4](Boundary.md#4-the-two-competing-costs) is unchanged. Information there is at least $dz-O(T\log T)$ by counting injections into distinct tags. The effective reward per occupied tag is $A-d=72s$. Because $J$ has degree 36 and each pair has a completion, deletion costs at least $36s$ at the first price, and at the second price any second deletion from one group costs at least $2s$. Thus only the full rare comparison can compete at $s$, and at $2s$ at most one tag per group can be absent. No extra omission can compete.

Each remaining pattern uses just its indicated layer in **every** survivor. The main ones use at least $13T/14>M$ active positions. A rare candidate with $y\le M/14$ vacancies has maximum omitted degree at most 36 and satisfies
$$
39z-h=39(M-y)-(12M-36y)=27M-3y>270q.
$$
Even at price $s$, this precludes a main placement by (4) with $D=39$, since that bound requires only the degree cap. The same localization applies to both full comparison patterns directly.

The [placement calculation](Boundary.md#5-counting-placements-and-breaking-the-tie) now applies. The full main pattern has $q!(b)_{14}^q$ assignments to tags, where $(b)_r=b(b-1)\cdots(b-r+1)$. With $y>0$ vacancies the probability ratio to the full main pattern is at most
$$
\left(\frac{N/n}{b-13}\right)^y
\le \left(\frac T7+\frac{26}7+o(1)\right)^y<K^y
$$
since $b\ge T/2$. This saves less than $wy$ information. For the rare pattern the ratio is at most $(14!N/n')^y<2^{dy}$, which cannot repay $dy$ at the second price. The two full information costs are
$$
I_0=\frac{13}{14}T\log T+O(T),\qquad
I_1=dM-\frac{M}{14}\log T+O(T).
$$
At $s$ the full rare cost exceeds the full main cost by $(T/105)\log T+O(T)$. Thus the main pattern wins at $s$ and the rare pattern at $2s$. Every omitted triple is wrong throughout the corresponding survivor family, and preserving the three tags permits at least $(n-T)^3$ or $(n'-T)^3$ replacements. The [local tests](Boundary.md#6-equality-and-the-unresolved-step) therefore give the same counts claimed in Section 1.

Finally let $Z$ be the main layer of either half. For three independent uniform draws, the probability of three distinct tags in one group is $q^{-2}(1-1/b)(1-2/b)$. Other within-group triples contribute at most $O(q^{-2}/b)$. The probability of a repeated-tag pair with its third entry in the successor is exactly $3/(q^2b)$. Conditioning on distinct vertices changes these probabilities by $O(1/|Z|)$. This gives the two claimed densities using $b/T\to8/15$. The same template and leading coefficients hold on the [fiber intersections](Batches.md#6-winning-patterns-and-densities) since each full placement leaves precisely the $b-14$ unused tags in each group.

## 6. A restriction on red 19-cliques

Here we make no assumption about the colors inside the parts. Suppose (1) holds on $q$ disjoint parts with $|B_i|\ge cN/T$ for some fixed $c>0$, and the number of crossing blue triples in $Z$ is at most $C_1N^3/T^3$ for a fixed $C_1$. The map $\sigma$ can be any function without fixed points. Suppose the red first-price optimum has cost at least $26sT$, as it must for an optimizer with $26T$ omissions.

**Claim.** For each fixed $0<\epsilon<26$, at most $O_{c,C_1,\epsilon}(1)$ parts have red 19-clique density at least $2^{-(26-\epsilon)s}$. Here the density is the probability that a uniform injection of nineteen positions into the part is a red clique.

Write $\delta_i=|E(G_i)|/\binom{|B_i|}2$. Condition (1) gives
$$
\sum_i \delta_i\binom{|B_i|}2 |B_{\sigma(i)}|\le C_1 N^3/T^3.
$$
Consequently $\sum_i\delta_i=O_{c,C_1}(1)$. Call a part bad if $\delta_i>1/182$, and let $h_0=O_{c,C_1}(1)$ be their number. In each other part a uniform injection of fourteen entries avoids all edges of $G_i$ with probability at least $1/2$ by a union bound on 91 pairs.

Take $\ell=\lceil 730(h_0+1)/\epsilon\rceil$. If there are at least $3\ell$ parts of the asserted high density, select $\ell$ of them with no selected part the successor of another selected part. Indeed every induced subgraph of the undirected successor graph has at most as many edges as vertices, so greedily choosing a vertex of degree at most two and removing it and its neighbors suffices.

Reserve the selected parts for nineteen entries each. Leave $\ell$ other parts empty, including every successor of a selected part, padding this list arbitrarily if necessary. There is room since $q\ge 3\ell$. Leave empty any remaining bad parts as well, say $h'\le h_0$ of them. Use fourteen entries in every ordinary remaining part. Omit precisely the triples within each ordinary part. To lower-bound the success probability, ask that the nineteen entries of each selected part form a red clique and that the fourteen in each ordinary part avoid all graph edges. On this event every crossing triple is red by (1). The fixed competitor has
$$
z=T-9\ell-14h',\qquad h=364(q-2\ell-h').
$$

Prescribing the part of every active position costs $O_c(T\log T)$ bits, since at least $cN/T-T$ choices remain at each step. Conditional on those memberships the injections in distinct parts are independent and uniform. Thus the competitor's information cost is at most
$$
(26-\epsilon)s\ell+O_c(T\log T).
$$
The saving before information against $26sT$ is
$$
26sT-A(T-z)-sh=(26s-9w)\ell-(728s+14w)h'.
$$
Indeed replacing two ordinary groups by one red 19-clique and one empty group saves $728s$ in omissions and costs $9A$ in inactive positions. After information the saving is at least
$$
(\epsilon\ell-728h_0)s-(9\ell+14h_0)w-O_c(T\log T)>0
$$
for sufficiently large $T$. This contradicts first-price optimality and proves the claim.

## 7. Consequence of a quadratic bound for $R_3(19,t)$

Suppose $R_3(19,t)\le 2^{Ct^2}$ for all sufficiently large $t$, increasing $C$ to a positive integer if necessary. Fix any admissible $a>57C$. In addition to the assumptions of Section 6, suppose the blue first-price optimum also costs at least $26sT$. These assumptions are inconsistent for all sufficiently large test sizes.

In any part sample $n_*=2^{CT^2}$ distinct vertices in uniform order, possible since $|B_i|\ge cN/T$. With probability at least $1/2$ the sample contains a blue $T$-clique, or with probability at least $1/2$ it contains a red 19-clique. For either event with probability at least $1/2$, a union bound over the possible index sets gives clique density at least $1/(2n_*^r)$ in that part for the indicated size $r$ and color.

If the blue alternative holds anywhere, prescribing all $T$ entries there gives a full blue competitor of information at most $CT^3+O_c(T\log T)<26sT$. Otherwise every part has red 19-clique density at least $2^{-19CT^2-1}$. Since $a>57C$, we can fix $\epsilon>0$ small enough that $19C<(26-\epsilon)a/78$. Every part then exceeds the threshold of Section 6, again a contradiction.

Thus ruling out simultaneous first-price equality with $26T$ omissions in both colors and these sparse exact regions, for some fixed $a$ and all sufficiently large test sizes, would imply a quadratic-exponent upper bound for $R_3(4,t)$ by the construction, while such an upper bound for $R_3(19,t)$ suffices for exclusion. This converse uses only one red region with the stated size and crossing bounds and the two first-price cost lower bounds. The argument does not cover the more general case in which the destination depends on the pair or only some vertices of the destination complete it.
