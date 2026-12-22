# A converse construction for a prescribed pair

This is the written proof of the implication from 2 to 1 in the [fixed-budget theorem](Prefix.md#2-a-prescribed-scale-depending-on-the-tuple-size). We work by contraposition. The difficult base colorings used here are hypothetical.

The two regions in each half both have enough room to accommodate all $T$ positions. We make access to the second one cost about $A/5$ bits per position by giving it fewer vertices. This avoids relying on a cap on the number of occupied tags, which becomes problematic when $s$ is small compared with $T$.

All logarithms are in base two. All asymptotic statements are for fixed $a$ and fixed $x$ as specified below.

## 1. The host coloring

Suppose statement 1 fails and fix any integer $a\ge2^{42}$. Take $T=3200k$, $A=aT^2$, $s=s(T)$, and put $g=A/s$. Both $s$ and $g$ tend to infinity, and $g=o(T^2)$. Choose positive integers $B,C$ with

$$
B\ge 3200^2 a,\qquad C\ge 2\cdot3200^3 a.
$$

For arbitrarily large $k$ there is a base coloring on $n=2^{Bk^2}$ vertices in which every $k$-set has more than $Ck^3/f(k)$ triples of **each** color. Since $s>f(T)/2\ge f(k)/2$, this exceeds or equals $gT/3$. In particular a tuple with at most $gT/3$ wrong triples cannot have $k$ active entries in one copy of the base coloring.

Fix $0.95<x<1$. Set
$$
b_0=1,\quad b_1=4/5,\qquad
r_j=\frac{x b_j}{2^j},\qquad
J_j=\left\lceil\sqrt{\frac{s}{2ar_j}}\right\rceil,\qquad
D=\left\lceil\sqrt{\sqrt{s}\,\min(s,T)}\right\rceil.
$$
Here $J_j$ is the number of groups in layer $j$, and $D$ the number of tags per group. The useful estimates are
$$
J_j=\Theta(\sqrt s),\qquad
\sqrt s\ll D\ll\min(s,T),\qquad s=o(J_jD),
$$
where the notation in the middle means $\sqrt{s}/D\to0$ and $D/\min(s,T)\to0$. All tag counts are at most polynomial in $T$.

Make red and blue halves. In each half put two layers $j=0,1$. Each group has $D$ tags, each indexing a disjoint copy of the base coloring restricted to
$$
n_j=\lfloor n\,2^{-(1-b_j)A}\rfloor
$$
vertices. Use the same underlying restrictions for the two halves, reversing the entire rule in the blue half. The total order is $N=2D(J_0 n_0+J_1 n_1)\ge 2^A$.

Inside the red half use these rules.

* A triple inside one tag uses the restricted base coloring. A triple meeting both layers is blue.
* In one layer, a triple meeting several groups is red exactly when its three tags are distinct.
* In a single group, a triple meeting several tags is red exactly when it uses two tags.

For triples meeting both halves use the color opposite the name of the half used twice. Swapping halves reverses colors. Hence we can target red throughout.

## 2. Full comparisons

Write $M$ for the number of active positions, $h$ for the omissions on them and $I=\log(1/p(F))$ for the information cost of the required triples. Maximize the score at price $\lambda s$ for $\lambda=1,2$,
$$
W=\frac MT-\frac{\lambda s h+I}{AT}.
$$

For layer $j$, put $T$ positions into the $J_j$ groups as evenly as possible, then divide each group as evenly as possible among its tags. Omit all triples inside a group and all triples using the same tag twice. Require all other triples. This prescription succeeds whenever the tags are as specified.

For integers $d\ge1$ and $M\ge0$, define $P_d(M)$ to be the sum of $\binom v3$ over $d$ loads $v$ differing by at most one and totaling $M$. Define $Q_d(M)$ likewise using $\binom v2$. These are the respective minima, by moving a unit between any two loads differing by at least two. The preceding two successive balanced divisions also balance the tag loads globally, since a difference of at most one in the group totals cannot produce a difference of two between their balanced tag loads. Thus
$$
h\le P_{J_j}(T)+T Q_{J_jD}(T),\qquad
I\le (1-b_j)AT+O(T\log T).
$$
The second inequality follows by giving each specified tag entry at least $n_j-T$ choices. Since $Q_d(T)\le T^2/(2d)$ and $T/J_j\to\infty$,
$$
P_{J_j}(T)\sim T^3/(6J_j^2)\sim r_j gT/3,\qquad T Q_{J_jD}(T)=o(gT).
$$
This gives $W\ge b_j-\lambda r_j/3-o(1)$. In particular every optimizer has $M>T/2$ at either price, using layer 0 at $s$ and layer 1 at $2s$.

By the [degree bound](Bands.md#2-counting-projections-of-surviving-tuples) the omitted degree of each active position is at most $g/\lambda$, so $h\le gT/3=o(T^3)$. All wrong triples on active entries of any satisfying tuple must be omissions.

## 3. Why a surviving tuple uses one layer

No tag contains as many as $k=T/3200$ active entries. This holds in both halves by the base hypothesis. In a satisfying tuple, suppose at least $T/4$ active entries belong to the blue half. At least $T/8$ are in one layer there. Among these, if every group held fewer than $T/32$, choosing three entries from three different groups would give $\Omega(T^3)$ wrong triples. Indeed after each of the first two choices at most another $T/32$ entries are excluded. Thus some group has $v\ge T/32$ entries.

Within that group write $m_i$ for the active multiplicities of its tags. A repeated-tag pair and a third entry in another tag give a wrong triple. The number is at least
$$
(v-k)\sum_i\binom{m_i}2\ \ge\
(v-k)(v^2/D-v)/2=\Omega(T^3/D).
$$
This exceeds $gT/3$ for large $T$, because $D=o(T)$ and $D=o(s)$. Hence fewer than $T/4$ entries are in the blue half. Even one there now has $\Omega(T^2)$ wrong triples with pairs in the red half, violating the degree bound. Similarly one entry in the less populated of two occupied red layers would have $\Omega(T^2)$ wrong triples with pairs from the more populated layer. Thus every survivor has all active entries in one red layer.

Within that layer, no group can have $T/8$ or more entries, since the cap $k$ per tag would give $\Omega(T^3)$ triples in three different tags of the group, all wrong. Consequently a position in a tag of multiplicity $m_i$ makes at least $(m_i-1)(M-T/8)$ wrong triples with a tag-mate and an outsider. In particular, uniformly in all tags,
$$
m_i=O(1+g/T)=o(\sqrt g).
$$
For a group of size $v$ and any entry there, the pairs of other entries from two distinct tags different from its own yield wrong triples. If $v$ is large relative to $\sqrt g$, there are more than $g$ such pairs because $\max m_i=o(\sqrt g)$. Explicitly there are at least $(v-\max m_i)(v-2\max m_i)/2$ when $v\ge2\max m_i$. Thus all group sizes are $O(\sqrt g)$.

## 4. The winning layer and the number of omissions

For a survivor in layer $j$ write $J=J_j$, let $v_\ell$ be group loads and let $D_\ell$ count repeated-tag pairs in group $\ell$. Put $D_*=\sum_\ell D_\ell$. Among the triples within each group, all except at most $v_\ell D_\ell$ have distinct tags and are wrong. Each repeated-tag pair gives a wrong triple with every entry outside the group. Hence
$$
h\ \ge\ \sum_\ell\binom{v_\ell}3+
\sum_\ell(M-2v_\ell)D_\ell
\ \ge\ P_J(M)+(M-O(\sqrt g))D_* . \tag{1}
$$
In particular $D_*=O(g)$, and $P_J(M)=(r_j/3)(M/T)^3 gT+o(gT)$ uniformly for $M>T/2$.

For a fixed optimizer take the smallest layer index $j$ used by any survivor. The probability of all active entries landing in the union of that and later red layers is at most $2^{-(1-b_j)AM+O(T\log T)}$ by counting without replacement. Therefore $I\ge(1-b_j)AM-O(T\log T)$. With $y=M/T$ this gives
$$
W\le b_j y-\lambda r_j y^3/3+o(1). \tag{2}
$$

At price $s$ both cubics are increasing up to $1$ and layer 0 wins by $(1-x)/5$. At price $2s$ the layer 0 cubic peaks at $2/(3\sqrt{2x})$ in value, below the layer 1 value $(4/5)(1-x/3)$ at $1$. The latter cubic is increasing up to $1$. Comparing with Section 2 forces $j=0$ at $s$ and $j=1$ at $2s$. In either case $M/T\to1$ and
$$
h=(r_j/3+o(1))gT,\qquad I=(1-b_j)AM+o(AT).
$$
Indeed any positive normalized excess above either lower bound would prevent equality in (2).

For the second price every survivor is in the winning layer. For the first price, the conditional probability of the rarer layer is at most $2^{-AM/5+O(T\log T)+I}=o(1)$. Below we consider a survivor in the winning layer. The estimates are uniform over these survivors. Equality to leading order in (1) forces $D_*=o(g)$. Also all but $o(gT)$ omissions lie within groups and use three distinct tags, since the number of these triples is at least $P_J(M)-O(\sqrt g)D_*$.

## 5. No group can be nearly empty

This extra step is needed for the local obstruction count. Average occupancy alone would leave open the possibility of moving a position to an empty group.

Write $u=T/J=\Theta(\sqrt g)$, $d=JD$, and
$$
L(m)=P_J(m)+m Q_d(m).
$$
By (1) and $D_*\ge Q_d(M)$,
$$
h\ge L(M)+\left(\sum_\ell\binom{v_\ell}3-P_J(M)\right)-o(u^3).
$$
Here the error is $O(\sqrt g)D_*=o(g^{3/2})$. The balanced comparison in Section 2 uses at most $L(T)$ omissions. Comparing scores using the information bounds on both sides yields
$$
\sum_\ell\binom{v_\ell}3-P_J(M)
\le L(T)-L(M)-\frac{b_j A}{\lambda s}(T-M)
  +o(u^3)+O(T\log T/s). \tag{3}
$$
The last term is $o(u^3)$ since $\sqrt s\log T/T^2\to0$.

For $m<T$, adding one unit to a smallest load increases $P_J(m)$ by $\binom{\lfloor m/J\rfloor}2\le(r_j+o(1))g$. The corresponding increment of $mQ_d(m)$ is $Q_d(m)+(m+1)\lfloor m/d\rfloor=O(T^2/d)=o(g)$. In the winning layer $\lambda=2^j$ and $r_j=xb_j/\lambda<b_j/\lambda$. Thus the expression $L(T)-L(M)-(b_j A/(\lambda s))(T-M)$ is nonpositive for large $T$. The excess on the left is $o(u^3)$.

In particular every group has at least $u/2$ entries for large $T$. Otherwise, while filling such a group by $\lfloor u/8\rfloor$ units, one at a time, one can take each from a group of load at least $M/J=(1-o(1))u$. Each move reduces the sum by $\Omega(u^2)$ by the binomial increment formula. This contradicts the preceding excess estimate.

## 6. Counting local obstructions

Use the [local tests](Local.md#1-what-the-tests-measure) for an omitted triple $e$ at a uniformly sampled survivor. Denote the four replacement counts by $V,U,L_{\rm loc},J_{\rm loc}$. We first show that, uniformly for survivors in the winning layer, all but $o(gT)$ omissions are wrong and have $J_{\rm loc}=0$.

Consider a within-group triple using three distinct tags. Suppose a replacement of its three entries still satisfies every constraint. The unchanged active entries force the same layer by Section 3. If a position $i$ of the triple changes group, look at pairs of unchanged entries in its new group, from distinct tags different from its new tag. There are at least $u^2/32$ such pairs for large $T$, by Section 5 and $\max m_i=o(u)$. Every pair forms a wrong triple with the new entry, so must have been omitted with $i$. In the old tuple these triples were outside the family of within-group distinct-tag triples. There are only $o(gT)$ such excess omissions in total. Counting incidences shows only $o(T)$ positions can make such a move. Their incident omissions total $o(gT)$ by the degree bound.

If no position changes group, a target-colored replacement requires at least two new entries in the same tag. The corresponding position pair then lies in at least $M-O(\sqrt g)$ omissions, one for each entry outside the group. There are $O(g)$ pairs of such high codegree since the sum of all codegrees is $3h=O(gT)$. They occur in at most $O(g\sqrt g)=o(gT)$ within-group triples. This proves the assertion about $J_{\rm loc}$.

The two remaining tests can be handled by averaging, even if a tag is used many times. For each fixed omitted $e$,
$$
\mathbb E\frac{V}{L_{\rm loc}}\le 2^{3A-\lambda s},
\qquad
\mathbb E\frac{U}{L_{\rm loc}}\le 2^{(3T-9)\lambda s}.
$$
Indeed, partitioning the survivors by their entries outside $e$ bounds each expectation by the ratio of the relaxed family size to the original one. For $V$, delete the three positions of $e$ from the active set and drop their constraints. This costs $3A$ and saves at least one omission. For $U$, keep the active set and drop constraints meeting $e$ twice or more. There are at most $3(T-3)$ such constraints because $e$ itself is omitted. Both inequalities follow by optimality.

Markov's inequality therefore makes the expected number failing either ratio test $o(h)$, since $s\to\infty$. Together with the negligible exceptional layer and the preceding count, this gives $q_{\lambda s}=(1-o(1))h_{\lambda s}$ for every optimizer in either color.

## 7. Conclusion

Writing $q^{\min}$ for the smaller average over all colors and ties at each price gives
$$
\frac{s q_s^{\min}+2s q_{2s}^{\min}}{AT}
=\frac{r_0+2r_1}{3}+o(1)=\frac35x+o(1).
$$
For any proposed fixed improvement choose $x<1$ sufficiently close to $1$, then take $k$ large along the base sequence. This contradicts statement 2 of [the theorem](Prefix.md#2-a-prescribed-scale-depending-on-the-tuple-size). The same conclusion holds for omission counts. No existence of the base sequence has been asserted.
