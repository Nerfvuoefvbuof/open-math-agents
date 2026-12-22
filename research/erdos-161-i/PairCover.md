# Covering errors by pairs and enlarging many groups

This is a written refinement of [the two-region argument](Halves.md). It uses only the first-price assumption of complete groups of fourteen in both colors. In particular it applies at the [smaller size](Boundary.md).

## 1. Result

Use $T$ positions, $q=T/14$, $K=2^w=T/7+c$ with fixed $c$, $A=aT^2+O(1)$ with fixed $a>0$, $s=(A-w)/78$ and $N\ge2^A$. Suppose both [first-price optimizers](Bands.md#1-statement) can be chosen with precisely the triples inside their $q$ groups omitted. Let $L=N/K$.

Choose the disjoint regions $Z_R,Z_B$ as in [Section 8 of the two-region proof](Halves.md#8-locating-the-minority-triples). Each has size $N/2+O(N/\sqrt T)$ and is partitioned into $q$ parts. In $Z_R$ call a triple an error if it is red inside one part or blue across parts. In $Z_B$ exchange the colors.

We can choose the regions and their parts so that in each region

* every part has size at most $2L$, and for every fixed $0<\eta<1$ all but $O_\eta(1)$ parts have size between $(1-\eta)L$ and $(1+\eta)L$,
* there is a set of $O(N^2/T^2)$ pairs such that **all but $O(N^3/T^3)$ erroneous triples contain one of those pairs**,
* the earlier bounds still hold, including $O(N^3/T^3)$ errors inside parts.

Consequently, if we count only errors all of whose pairs occur in at most $\tau N$ errors, their number is $O((\tau+1/T)N^3/T^2)$. The result does not require that all the exceptional pairs have large degree.

In fact each region supports a perfectly colored configuration on order $T^{3/2}$ vertices. Given any fixed $\epsilon>0$, at least $(1-\epsilon)q$ parts can **simultaneously** supply $\lfloor c_\epsilon\sqrt T\rfloor$ vertices each, with no error anywhere among the chosen vertices. Here $c_\epsilon>0$ depends only on $\epsilon$ and the constants in the estimates. These are two separate configurations. The colors of triples between the regions are unrestricted.

## 2. Choosing balanced parts

We detail the red case and use the notation from [Halves.md](Halves.md). Take the deterministic red region $U$ there before trimming. For a uniform exact red tuple $X$, let $A_i(X)$ be the set of possible replacements at position $i$ that leave the tuple exact. Let $C_J(X)$ be the intersection of the fourteen fibers in a block $J$, and $C(X)$ the union of these intersections over regular blocks, where every fiber has size in $[L/2,2L]$.

The part for $J$ is $U\cap C_J(X)$ if $J$ is regular with at least three of its tuple entries in $U$, and empty otherwise. Call a slot eligible if it is in such a block and its entry lies in $U$.

The earlier proof gives in expectation $O(1)$ irregular slots, $O(1)$ entries outside $U$, $O(L)$ vertices of $U$ missing from $C(X)$ and
$$
\mathbb E\sum_{i\text{ regular}}\left(|A_i|/L-1\right)^2=O(1).
$$
On regular slots the expected sum of $|A_i\setminus U|$ is $O(L)$, by multiplying each uniform refresh probability of leaving $U$ by at most $2L$ and using stationarity. Also $\sum_{J\text{ regular}}\sum_{i\in J}|(A_i\cap U)\setminus C_J|\le14|U\setminus C(X)|$ since a vertex can replace positions in only one block. These facts imply
$$
\mathbb E\sum_J (|Z_J|/L-1)^2=O(1).
$$
Indeed discarded blocks contribute one each, and on retained blocks a loss of size $d\le2L$ contributes at most $2d/L$ to the squared relative loss. Here $Z_J$ denotes the proposed part. This one estimate suffices for every fixed $\eta$.

## 3. The exceptional pairs

Use $A_i^U=A_i\cap U$ and the symmetric move weights
$$
D_i^h(X;v)=L^{-1}\mathbf1\{X_i\in U,\ v\in A_i^U(X),\ |A_i^U(X)|\le hL\}.
$$
A move substitutes $v$ at $i$, producing $X'$. We use the [repair estimate](Halves.md#3-how-a-single-change-can-repair-an-illegal-replacement) with $\alpha=O(1/T)$ and $h=2,4$,
$$
\mathbb E\sum_{i,j,v} D_i^h(X;v)|A_j^U(X')\triangle A_j^U(X)|=O(L).
\tag{1}
$$
In particular the expected sum over $i,j,v$ with nonzero weight, **without** the factor $1/L$, is $O(L^2)$.

Mark an unordered pair of distinct vertices $v,w$ from the proposed region if for **some** distinct eligible slots $i,j$ of their respective blocks, the move $i\gets v$ either removes $w$ from $A_j^U$ or raises $|A_j^U|$ above $4L$. Allow both orders of the two vertices. Each move considered has nonzero $D_i^2$. In the first case charge the lost vertex. In the second, the gain exceeds $2L$, enough to pay for all the at most $2L$ original choices at $j$. Thus the expected number of marked pairs is $O(L^2)$.

## 4. The remaining triples

Take a blue triple across parts containing no marked pair. Assign its vertices $v,w,z$ to distinct eligible slots $i,j,k$ in their respective blocks. Every two of these substitutions work together, in either order. All three cannot work, since the slots do not lie in one block and the triple is blue.

Apply the first substitution, obtaining $X'$, then the second, obtaining $X''$. We have $z\in A_k^U(X')\setminus A_k^U(X'')$. No collision is possible. A pair witnessing the incorrect color for $z$ at $k$ in $X''$ must contain $j$, since $z$ worked at $X'$. It must also contain $i$, since the substitutions at $j,k$ worked together in $X$. Thus **given $X',j,k,w,z$, there is at most one possible first index $i$**. Take any witnessing pair in the determined state $X''$ and use its endpoint other than $j$.

Count these ordered paths with initial state uniform. On reversing the first move there are at most $2L$ possible old values $X_i$ for the uniquely determined index, since $A_i^U$ is unchanged by that move. The second move is among those of nonzero $D_j^4(X';w)$ by the definition of marked pairs. Therefore the expected path count is bounded by
$$
2L\ \mathbb E_{X'}\sum_{j,k,w:D_j^4(X';w)>0}
 |A_k^U(X')\setminus A_k^U(X'')|=O(L^3)
$$
by (1). Here the sum over $X'$ uses the same denominator, the size of the exact family, as the original path count. There is no assumption that a state obtained after conditioning on a failure is uniform.

Every unmarked error across parts gave at least one path. Together with the within-part count from [Halves.md](Halves.md#8-locating-the-minority-triples) this proves the required expectation estimate. We can choose a state satisfying all finitely many estimates simultaneously up to fixed factors by Markov's inequality, including the balanced size estimate in Section 2. Repeat for the blue region in the disjoint deterministic set $U^c$.

## 5. Simultaneous enlargement

Discard the $O(1)$ parts smaller than $L/2$. For any remaining $J,K$ let $p_{JK}$ be the probability that independent uniform draws from these parts coincide or form a marked pair. Similarly let $r_{JKH}$ be the probability of a triple of distinct vertices in error without any marked pair, for three independent draws. Repeated part indices are allowed. By the counts and the lower bound on part sizes,
$$
\sum_{J,K} p_{JK}=O(1),\qquad
\sum_{J,K,H}r_{JKH}=O(1).
$$
The collision term contributes at most $2q/L$. For an integer $h\ge1$ discard any further part $J$ with
$$
h\sum_K p_{JK}+h^2\sum_{K,H}r_{JKH}>1/100.
$$
At most $O(h^2)$ parts are discarded in total.

Draw $h$ independent uniform entries from each remaining part. Use one bad event per pair of slots and one per triple of slots as above. Events depending on disjoint slots are independent of the entire family on those disjoint slots. At each slot the sum of incident event probabilities is at most $1/100$. For any event $E$, the sum of probabilities of the other events sharing one of its slots is at most $3/100$.

For completeness, conditioning on the avoidance of any list of other events raises the probability of $E$ to at most $2\Pr(E)$. Induct on list length, with positivity of avoidance following successively from the shorter bounds. First condition on avoiding the events disjoint from $E$. This leaves its probability unchanged. If there are any remaining events in the list, the induction bound and a union bound show that their conditional avoidance probability is at least $1-6/100$. Dividing gives the asserted upper bound. Thus all bad events can be avoided simultaneously. The probability is even at least $\exp(-O(h^3))$, by multiplying the lower bounds $1-2\Pr(E)$ and summing the original probabilities.

Taking $h=\lfloor c_\epsilon\sqrt T\rfloor$ with $c_\epsilon$ sufficiently small gives Section 1. Taking $h=o(\sqrt T)$ loses only $o(T)$ parts. This argument does not produce a monochromatic set of order $T^{3/2}$. Colors still depend on whether the three entries are drawn from one part.
