# A logarithmic saving per position for arbitrary pairs

**Written partial result for Erdős 161(i).** Fix an integer $a\ge128$. Put $A=aT^2$, $U=AT$ and let $N\ge2^A$. In any two-coloring of the triples on $N$ vertices and at any positive integer $s$, there is a color $b$ with

$$
s q_{b,s}+2s q_{b,2s}
\ \le\ s h_{b,s}+2s h_{b,2s}
\ \le\ \frac35 U-\left(\frac15-o(1)\right)T\log_2 T. \tag{1}
$$

The same color works at both scales, for all choices among ties. It may depend on $s$. The error tends to zero as $T\to\infty$, uniformly in $s,N$ and the coloring for fixed $a$. This includes every original pair of intermediate scales. See [definitions](Bands.md#1-statement) and the [Lean-verified fixed saving under extra hypotheses](Twins.md).

After division by $U$ the improvement in (1) is of order $(\log T)/A$. A fixed improvement over the full range is still open. [A conditional construction](Aligned.md) gives context for the size of the saving.

## 1. What near equality would force

Write all logarithms in base two. Fix optimizers at both scales for each color. Suppress the color index and put

$$
x=s h_s,\quad y=2s h_{2s},\quad I=\log(1/p(F_s)),\quad
E=U-3x,\quad \ell=\log T.
$$

Here $p(F_s)$ is the probability that a uniform injection satisfies the first optimizer's constraints. By the [projection and comparison inequalities](Bands.md#2-counting-projections-of-surviving-tuples),

$$
I+x\le D(s)\le U+1-2x,\qquad
I+x+\tfrac12 y\le D(2s)\le U+1-2y.
$$

Consequently $E\ge I-1$ and

$$
x+y\le \tfrac35 U+\tfrac25-\tfrac15 E-\tfrac25 I. \tag{2}
$$

It suffices to consider sequences where in **both colors** $x+y\ge3U/5-T\ell$. Otherwise (1) follows at once for one color. Then in either color $0\le E\le5T\ell+2$ by (2) and the degree bound. All $T$ positions are active for large $T$, since one inactive position would cost at least $A$ in $E$. Write $H$ for the hypergraph of omitted triples at the first scale, $h=|H|$ and $d_i$ for its degrees. We have

$$
\delta_i=A-s d_i\ge0,\qquad \sum_i\delta_i=E.
$$

Also $s\ge128$ for large $T$, since $3s h\le sT^3/2$ and $3s h=U-O(T\ell)$.

We will show in either color that

$$
I\ge(1/3-o(1))T\ell. \tag{3}
$$

Together with $E\ge I-1$ and (2) this proves (1). To obtain the assertion about ties, first choose a pair maximizing $x+y$ separately in each color. All estimates below are uniform.

## 2. How many labels does the coloring reveal?

Let $X$ be a uniform injection satisfying the first optimizer. For $e\in H$, optimality under adding $e$ implies that its actual color in $X$ agrees with the target with probability at most $2^{-s}$. All triples outside $H$ agree with certainty.

Apply an independent uniform random permutation $\pi$ of the positions and observe $Y_{\pi(i)}=X_i$. With $\mathcal H$ denoting Shannon entropy in bits,

$$
I\ge\mathcal H(Y)-\mathcal H(Y\mid\pi)
=\log(T!)-\mathcal H(\pi\mid Y). \tag{4}
$$

Indeed $\mathcal H(Y)\le\log (N)_T$ and $\mathcal H(Y\mid\pi)=\log (N)_T-I$, where $(N)_T$ counts injections. To prove (3) it suffices to describe the permutation given the observed tuple using at most $(2/3+o(1))T\ell$ bits of conditional entropy.

## 3. Larger scales

Suppose $s\ge T^{2/3}$. With probability $1-o(1)$ all omitted triples have the opposite color, by $h2^{-s}=o(1)$. Conditional on this event, $Y$ identifies the relabeled hypergraph $\pi H$, and there are at most $|\operatorname{Aut}(H)|$ possible permutations. The indicator of the event costs at most a bit and the exceptional contribution is $o(T\ell)$. It suffices to bound $\log|\operatorname{Aut}(H)|$.

Put $g=A/s$, a real number here. We have $1\le g\le aT^{4/3}$ for large $T$, $d_i\le g$, and $\sum_i(g-d_i)=E/s=o(T)$. In particular all but $o(T)$ positions have degree $\lfloor g\rfloor$. In each count below the images being described are those of an automorphism. All choices of the order, pairs and sets to be used are made from $H$ before the automorphism is specified.

### 3.1. If $g\le\ell^2$

For each positive-degree position choose an incident triple. Some ordering places at least $(T-o(T))/3$ positions after their two partners, by taking a random ordering and using expectation. At those positions there are at most $g$ choices for the image given the previous ones. Elsewhere there are at most $T$. This gives the required $(2/3+o(1))T\ell$ bound.

### 3.2. If $\ell^2<g\le T\ell$

We find at least $(1/3-o(1))T$ disjoint pairs whose images can each be described jointly using at most $\log(2g)$ bits, once one other position is known.

Take $r=\lfloor g^{1/3}\rfloor$. While possible, remove a center and $r$ disjoint pairs of other remaining vertices, each forming an edge with that center. Denote the removed set by $B$ and the rest by $R$. There are at most $T/(2r+1)$ centers.

For each vertex of $R$ its link in $H[R]$ has matching number less than $r$. The endpoints of a maximal matching cover its link. Draw arcs to those fewer than $2r$ endpoints. Every remaining triple has an outgoing arc from each of its vertices to another in the triple, hence contains a directed path visiting all three. Counting paths gives $|H[R]|\le4Tr^2$.

Greedily pair vertices in $R$ that form an edge with a vertex of $B$ until no more such pairs are available. For the unpaired set $V\subseteq R$, every edge meeting $V$ at least twice lies in $H[R]$. Thus

$$
g|V|-o(T)\le\sum_{i\in V}d_i\le h+2|H[R]|\le gT/3+8Tr^2.
$$

So $|V|\le T/3+o(T)$. Including the original pairs gives at least $(1/3-o(1))T$ pairs. Reveal the images of the centers and unpaired positions, then the original pairs, then the pairs formed in $R$. For each ordered pair a known third image allows at most $2g$ choices. Each pair saves $2\ell-\log(2g)\ge(1-o(1))\ell$ bits compared with two unrestricted choices, as required.

### 3.3. If $T\ell<g\le aT^{4/3}$

Write $c_{ij}$ for the number of triples of $H$ through the pair $i,j$. For a uniformly ordered edge $(i,j,k)$,

$$
\mathbb E[c_{ij}c_{jk}]
\le\frac{\sum_j(\sum_i c_{ij})^2}{6h}
=\frac{\sum_j 4d_j^2}{6h}\le 2g.
$$

Set $c_{ii}=0$. By symmetry and Jensen, $\mathbb E\log c_{jk}\le\tfrac12\log(2g)$.

Put $\epsilon=(T/g)^{1/4}$. At every position $i$ of degree $\lfloor g\rfloor$, take the $\lceil\epsilon d_i\rceil$ incident edges with the smallest opposite codegrees $c_{jk}$. Their opposite pairs contain a matching of size at least $\epsilon g/(3T)$ for large $T$, since choosing one pair rules out at most $2T$ pairs.

Select a random set $B$ by including each position independently with probability $\epsilon$. The probability that none of these matched pairs lies in $B$ is at most $\exp(-\epsilon^3 g/(3T))=o(1)$. Therefore one can reveal the images of $B$, all failures and all positions of smaller degree at a total cost $o(T\ell)$. For each other $i$ choose one of the selected pairs inside $B$. The log of the number of choices for its image is at most the average log opposite codegree at $i$ divided by $1-\epsilon$, since at least $(1-\epsilon)d_i$ entries are at least as large as the last selected one.

Summing these averages costs at most

$$
\frac{3h}{\lfloor g\rfloor(1-\epsilon)}\cdot \tfrac12\log(2g)
\le (2/3+o(1))T\ell.
$$

This proves (3) throughout the larger scales.

## 4. Smaller scales

Suppose $128\le s\le T^{2/3}$. Call a position good if $\delta_i\le\ell^2$. Only $O(T/\ell)$ positions are outside this set. Put $R=\lceil s\ell^4\rceil$.

**Claim.** On every subset of $r\ge R$ good positions, the density of $H$ is between $1/s$ and $1-1/s$.

### 4.1. A nearly constant pattern would give a cheap competitor

Suppose the claim fails. Sample the entries of $X$ on this subset in a uniformly random order to form an exchangeable list $Z_1,\ldots,Z_r$. For some color $b'$ the probability that the first three entries fail to have color $b'$ is at most

$$
e=1/s+2^{-s}.
$$

Indeed on a sparse subset use the original color and on a dense subset use the opposite color. This is where the assumption of near equality in both colors will be used.

Let $u$ be uniform on the $N$ vertices and let $D_{\rm KL}$ denote relative entropy in bits. For a fixed good $i$, conditional on all other coordinates of $X$, its law is uniform on a set of size $m_i$. The [projection bound](Bands.md#2-counting-projections-of-surviving-tuples) gives

$$
\mathbb E[1/m_i]\le 2^{\delta_i}/(N-T+1).
$$

It follows by Jensen that $\log N-\mathcal H(X_i\mid X_{-i})\le\ell^2+1$. By conditioning on fewer entries and using the entropy chain rule for each order, then mixing the orders,

$$
D_{\rm KL}(\mathcal L(Z)\Vert u^r)\le r(\ell^2+1).
$$

Here $\mathcal L$ denotes law. Set $a_j=\log N-\mathcal H(Z_j\mid Z_1,\ldots,Z_{j-1})$. These numbers are nonnegative and nondecreasing by exchangeability and conditioning. Their sum is at most $r(\ell^2+1)$, so $a_j=O(\ell^2)$ up to index $\lfloor r/2\rfloor+3$.

Choose a uniform prefix length $0\le j<\lfloor r/2\rfloor$ and expose the prefix. Write $\mu$ for the conditional law of the next entry and $P$ for the conditional joint law of the next three. All three marginals of $P$ equal $\mu$. At fixed $j$, the expected values of $D_{\rm KL}(\mu\Vert u)$ and $D_{\rm KL}(P\Vert\mu^3)$ over prefixes are respectively

$$
a_{j+1},\qquad a_{j+2}+a_{j+3}-2a_{j+1}.
$$

Averaging over $j$ telescopes the second expression, giving $O(\ell^2/r)=o(1/s)$.

Let $B$ be the event that a triple repeats an entry or lacks color $b'$. For any laws $P,Q$ on triples,

$$
Q(B)\le 2\ln(2)\big(P(B)+D_{\rm KL}(P\Vert Q)\big).
$$

This follows by nonnegativity of relative entropy against the law proportional to $2^{-\mathbf1_B}Q$, and $-\ln(1-z)\ge z$. Hence the expected value of $\mu^3(B)$ is at most $2\ln(2)(e+o(1/s))$. By discarding prefixes with $D_{\rm KL}(\mu\Vert u)>\ell^3$, of total probability $O(1/\ell)$, we can choose one remaining prefix with $\mu^3(B)\le 2/s$ for large $T$.

Remove atoms of $\mu$ of mass greater than $N^{-1/2}$ and renormalize to a law $\nu$. The removed set has uniform mass at most $N^{-1/2}$. Comparing the binary laws of membership bounds its $\mu$-mass by $2(\ell^3+1)/\log N=o(1)$. The same entropy decomposition gives $D_{\rm KL}(\nu\Vert u)=O(\ell^3)$. Thus $\nu^3(B)\le(2+o(1))/s$.

Draw $T$ independent entries from $\nu$ and condition on being injective. The probability of any collision is $O(T^2/\sqrt N)=o(1)$. The resulting law $P_*$ has relative entropy $O(T\ell^3)$ against the uniform injection law $Q_*$ by the entropy chain rule on the injection event. Its expected number of wrong triples is at most $(2+o(1))\binom T3/s$.

Take all positions active and let $F_*$ be the random family of all triples actually colored $b'$ under $P_*$. Under $Q_*$ the probability of satisfying the requirements in $F_*$ is at least the probability of realizing this family exactly. Therefore

$$
\mathbb E_{P_*}\log(1/p_{b'}(F_*))
\le D_{\rm KL}(P_*\Vert Q_*)+\mathcal H(F_*)
\le O(T\ell^3)+\binom T3.
$$

The first inequality follows by taking cross entropy on the exact families and using that applying a function cannot increase relative entropy. This competitor gives $D_{b'}(s)\le (3+o(1))\binom T3+O(T\ell^3)$, contradicting $D_{b'}(s)\ge x_{b'}=(U-O(T\ell))/3$ for $a\ge128$. This proves the claim.

### 4.2. Recovering the labels up to small classes

For any set $C$ of $r\ge R$ good positions there is a pair in $C$ whose link splits the other $r-2$ positions into two parts each of size at least $r/(12s)$. To verify this, let $p$ be the density of $H$ in $C$. Take two independent uniform triples and a third uniform triple disjoint from their union. The first and third, as well as the second and third, are marginally uniform disjoint pairs of triples. In random order replace one entry at a time to go from the first to the third and then to the second. In each of the six steps the common pair is uniform and the two changing positions are uniform distinct choices outside it, by symmetry.

If no such split existed, each step would change membership in $H$ with probability at most $2r/(12s(r-2))$. Thus $2p(1-p)\le r/(s(r-2))$, contradicting the claim's lower bound $2p(1-p)\ge2(1-1/s)/s$.

Recursively split the good set by these pairs until each class has size less than $R$. At a split assign the two positions of the pair itself to the zero side, treating their predicted indicators as zero. The entire tree is determined by $H$ and fixed tie choices. Every leaf has size at least $R/(12s)$ for large $T$, so the tree has $O(T/\ell^4)$ internal nodes. The sum of their sizes is at most $12sT\ell$. Indeed the potential $r\log r$ decreases at a split by $r$ times the binary entropy of its proportions, at least $r/(12s)$.

To bound $\mathcal H(\pi\mid Y)$, first give the images of all positions outside the good set and of the splitting pairs. This costs $o(T\ell)$. At each node the image set of the parent class is now known. For each image in sorted order, predict its child using the actual triple color in $Y$ with the two anchor images. Use zero for the anchors. The expected number of wrong predictions at a node of size $r$ is at most $r2^{-s}$ by first-scale optimality, summing over the original positions. Giving the error vector determines both child image sets.

The entropy of that vector is at most $r H_2(2^{-s})$ by subadditivity and concavity of binary entropy $H_2$. This unconditional upper bound also bounds its average conditional cost in the decoding process. No independence of errors is needed. Finally the bijections within the leaves cost at most $T\log R$. In total

$$
\mathcal H(\pi\mid Y)\le o(T\ell)+12s H_2(2^{-s})T\ell+T\log R.
$$

For $s\le T^{1/2}$, $\log R\le(1/2+o(1))\ell$ and $12s H_2(2^{-s})<1/12$ since $s\ge128$ and $H_2(2^{-s})\le(s+2)2^{-s}$. For $T^{1/2}<s\le T^{2/3}$ the error coefficient tends to zero and $\log R\le(2/3+o(1))\ell$. This proves (3) by (4) and $\log(T!)=T\ell-O(T)$.

## 5. Consequence

By (2), in the near-equality case the saving from $3U/5$ is at least $3I/5-3/5$, which proves (1). For example, for every fixed $a\ge128$ and all sufficiently large $T$, the saving is at least $0.19T\log_2 T$.

The entropy estimate measures how much of the order of $T$ positions can be recovered. Even the full entropy of that order is only $\log(T!)$. Obtaining a fixed fraction of $AT$ would require a further argument.
