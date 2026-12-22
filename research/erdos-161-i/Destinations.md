# A bound on how many parts can share a destination

## 1. Statement

Assume [the hypotheses of the tag theorem](Tags.md) in the red region $Z$. Thus the first-price optimizers in both colors have complete omitted groups of fourteen, and the number of blue triples meeting exactly two parts is
$$
e_{21}(Z)=(1+o(1))\frac{qL^3}{2r}
$$
at the corresponding lower bound. Here $q=T/14$, $L=N/2^w$, and $r=2T/3$ or $8T/15$ with the respective assumptions of [Sparse.md](Sparse.md#1-statement).

Then one can discard $o(e_{21}(Z))$ of the triples counted by $e_{21}$ so that **each destination part receives triples from at most 60 distinct source parts**. The source of a triple is its part used twice, and the destination is the part used once. The same statement holds with the colors exchanged.

In particular even after the [concentration on one destination per pair](Sparse.md#8-near-equality-concentrates-the-completions-of-a-pair), a coloring sending a positive fraction of these triples to $o(T)$ parts is impossible. Each source accounts for at most $(1+o(1))L^3/(2r)$ of the retained triples by the tag theorem. So the retained triples also have a uniform bound of $(60+o(1))L^3/(2r)$ per destination. The conclusion allows rare exceptions. It does not bound the number of sources sending even a single triple in the original coloring.

[Section 6](#6-a-restriction-without-near-equality) gives a version that needs no near equality.

## 2. A family of destinations

Use a common set $\mathcal J$ of $q-o(T)$ good parts from [Tags.md](Tags.md). For each $B\in\mathcal J$, take its tagged vertices $V_B$, with $n_B=|V_B|=(1+o(1))L$. Call a within-tag pair typical if it satisfies the conclusion about a single almost full destination there. Discard the other pairs for the purpose of assigning destinations. There are $(1+o(1))n_B^2/(2r)$ typical pairs, with uniform errors. For $D$ any part, let $f_{BD}$ be the fraction of typical pairs in $B$ assigned to $D$. Use all $q$ possible destinations, so the row sum is one and $f_{BB}=0$.

For any pair $e$ in $V_B$ let $d_D(e)$ be its fraction of blue completions in the whole part $D$ for $D\ne B$ in $\mathcal J$. We need only the following estimates.

* A typical pair has $\sum d_D(e)=o(1)$ when its assigned destination is excluded from the sum.
* Among pairs between different tags the sum over pairs of $\sum_{D\in\mathcal J\setminus\{B\}}d_D(e)$ is $o(n_B^2/r)$.

The first follows from the outside error per pair. The second follows from the sum estimates for $\sigma_e$ and $p(e)$ in the tag theorem. We may take $\mathcal J$ inside the original retained family used to define those probabilities. All estimates are uniform, by discarding $o(T)$ further parts as needed.

For a set $H$ of destinations write $f_B(H)=\sum_{D\in H} f_{BD}$. The key estimate for each fixed $0<\epsilon<1$ is
$$
\boxed{|\{B\in\mathcal J\setminus H:f_B(H)\ge\epsilon\}|
\le 182|H|+o_\epsilon(T).}
\tag{1}
$$
The error is uniform over $H$. We call the parts counted on the left sources for this choice of $H$.

## 3. Red triples become available when the destinations are removed

Fix $H$ and one such source $B$. Write $n=n_B$ and set
$$
s_H(e)=\sum_{D\in\mathcal J\setminus(H\cup\{B\})}d_D(e).
$$
Choose $\lambda_T\to0$ sufficiently slowly that $s_H(e)\le\lambda_T$ on every typical pair directed to $H$ and at most $o(n^2/r)$ pairs across tags have $s_H(e)>\lambda_T$. This follows from the two estimates above independently of $H$. The graph of pairs with $s_H(e)>\lambda_T$ thus has at most
$$
(1-\epsilon+o(1))n^2/(2r)
$$
edges. Put $\alpha=\epsilon/10$. Every $W\subseteq V_B$ of size at least $(1-\alpha)n$ contains more than $2^{-T}\binom n3$ red triples whose three pairs all have $s_H(e)\le\lambda_T$.

To prove this last claim, suppose it fails and sample $T^4$ vertices uniformly from $W$. With probability $1-o(1)$ every red triple sampled meets an edge, by a union bound. At the same time the sample has no blue clique of size $\lceil(1+\epsilon/10)r\rceil$ with probability $1-o(1)$, by [the opposite optimizer comparison](Sparse.md#6-the-required-density-of-marked-pairs). Every independent set is blue, so the expected sample edge density is at least $(1-o(1))/((1+\epsilon/10)r)$ by the graph bound there. But it equals the density on $W$, at most $(1-\epsilon+o(1))/((1-\alpha)^2r)$, a contradiction.

Obtain a distribution of ordered triples with those properties by greedily drawing $\lfloor\alpha n/3\rfloor$ disjoint such triples, at each step uniformly among the remaining choices, then choosing one of them uniformly and ordering it uniformly. Each entry has point probabilities $O_\epsilon(1/n)$ by disjointness. Each particular ordered triple has probability at most $2^T/(n)_3$ by the number available at each step. These two bounds address different dependencies in the next argument.

## 4. Four gains per source

Use one block of fourteen positions for each part. Drop the blocks in $H$ and those outside $\mathcal J$. For each source draw **four independent triples** from Section 3 for its first twelve positions. Fill all other remaining slots by independent uniform draws in the corresponding $V_B$. Use independence across all draws, with dependence allowed inside each ordered triple.

Drop a block touching each collision or blue triple across surviving blocks. The expected number of additional drops is $o(T)$.

* For a pair taken from one prescribed triple, the conditional expected number of blue completions in all other blocks is at most $O_\epsilon(\lambda_T)$. Indeed every other entry has probability $O_\epsilon(1/L)$ per vertex independently of that triple, there are at most fourteen entries per block, and the sum of completion fractions is at most $\lambda_T$. There are $O(T)$ prescribed pairs.
* For the other crossing triples, their three entries are from independent draws. Apply the [exceptional pair cover](PairCover.md). Charge marked pairs only when their two entries come from independent draws. Over the $O(L^2)$ marked pairs and $O(L^3)$ remaining exceptional triples, the expected count is $O_\epsilon(1)$, since the parts of given vertices specify the possible blocks, there are at most $14^3$ choices of their slots and the probability per assignment is $O_\epsilon(L^{-2})$ or $O_\epsilon(L^{-3})$. Collisions cost $O_\epsilon(N/L^2)=o(1)$ by the same reasoning. Within a prescribed triple the entries are distinct.

Write $m$ for the original number of sources. With probability at least $1/2$, the total number of dropped blocks is $d\le |H|+o_\epsilon(T)$ and at least $k\ge m-o_\epsilon(T)$ sources survive, since no source was dropped initially. In each surviving source all four prescribed red triples are present. Complete the injection uniformly on dropped slots from unused vertices.

For any fixed injection, summing over possible final sets of dropped blocks costs at most $2^q$. At prescribed triples in surviving blocks use the point probability $2^T/(n_B)_3$, and at remaining free entries in them and other surviving blocks use $O(1/L)$. Ignore restrictions on the dropped draws. Uniform completion costs at most $(N-T+1)^{-14d}$ in point probability. Relative to a uniform host injection, the resulting likelihood ratio is at most
$$
2^{4qT+O(T\log T)}.
$$
Therefore the event under a uniform injection has probability at least $2^{-O(T^2)}$. There are only $2^{O(T)}$ choices of dropped blocks and surviving sources. Some fixed pattern of red requirements thus has information $O(T^2)$, $T-14d$ active slots and at most $26T-364d-4k$ omissions. Require all triples between blocks and the four indicated triples per surviving source.

The first-price optimum costs at least $26sT$, so
$$
26sT\le 14Ad+s(26T-364d-4k)+O(T^2).
$$
Since $A=78s+w$, this gives $4k\le728d+14wd/s+O(1)=728d+O(1)$, proving (1). All estimates are independent of the choice of $H$ for fixed $\epsilon$. In particular no union bound over $H$ is needed.

## 4a. Twelve gains when the tags are available

In the setting of Sections 1–2 we can strengthen (1) to
$$
|\{B\in\mathcal J\setminus H:f_B(H)\ge\epsilon\}|
\le (182/3)|H|+o_\epsilon(T).
\tag{1a}
$$
We will put one pair into the first two slots and use each of the other twelve slots to complete it to a red triple. A uniform distribution on each coordinate up to a constant factor is essential. To obtain it we need a completion bound that survives deleting some vertices of the source.

**Robustness of the red completion bound.** In a source $B$ put $n=|V_B|$ and $d=n/r$. For every fixed $\nu>0$ there is a constant $\alpha>0$ such that, in any $W\subseteq V_B$ of size at least $(1-\alpha)n$, at most $\nu nd$ same-tag pairs in $W$ have fewer than $20d$ red completions in $W$.

Suppose otherwise, taking a sequence with $\alpha\to0$ and a fixed $\nu>0$ witnessing failure. All but $o(r)$ tags still have $(1+o(1))d$ vertices in $W$, and discarded tags contain only $o(nd)$ same-tag pairs. Thus for some fixed $0<\beta<1/4$, at least $\lfloor\beta r\rfloor$ of the remaining tags have at least $\beta d^2$ violating pairs each. As in [the tag proof](Tags.md#5-taking-two-vertices-from-a-clique), sample independently from each remaining tag restricted to $W$. Take one uniform vertex, except that in $\lfloor\beta r\rfloor$ designated tags, independently with small fixed probability $b>0$, take both endpoints of a uniform violating pair instead. Each vertex has inclusion probability at most $1.2/d$ for small $b$ depending on $\beta$. Each tag contributes at most two vertices.

For pairs between tags with $p(e)\ge 1/4$ in the notation of [Tags.md](Tags.md), delete one endpoint of each such selected pair. Only $o(nd)$ such pairs exist, by (1) there, so this costs $o(r)$ vertices in expectation. Apart from at most $2^{-T}\binom{|B|}3$ exceptions, every red triple has pair probabilities summing to at least $1-\delta_T$ in that argument. Red triples on three distinct tags without a deleted endpoint must be among the exceptions for large $T$. Their expected number is $O(2^{-T}n^3/d^3)=o(1)$ by independence across tags. Delete a vertex of each such triple too.

The [opposite score bound](Tags.md#3-a-random-graph-and-the-score-of-every-sampled-subset) still holds with high probability for every subset of the selected vertices. To check this without any assumption on the deletion rule, condition on the doubled tags. Each specified vertex in a single draw costs at most $O_\beta(1/d)$ in point probability and each specified ordered pair in a double draw at most $O_\beta(1/d^2)$, using uniform ordering. A prescribed subset of slots thus has likelihood ratio at most $(O_\beta(N/d))^T=2^{O_\beta(T\log T)}$ relative to a host injection on those slots. There are at most $T$ slots since $(1+\beta+o(1))r<T$. The union bound for a fixed positive score excess is unchanged. This applies uniformly for every choice of the doubled tags.

After deletion every red triple uses a doubled pair. Such a pair has fewer than $20d$ possible red completions in $W$, giving at most $24$ selected completions in expectation conditional on that pair. Thus the expected score in the units of (3) of Tags is at least
$$
r-o(r)+b\lfloor\beta r\rfloor(1-24/g),
$$
contradicting the high-probability upper bound $r+o(T)$ because $g\ge39$ and the score is bounded above by $T$ even on the exceptional event. This proves robustness.

**Filling the block.** Take $\nu=\epsilon/20$. Call a pair across different tags forbidden if $s_H(e)>\lambda_T$. By Section 3 there are only $o(nd)$ such pairs. Remove $o(n)$ vertices so every remaining vertex lies in only $o(d)$ forbidden pairs, by a slowly vanishing degree cutoff in units of $d$. We can also remove any further sufficiently small fixed fraction of vertices while keeping the conclusion of robustness. Take this fraction small enough that at least $\epsilon nd/3$ typical pairs directed to $H$ survive, since originally there were at least $(\epsilon-o(1))nd/2$ and each vertex lies in at most $(1+o(1))d$ same-tag pairs.

For at least $\epsilon nd/4$ of these surviving pairs, the remaining red neighborhood has size at least $20d$. Choose any such pair and then twelve successive red completions in distinct tags other than the pair's tag. Avoid forbidden pairs with all previously chosen entries. At each step at most twelve tags and $o(d)$ additional vertices are forbidden. Thus there are at least $6d$ choices per step for large $T$. Every pair among the fourteen positions has $s_H(e)\le\lambda_T$.

This gives at least $c_\epsilon n d^{13}$ ordered tuples even after the allowed deletions, for some constant $c_\epsilon>0$. Draw a small positive constant times $n$ disjoint tuples successively, uniformly among remaining choices at each step, and return one uniformly at random. Every coordinate has point probabilities $O_\epsilon(1/n)$ by disjointness, and each tuple has point probability $O_\epsilon(1/(n d^{13}))$. There is no need for individual pair marginals within this tuple.

Repeat Section 4 with one such tuple per source. Every pair of its positions is now a prescribed pair, so the first conflict estimate there applies to all of them. All other relevant pairs and triples still use independent draws. The likelihood cost per source relative to a uniform injection is at most $O_\epsilon(\log T)$ bits since $N/d=O(T^2)$. Retaining the twelve indicated red triples per surviving source replaces $4k$ by $12k$ in the comparison, giving $12k\le728d_{\rm drop}+O(1)$ with $d_{\rm drop}$ the number of dropped blocks. This proves (1a).


## 5. From a family estimate to a bound per destination

First the total mass of very small entries in the array $f$ satisfies
$$
\lim_{\rho\downarrow0}\limsup_{T\to\infty}
\frac1q\sum_{B\in\mathcal J}\sum_{D:f_{BD}<\rho}f_{BD}=0.
\tag{2}
$$
Otherwise along a subsequence with $\rho\to0$ at least $\gamma q$ rows each have at least $\gamma$ mass in these entries for some fixed $\gamma>0$. Put each destination in $H$ independently with a fixed small probability $p>0$. In each such row the selected small mass has expectation at least $p\gamma$ and variance at most $p\rho$. Thus with probability $1-o(1)$ it is at least $p\gamma/2$. The source itself stays out of $H$ independently with probability $1-p$ since $f_{BB}=0$. Taking expectations of (1a) with $\epsilon=p\gamma/2$ gives $(1-p-o(1))\gamma q\le(182/3)pq+o(T)$, impossible for small enough $p$.

Next fix $\rho>0$ and draw an arrow $B\to D$ whenever $f_{BD}\ge\rho$. Each source has at most $K=\lceil1/\rho\rceil$ arrows. Let $U$ be the set of destinations receiving at least 61 arrows and let $M$ be the number of arrows into $U$. Take $H$ by selecting each member of $U$ independently with probability $p$. For each arrow into $U$, with probability at least $p(1-p)^K$ its destination alone among the outgoing neighbors is selected and its source is unselected. These events are disjoint for distinct arrows with the same source. Hence (1a) with $\epsilon=\rho$ gives
$$
p(1-p)^K M\le(182/3)p|U|+o_\rho(T)
\le(182/183)pM+o_\rho(T).
$$
For fixed $\rho$ choose $p>0$ with $(1-p)^K>182/183$. It follows that $M=o_\rho(T)$. Remove those arrows. By (2) we can take $\rho$ tending to zero sufficiently slowly to lose only $o(q)$ total row mass, including all small entries. What remains has at most 60 sources per destination.

Each unit of row mass represents $(1+o(1))L^3/(2r)$ crossing triples, uniformly on the good parts. All other triples of the specified type together cost $o(e_{21}(Z))$ by [the tag theorem](Tags.md). This proves the claim.

## 6. A restriction without near equality

Return to the hypotheses of [Sparse.md, Section 1](Sparse.md#1-statement), **without any upper bound on the crossing count**. Take $\mathcal J$ to be $q-o(T)$ parts of size $(1+o(1))L$, as supplied by [the pair cover](PairCover.md), with uniform errors by taking tolerances to zero slowly. For fixed $0<\epsilon<1$ and **any** positive sequence $\lambda_T\to0$, the following holds uniformly over sets $H$ of parts.

Except for at most $182|H|+o_\epsilon(T)$ parts $B\in\mathcal J\setminus H$, at least
$$
(1-\epsilon)\frac{|B|^2}{2r}
$$
pairs in $B$ still have total blue completion fraction $s_H(e)>\lambda_T$ after excluding $H$. In particular, if all crossing triples from a collection of sources outside $H$ are directed to $H$, there can be at most $182|H|+o(T)$ such sources.

Indeed use $V_B=B$ and take every part failing the pair bound as a source. The graph in Section 3 now starts with the required edge upper bound by definition. The entire argument from the choice of $\alpha$ through Section 4 applies, proving the assertion. This form uses neither tags nor the notion of a typical pair.

There is also a direct statement about numbers of triples. For $|H|=o(T)$, at least
$$
(1-o(1))\frac{qL^3}{2r}
$$
blue triples still use exactly two parts **both outside** $H$. To see this, start the proof of [Sparse.md](Sparse.md#3-selecting-red-triples-without-concentrating-on-a-few-vertices) with the retained parts outside $H$, using only those parts for the representative draws. The only change to the proof is an extra $o(T)$ dropped blocks at the outset. For each fixed tolerance, the positive gain in that proof is bounded below by a fixed multiple of $T$, so the extra cost is negligible. The completion and graph calculations are then unchanged, with $q-o(T)$ parts.

For example, if $e_{21}(Z)$ is at most $C$ times the minimum leading count for a fixed $C\ge1$, a vanishing fraction of destination parts can receive at most a $1-1/C+o(1)$ fraction of it. This still leaves the case of many occupied destinations.


## 7. Scope

The conclusion does not preclude one distinct successor per source. [The exact case](OneTarget.md) shows how such a pattern relates to a different Ramsey problem. The arguments above are written proofs. [Lean](Erdos161Tags.lean) checks the finite optimization inequalities for four and twelve red triples and the numerical step for discarding overloaded destinations.
