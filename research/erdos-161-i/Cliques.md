# A test using small red cliques

The [one-destination construction](OneTarget.md) has no blue crossings in its red region outside the designated successors. Here is a further exclusion in arbitrary colorings. It allows errors both outside the successors and on triples using three different parts. Its two-price version uses 16 vertices, or 15 for one long cycle. The unconditional conclusion concerns the abundance of cliques in a region. The Ramsey consequence in Section 4 has an additional hypothesis.

## 1. The restriction

Use the smaller size with both first-price optima omitting complete groups of fourteen. Use the [pair-cover partition](PairCover.md#1-result) in the red region, with $q=T/14$ parts. Retain $\mathcal J$ consisting of $q-o(T)$ parts of size $(1+o(1))L$ by taking the tolerance slowly to zero. In this note we do **not** assume the crossing count is near its minimum. For the two-price assertions also assume $h_{2s}=52T/5$ in **red**. Reverse the colors for the other region.

Give every retained part $B$ an arbitrary designated successor $\sigma(B)$ among the $q$ parts other than itself. For a pair $e$ in $B$ let
$$
w_B(e)=\sum_{D\in\mathcal J\setminus\{B,\sigma(B)\}}
\frac{|\{v\in D:e\cup\{v\}\ \text{is blue}\}|}{|D|}.
$$
Fix any constant $K_0\ge1$ and any $\lambda_T\to0$ with $\lambda_T\ge0$. For $l\in\{15,16,19\}$ call $B$ eligible at size $l$ if there exists a distribution on ordered red $l$-cliques in $B$ with all three properties below.

* Each individual coordinate has point probabilities at most $K_0/|B|$.
* Each ordered tuple has point probability at most $2^s/(|B|)_l$, where the denominator uses a falling factorial.
* The expectation of $\sum_e w_B(e)$ over the pairs of the clique is at most $\lambda_T$.

Thus the permitted cliques may be rare. They must be possible without concentrating any coordinate on a vanishing fraction of the part, and the specified successor must absorb nearly all their outside conflict in the indicated absolute units.

Let $m_l$ be the number of eligible parts, and $k_l$ the maximum number of them that can be chosen with no chosen part the successor of another chosen part. Then
$$
\begin{array}{ll}
m_{19}=o(q) & \text{at the first price},\\
k_{16}\le(212/835+o(1))q,\quad
m_{16}\le(636/835+o(1))q &\text{at both prices},\\
k_{15}\le(212/445+o(1))q &\text{at both prices}.
\end{array}
\tag{1}
$$
In particular, with both counts at least $(199/835-o(1))q$ parts must fail eligibility at size 16. If the assignment is one directed cycle, a path selection gives $k_{15}\ge(m_{15}-1)/2$, so at least $(21/445-o(1))q$ parts must fail eligibility even at size 15.

## 2. A competitor

Every induced subgraph of the undirected successor graph has at most as many edges as vertices, since each vertex supplies at most one arrow. Repeatedly choosing a vertex of degree at most two and removing it and its neighbors gives $k_l\ge m_l/3$. For the score comparison select $k=\min(k_l,\lfloor q/2\rfloor)$ eligible parts with no arrow between them. Leave $k$ other parts vacant, including all their successors, padding the list of vacancies as necessary. Leave vacant any other parts outside $\mathcal J$, at most $o(q)$ more.

Take a clique of size $l$ in each selected part according to its distribution. In the ordinary remaining parts take independent uniform injections of size $b=14$ for $l=19$ and $b=10$ for $l=15,16$. Draw independently across parts. This uses at most $T$ slots because $l\le2b$.

We can eliminate all crossing blue triples by dropping $o(q)$ more whole parts with probability tending to one. For triples using a pair from a selected clique, each outside coordinate has maximum point probability $O_{K_0}(1/L)$ and the successor is vacant. The expected number of errors of this type is at most $O_{K_0}(k\lambda_T)=o(q)$. For triples using at most one coordinate per selected clique apply the [pair cover](PairCover.md). Count marked pairs excluding pairs in a selected clique. Every relevant specified pair or triple of host vertices has probability at most $O_{K_0}(L^{-2})$ or $O_{K_0}(L^{-3})$ at any matching positions, by independence and the uniform ordinary injections. The parts determine possible slot assignments up to a constant. Thus the $O(L^2)$ marked pairs and $O(L^3)$ residual errors cost only $O_{K_0}(1)$ drops in expectation. Drop a part at each conflict and use Markov's inequality.

The surviving selected parts are red cliques, and all red requirements between surviving parts hold. Omit the triples inside ordinary parts. Some fixed such pattern has information at most
$$
sk+O(T\log T).
\tag{2}
$$
Indeed some fixed choice of dropped parts has probability at least $2^{-O(T)}$, since there are only $2^q$ choices. For any prescribed ordered values in the surviving parts ignore all drop conditions. The resulting upper bound on point probability relative to a uniform host injection is at most $2^{sk+O(T\log T)}$, by the second eligibility condition and $|B|=\Theta(N/T)$. The distribution on the surviving positions before filtering is a product, so no conditional independence after deletion is needed. This proves (2).

## 3. Comparing scores

Use score $Az-uh-I$ at price $u$, where $z$ counts occupied positions, $h$ counts omissions and $I$ is information. This is $AT$ minus cost. Divide by $s$ and use $A=78s+w$. The term from $w$ is $O(Tw/s)=o(1)$, and dropping $o(q)$ parts loses only $o(q)$ in the normalized score.

At the first price each ordinary part contributes $78\cdot14-\binom{14}3=728$ before information. For $l=19$ each selected part together with a vacancy contributes $78\cdot19$, an improvement of 26 over the two ordinary parts. Even after the information allowance of one per selected part in (2), we achieve at least
$$
728q+25k-o(q).
$$
The optimum has normalized score at most $728q+o(1)$ since $h_s=26T$. Thus $k=o(q)$ and $m_{19}=o(q)$.

At the second price each ordinary part contributes $78\cdot10-2\binom{10}3=540$. The improvement for a selected part and a vacancy, after information, is $78l-2\cdot540-1$, equal to 167 for $l=16$ and 89 for $l=15$. The minimum cost at $2s$ is at least $(26+52/5)sT$ by comparing that optimizer at $s$. Hence the normalized score is bounded above by
$$
(78-26-52/5)T+o(1)=(540+212/5)q+o(1).
$$
This proves (1) since both resulting bounds on $k/q$ are strictly below $1/2$, so the cap on $k$ is inactive for large $T$.

## 4. A consequence for the exact and approximate cases

Fix a constant $\gamma>0$. Suppose that in every retained $B$ there is a set $W_B\subseteq B$ of size at least $\gamma |B|$ on which every pair satisfies $w_B(e)=o(1)$ uniformly. This includes [the exact template](OneTarget.md#1-the-exact-template) with $W_B=B$. If
$$
R_3(l,t)\le2^{Ct^2}
$$
for all large $t$ with a fixed positive integer $C$, then for sufficiently large fixed admissible $a$ all such parts must be eligible, a contradiction for $l=16$ at both prices, for $l=15$ with one directed cycle at both prices, or for $l=19$ at the first price.

Indeed take $a>78l C$ and $n_*=2^{CT^2}$. Sample $n_*$ vertices in a uniform order in **any** subset $U\subseteq W_B$ of size at least $|W_B|/2$. If a blue $T$-clique occurs with probability at least $1/2$, a union bound gives blue clique density at least $1/(2n_*^T)$ in $U$. The full blue requirement costs at most $CT^3+O_\gamma(T\log T)<26sT$ in the host, impossible. Thus the sample contains a red $l$-clique with probability at least $1/2$ and the red clique density in $U$ is at least $1/(2n_*^l)$.

Greedily sample $\lfloor |W_B|/(2l)\rfloor$ disjoint ordered red cliques, uniformly among the remaining choices at each step, and take one uniformly at random with uniform order. This gives the coordinate bound for a fixed $K_0$ depending only on $\gamma,l$ by disjointness. It gives the ordered point bound because at every step the number of choices is at least
$$
\frac{(\lfloor |W_B|/2\rfloor)_l}{2n_*^l}\ge 2^{-s}(|B|)_l
$$
for large $T$. The sum of $w_B(e)$ over a clique is $o(1)$ by the assumption on $W_B$. This proves eligibility.

For the exact template used as an independent host hypothesis, one can also work with its own $q$ parts of size $\Theta(N/T)$ in place of the pair-cover partition if the crossing count is $O(N^3/T^3)$. The competitor argument above then needs no marked pairs. In Section 2 the expected number of crossing errors using at most one coordinate per selected clique is bounded directly by $O(N^3/T^3)O(L^{-3})=O(1)$.

The Ramsey assumptions here are conditional. Even for a single long directed cycle, there remains a gap between the construction assuming failure at $l=4$ and the sufficient bound at $l=15$. For more general colorings a sparse collection of pairs with additional destinations can prevent eligibility even if it accounts for a vanishing fraction of all crossing errors.

## 5. Verification

[Lean](Erdos161OneTarget.lean) checks the finite gains and the conversion of the 16-clique score to the bound on sources. The arguments about distributions, competitions and Ramsey numbers are written proofs.

