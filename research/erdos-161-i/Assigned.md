# Overlap when each red triple is assigned to one pair

Use the [same hypotheses and notation](Common.md#1-results). The graph $G$ has density at most $K/t$ on $n\ge 2^{t^2}$ vertices. It covers every red triple, every 26-set has at least 572 blue triples, and there is no blue $t$-clique. Here $K\ge1$ is fixed and $t$ is sufficiently large. Remove the pairs of $G$ with at least $13n/14$ red completions, denoting these pairs by $F$. Assign every red triple avoiding $F$ to any one of its remaining graph pairs. Write $P$ for the graph of pairs receiving at least $\sqrt n$ assignments.

For a pair $e$ write $A_e$ for the set of third vertices giving a red triple **assigned to that pair**, and $B_e$ for all third vertices giving a blue triple. Both exclude its endpoints.

## 1. The result

For some $\gamma_K>0$ and all integers
$$
1\le h\le k,\qquad hk\le\gamma_K t^2/\log_2 t,
$$
there are disjoint sets $S,T$ of sizes $h,k$ for which $S\cup T$ is a clique of $P$ and
$$
\left|\bigcap_{x\in S,\ y\in T} A_{xy}\right|\ge\sqrt n,\qquad
\left|\bigcap_{x\in S,\ y\in T} B_{xy}\right|\ge\sqrt n .
$$
The two intersections are disjoint and lie outside $S\cup T$. In fact their sizes are each at least $n\,t^{-O_K(hk)}$.

For equal sides one may take $\lfloor\sqrt{\gamma_K}\,t/\sqrt{\log_2 t}\rfloor$ vertices on each side. A star can have $\lfloor\gamma_K t^2/\log_2 t\rfloor$ leaves. The overlap is simultaneous on **every crossing pair**. For pairs inside either side this result guarantees membership in $P$ only. See [the common-clique theorem](Common.md) for overlap on all pairs when the actual colors suffice.

## 2. Finding cliques inside large sets

Use [the packing estimate](Edges.md#2-finding-a-large-set-with-no-large-clique-of-heavy-pairs) to obtain $W$ of size $\Omega(n)$ with no $M$-clique of $F$, where $M=Ct^{40}$. By [the edge count](Edges.md#4-edges-carrying-substantial-assignments) at clique size two, we may choose an integer $d\ge1$ depending only on $K$ such that at least $n^2t^{-d}$ **ordered** pairs in $W$ each have at least $nt^{-d}$ assigned red completions. Let $H$ be the simple graph of these pairs, viewed on the whole host with all other vertices isolated. We have $H\subseteq P$, and each edge has at least $n/14-2\ge n/15$ blue completions.

We claim that every $V\subseteq W$ of size at least $n^{9/10}$ contains a $k$-clique of $P$. Take a uniform sample of $\lfloor n^{1/20}\rfloor$ vertices of $V$. At most $n^{5/2}$ red triples in the whole host avoid $F\cup P$, by counting assignments to pairs below threshold. The expected number of these in the sample is at most
$$
n^{5/2}(n^{1/20}/n^{9/10})^3=n^{-1/20}.
$$
Fix a sample with none. Color the pairs of the sample according to membership in $F$, membership in $P$, or neither. The first color has no $M$-clique and the third no $t$-clique, since the latter would be blue in triples.

The three-color graph Ramsey bound is
$$
R_2(M,k,t)\le\binom{M+k+t-3}{M-1,k-1,t-1}
\le (M+k+t)^{k+t}.
$$
For the first inequality use induction on the three targets. With any target one the bound is immediate. Otherwise split the neighbors at a vertex according to color and use the multinomial recurrence with the corresponding target reduced by one. For the second inequality list the positions of the second and third colors in a word with the prescribed counts. The base-two logarithm of this upper bound is $O((k+t)\log t)$, below $(\log_2 n)/21$ for small enough $\gamma_K$ and large $t$. Thus the sample contains a $k$-clique of $P$. This proves the claim uniformly, including for sets chosen after the next random steps.

## 3. Sampling common completions

Set $\gamma_0=1/(10000(d+1))$ and take $\gamma_K\le\gamma_0/12$, decreasing it if necessary for Section 2. Draw
$$
\ell=\left\lfloor\frac{\gamma_0\log_2 n}{h\log_2 t}\right\rfloor
$$
independent uniform vertices for red and the same number independently for blue, all with replacement. The quantity inside the floor is at least twelve, so $\ell$ is at least half that quantity.

Form the graph $L\subseteq H$ keeping an edge $e$ if all red draws are in $A_e$ and all blue draws are in $B_e$. Its ordered density $\rho=2|E(L)|/n^2$ satisfies
$$
\mathbb E\rho\ge t^{-d}(t^{-d}/15)^\ell
\ge t^{-(2d+1)\ell}
\ge n^{-1/(2000h)}.
$$
Since $0\le\rho\le1$, the probability that $\rho\ge n^{-1/(1000h)}$ is at least $n^{-1/(2000h)}-n^{-1/(1000h)}\ge n^{-1/100}$ for large $t$. Here $(\log n)/h$ tends uniformly to infinity.

**Finding both sides in a dense outcome.** For any such $L$, draw $20h$ independent uniform vertices of the whole host and let $U$ be their common neighborhood in $L$. Convexity gives
$$
\mathbb E |U|=\sum_v(\deg_L(v)/n)^{20h}\ge n\rho^{20h}\ge n^{0.98}.
$$
Call an $h$-set bad if it has fewer than $n^{9/10}$ common neighbors in $L$. Its probability of lying in $U$ is at most $n^{-2h}$. The expected number of bad sets in $U$ is therefore at most $n^{-h}$. Choose an outcome maximizing the difference between $|U|$ and that count. Deleting one point from each bad set leaves at least $n^{9/10}$ vertices, all in $W$.

Choose an $h$-clique $S$ of $P$ there by Section 2. Its common neighborhood in $L$ has size at least $n^{9/10}$ and lies in $W$. Apply Section 2 again to find a $k$-clique $T$ of $P$ in it. Simplicity gives disjointness. All crossing pairs lie in $L\subseteq P$, so the union is a clique of $P$.

**Counting the choices.** Consider the at most $n^{h+k}$ possible choices of $S,T$ forming a clique in $P$ with all crossing pairs in $H$. For a fixed choice write $p,q$ for the two intersection sizes in Section 1 divided by $n$. The probability that all crossing pairs survive in $L$ is exactly $(pq)^\ell$. By the lower bound on the probability of a dense outcome and the union bound, some choice satisfies
$$
(pq)^\ell\ge n^{-(h+k+1/100)}.
$$
Since both fractions are at most one, each is at least
$$
n^{-(h+k+1/100)/\ell}\ge t^{-6hk/\gamma_0}\ge n^{-1/2}.
$$
This proves the two estimates. The sampling and counting arguments here are written proofs.

## 4. A conditional limit for a prescribed clique

The [conditional construction](EdgeExample.md#1-claim) can be modified to illustrate the role of selecting the pairs. Assume that no constant $C$ gives $R_3(4,u)\le2^{Cu^2}$ for all sufficiently large $u$. Under this unproved hypothesis and for any fixed $K>1$, there are examples for arbitrarily large $t$ satisfying all fourteen tests with no blue $t$-clique, in which a designated clique $X$ of $P$ has the following properties.

* $|X|\ge2^{t^2}$ and every pair in $X$ has $\Omega_K(n)$ assigned red completions for **every** assignment.
* For every $t$-subset of $X$ the intersection of the ordinary red completion sets of all its pairs is empty. Even a triangle in $X$ has no common red witness outside $X$.

Here are details. Use [the batch and tag construction](EdgeExample.md#2-the-coloring) with $\delta=1/14$, $\epsilon=1/2$ and $D=1$ in its notation. The parameters $L,h,\theta,C_*$ in the rest of this section refer only to that construction. Increase $C_*$ to satisfy $C_*>(Lh+1)/\theta$, and put $t=C_*u$.

With probability tending to one the original coloring has **no blue clique of size $t-u$**. Indeed [the two matching estimates](EdgeExample.md#4-ruling-out-a-blue-clique-in-the-construction) still apply. The first leaves at least $t-u-Lhu>(1-\theta)t$ distinct tags in such a clique. Discarding groups using only one tag leaves at least $2\theta t$ tags, all in the same batch, a selection excluded by the second estimate.

Fix a group $A$ having at least half the other groups of its batch as outneighbors, and a tag $X$ in $A$. In the outgoing groups let $D_X$ consist of all vertices whose tags are missed by the corresponding retained matching from $X$. Their triples with any pair in $X$ are red. Before removing incident tags the outgoing groups contain at least $n/(3L)$ vertices for large $t$. The expected fraction lost is $p=t^{-\epsilon/2}$, so with probability tending to one less than half are lost. Fix an outcome with both the clique bound and $|D_X|\ge n/(6L)$.

Only change triples with two vertices in $X$ and a third vertex $z$ outside $X$. For $z\notin D_X$ make all of them blue. For each $z\in D_X$ independently partition $X$ into two classes by fair independent coin flips at its vertices. Keep $xx'z$ red exactly when $x,x'$ are separated. These are changes from red to blue only. All lower bounds for blue triples persist. A new blue $t$-clique could use fewer than $u$ vertices of $X$, since the coloring internal to this tag was unchanged. Removing them would leave a blue clique of size at least $t-u$ in the original coloring, which is impossible.

All within-tag pairs still have fewer than $13n/14$ red completions. For pairs in distinct tags in the same group, all their red completions outside the batch are unchanged, so they remain heavy. Every retained red triple $xx'z$ with $z\in D_X$ has just one graph pair, $xx'$, and is assigned to it. For a fixed pair its number of such assignments is binomial with parameters $|D_X|,1/2$. The probability it receives fewer than $|D_X|/4$ is at most
$$
2^{|D_X|/4}(3/4)^{|D_X|},
$$
by taking the expectation of two to the negative of that count. Summing over fewer than $n^2$ pairs gives $o(1)$. We may thus meet the assignment bound simultaneously for all pairs of $X$.

Each outside vertex now has a bipartite red link on $X$, so cannot complete all three pairs of a triangle there. Every $u$-subset of $X$ contains a red triple, and a common red witness in $X$ for all its pairs would extend that triple to a red four-clique inside the tag. This is also excluded. Thus even a $u$-subset has empty common red intersection. The example is conditional throughout.
