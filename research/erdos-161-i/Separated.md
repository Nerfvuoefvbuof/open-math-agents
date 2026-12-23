# Separated groups at the independence bound

## 1. Result

Use the [linear-family setup](Pairs.md#6-linearly-many-groups-using-the-sparse-cover). For fixed $K\ge1$, let $n\ge2^{t^2}$ and let a graph $G$ of density at most $K/t$ cover every red triple. Suppose every 26-set has at least 572 blue triples and there is no blue $t$-clique. Take fixed $h\ge2$. A family of groups is separated if no edge of $G$ joins two different groups.

Set aside red triples covered by edges with at least $(1-t^{-2})n$ red completions. Assign each other red triple to any one covering edge. Write $P_*$ for the graph of pairs receiving at least $\sqrt n$ assignments.

**Theorem.** There are at least
$$
(1-o(1))\,t/K
$$
separated groups of size $h$, each internally blue in triples and a clique of $P_*$. The earlier count was approximately $t/(hK)$. At the original cutoff $13n/14$ one obtains at least $(\beta^2-o(1))t/K$ such groups in the corresponding retained graph, where $\beta=95/602$.

We can also require, for every pair in any earlier group, that **all vertices of each later group give the same color** with that pair. The common color can vary with the pair and the later group. This property costs no change in the leading coefficient. Section 5 shows how to give many pairs large sets of later groups on which that color is blue.

Every transversal is blue. Taking more than one vertex from some groups introduces the conflicts counted in [the doubling criterion](Doubles.md). The number of groups alone gives no improvement over the usual independence bound for one blue set. It gives $h$ simultaneous choices at each position.

### The input about large subsets

For $P_*$ start in a set $W$ of size at least $(1-1014/t^2)n-13$. For the original cutoff use size at least $\beta n-13$. In either case every subset of $W$ of size at least $n^{9/10}$ contains a retained clique of any prescribed fixed order, by [the sampling and Ramsey argument](Pairs.md#finding-a-group-in-any-large-remainder). It contains such a clique internally blue as well. First request a clique of order the finite triple Ramsey number for red 26 against blue of the prescribed order, and use the 26-test to exclude the red outcome. Finiteness alone suffices, for example by successively stabilizing all pair colors to the future and applying ordinary finite graph Ramsey.

No other property of the internal coloring is needed in Sections 2–4. We may also impose an arbitrary partition into $\exp(O(t))$ classes at each stage and require the new group to lie in one class. For the stated color property classify candidate vertices by their colors against all the earlier internal pairs.

## 2. A weighted choice

Add loops to the adjacency matrix of $G$, calling the resulting symmetric zero-one matrix $B$. Use a probability distribution $\mu$ on the current vertices. Write
$$
(Tf)(i)=\sum_j B_{ij}\mu_j f(j),\qquad
d=T1,\qquad p=\sum_i\mu_i d_i.
$$
All inner products and norms below are in $L^2(\mu)$. Work on the support so that this is an ordinary finite-dimensional inner product space. For any nonnegative vector $w$ of masses put $e(w)=\sum_{i,j} B_{ij}w_iw_j$, so $p=e(\mu)$.

Always $p\ge1/(t-1)$. If two adjacent vertices have positive mass, move their combined mass to the endpoint with smaller interaction with the rest. This cannot increase $p$, since the loops and their edge charge the square of the combined mass regardless of the split. Continue to independent support. Its size is below $t$ because every red triple needs an edge. The sum of squared masses is then at least $1/(t-1)$.

Fix $0<\epsilon\le1/100$. Until $p>\epsilon$ we will select one group and replace $\mu$ by a probability distribution on its common nonneighbors, ensuring
$$
p_{\rm new}\le p+(1+20\epsilon)p^2,\qquad
\frac1{p_{\rm new}}\ge\frac1p-(1+20\epsilon). \tag{1}
$$
Here and below all constants may depend on $\epsilon,h,K$. The atoms will be at most $n^{-1+o(1)}$, as verified in Section 4.

First delete points of degree $d_i>2p$ one at a time and normalize, updating $p$. Removing mass $a$ gives
$$
p'=\frac{p-2ad_i+a^2}{(1-a)^2}\le (1-a)p
$$
since $a\le p$ by the small-atom bound. Thus this preliminary operation only improves the reciprocal. Its total surviving mass is at least $1/t$, since $p$ stays above $1/(t-1)$ and starts at most one. This argument applies to each prefix of the deletion process. Now $d_i\le2p$ throughout the current support.

For $x$ let $v_x(i)=B_{xi}$. Consider the score
$$
d_x^2-2(Td)(x)+2p d_x .
$$
Its mean over $x\sim\mu$ is $2p^2-\sum_x\mu_x d_x^2\le p^2$. It is bounded below by $-4p^2$, since $(Td)(x)\le 2p d_x$. Hence at least $\epsilon/(5+\epsilon)$ of the mass has score at most $(1+\epsilon)p^2$.

### Putting similar neighborhood vectors together

Choose a small constant $\eta>0$ to be specified. Among the points of low score we can form $\exp(O_\eta(t))$ classes such that within each class
$$
\|T(v_x-v_y)\|_2\le\eta p^{3/2}. \tag{2}
$$
In fact the symmetric operator in weighted coordinates has matrix $\sqrt{\mu_i}B_{ij}\sqrt{\mu_j}$. The sum of squares of its eigenvalues is $p$ since $B_{ij}^2=B_{ij}$. Its norm is at most $2p$, by bounding the absolute quadratic form with $2|f_i f_j|\le f_i^2+f_j^2$. Project onto the eigenspaces with absolute eigenvalue at least $\eta p/10$. Their dimension is at most $100/(\eta^2p)=O_\eta(t)$. The vectors $v_x$ have norm at most $\sqrt{2p}$. Partition their projections into cells of diameter at most $\eta\sqrt p/4$, using a maximal separated net of radius $\eta\sqrt p/8$. Disjoint balls of half that radius and volume comparison give the stated number of cells. The projected contribution to (2) is at most $\eta p^{3/2}/2$ and the remaining contribution at most $2\sqrt{2p}\,\eta p/10$.

Intersect these cells with the optional partition of Section 1 and take a cell of largest low-score mass. By the atom bound it has at least $n^{1-o(1)}$ points, since $\log_2 n\ge t^2$. Inside it choose an internally blue retained clique $S$ of sufficiently large **constant** size. This supplies the possible endpoints for the new group.

## 3. Controlling correlations inside the cell

Let $x$ now be uniform on $S$, and set
$$
q_i=\mathbb E v_x(i),\qquad
C_{ij}=\mathbb E[v_x(i)v_x(j)]-q_i q_j .
$$
We can pass to a constant fraction of $S$, recomputing these quantities, to arrange
$$
\sum_j\mu_j C_{ij}^2\le \delta p\quad\text{for every }i, \tag{3}
$$
where $\delta>0$ is any sufficiently small fixed constant.

Indeed, when a row violates (3), split by $v_x(i)$. Both classes have positive proportions $q_i$ and $1-q_i$. The average increase in $\|q\|_2^2$ after conditioning is
$$
\frac{\sum_j\mu_j C_{ij}^2}{q_i(1-q_i)}>\delta p.
$$
This follows by writing the two new means as $q+C_{i\cdot}/q_i$ and $q-C_{i\cdot}/(1-q_i)$. All squared norms of means are at most $2p$ by convexity. A child of proportion at least $\delta/4$ has gain at least $\delta p/2$. Otherwise each child contributes less than $\delta p/2$ to the average gain. Take such a child each time. There are at most $4/\delta$ steps, so the initial fixed size of $S$ can leave as many choices as needed.

The quantity needed for the graph is
$$
A=\sum_{i,j}\mu_i\mu_j B_{ij}|C_{ij}|.
$$
We claim
$$
A\le \left(8\eta+4\sqrt{2\delta}/\eta\right)p^2. \tag{4}
$$
Fix $x_0\in S$ and put $D=\{i:(Tv_{x_0})(i)\ge\eta p\}$. Its mass is at most $4p/\eta$, since $\langle 1,Tv_{x_0}\rangle=\langle d,v_{x_0}\rangle\le4p^2$. On $D$, Cauchy–Schwarz and (3) bound each row sum $\sum_j\mu_j B_{ij}|C_{ij}|$ by $\sqrt{2\delta}\,p$.

Outside $D$ use $|C_{ij}|\le\mathbb E[v_x(i)v_x(j)]+q_i q_j$. For $f=v_x$ or $q$, we have $\langle1,f\rangle\le2p$, $\|f\|_2\le\sqrt{2p}$, and $\|T(f-v_{x_0})\|_2\le\eta p^{3/2}$ by (2) and averaging. Hence
$$
\sum_{i\notin D}\mu_i f_i(Tf)(i)
\le 2p\cdot\eta p+\sqrt{2p}\,\eta p^{3/2}\le4\eta p^2 .
$$
Applying this to both terms proves (4). Choose $\eta$ small and then $\delta$ small enough that $h\epsilon^{-2(h-1)}A\le\epsilon p^2$. All choices are independent of $t$.

## 4. Reweighting the common nonneighbors

Draw $h$ points $x_1,\ldots,x_h$ independently and uniformly from the refined $S$. Put $u_i=1-q_i$, and let $I_i$ indicate that $i$ is nonadjacent to every drawn point in the looped matrix. Use the unnormalized masses
$$
w_i=\begin{cases}
\mu_i I_i/u_i^{h-1}&u_i\ge\epsilon,\\
0&u_i<\epsilon .
\end{cases}
\qquad L=\sum_i w_i .
$$
The power $h-1$ compensates for having selected $h$ vertices. Indeed $\mathbb E I_i=u_i^h$, so the expected mass before the cutoff would be the survival probability for **one** vertex times $\mu_i$. Let $\bar d=\mathbb E d_x\le 2p$. Since $\sum_i\mu_i q_i=\bar d$, the cutoff discards at most $4p$ of the original mass, with expected loss at most $4\epsilon p$. Thus
$$
\mathbb E L\ge 1-\bar d-4\epsilon p.
$$

For one draw the joint survival probability of $i,j$ is $\pi_{ij}=u_i u_j+C_{ij}$. For $u_i,u_j\ge\epsilon$ we have
$$
\frac{\pi_{ij}^h}{(u_i u_j)^{h-1}}
\le \pi_{ij}+h\epsilon^{-2(h-1)}|C_{ij}|.
$$
This follows by factoring the difference of the $(h-1)$st powers of two numbers in $[0,1]$. Apply (4), use the low score of every candidate, and use $\langle v_x,Tv_x\rangle\le d_x^2$. We get
$$
\begin{aligned}
\mathbb E e(w)&\le\sum_{i,j}\mu_i\mu_j B_{ij}\pi_{ij}+\epsilon p^2\\
&\le p-2\mathbb E (Td)(x)+\mathbb E d_x^2+\epsilon p^2\\
&\le p-2p\bar d+(1+2\epsilon)p^2 .
\end{aligned}
$$
With $z=p+(1+20\epsilon)p^2$, convexity now yields
$$
\mathbb E[e(w)-zL^2]\le
p-2p\bar d+(1+2\epsilon)p^2-z(1-\bar d-4\epsilon p)^2
\le-\epsilon p^2.
$$
For the last inequality use $(1-y)^2\ge1-2y$, $\bar d+4\epsilon p\le3p$ and $p\le\epsilon\le1/100$.

**Avoiding collisions.** Uniformly in the draws,
$$
\sum_i|w_i-\mu_i|\le C_{\epsilon,h}p .
$$
The removed mass is at most $2hp+4p$ by the degree and cutoff bounds. The inflation on the remaining points is bounded by a constant times $\sum_i\mu_i q_i$, since $u^{-(h-1)}-1\le C_{\epsilon,h}(1-u)$ on $[\epsilon,1]$. Expanding the quadratic form and using $\max_i d_i\le2p$ shows that $|e(w)-p|\le C'_{\epsilon,h}p^2$. Also $|L-1|=O_{\epsilon,h}(p)$, so $|e(w)-zL^2|\le C''_{\epsilon,h}p^2$. The collision probability is at most $\binom h2/|S|$. Choose the final size of $S$ so large that the contribution from collisions in absolute value is less than $\epsilon p^2/2$. There is a distinct draw with $e(w)-zL^2<0$, hence $L>0$.

Use $w/L$ as the next distribution. For definiteness run the procedure only while $p$ is below a fixed $p_0\le\epsilon$ small enough that $L\ge1/2$ by the uniform bound. This gives (1), using $1/(p+cp^2)\ge1/p-c$ for $c\ge0$. The loop convention removes the drawn vertices themselves.

### Iterating the estimate

Start with uniform mass on $W$, so
$$
p_{\rm initial}\le\frac{|W|+Kn^2/t}{|W|^2}.
$$
At each step the largest atom grows by at most $2t\epsilon^{-(h-1)}$, including the preliminary pruning. For the first $t$ steps the largest atom is therefore at most $|W|^{-1}\exp(O_{\epsilon,h}(t\log t))=n^{-1+o(1)}$. The same bound holds during pruning by the prefix argument in Section 2. This justifies the small-atom estimates inductively. Completing $t$ steps would give a blue $t$-clique by choosing one point per group. Otherwise we end with $p>p_0$, so the number of steps is at least
$$
\frac{1/p_{\rm initial}-1/p_0}{1+20\epsilon}.
$$
Each new group is separated from every previous group because the support is inside their common nonneighbors. The estimates on $|W|$ now give Section 1 by taking the fixed $\epsilon$ arbitrarily small and then $t$ sufficiently large.

## 5. One double with many choices of representatives

Here is a simultaneous refinement for $h=2$. Given any fixed $0<\xi<1$, the family can have at least $(1-\xi)t/K$ pairs at the cutoff $1-t^{-2}$ and include at least $c_{K,\xi}t$ distinguished pairs. **For each distinguished pair, take both endpoints together with any one representative from each of at least $c_{K,\xi}t$ other pairs. Every such choice is blue.** The other pairs can depend on the distinguished pair. Only one distinguished pair is taken in full at a time.

Choose a small constant $\gamma>0$ with $\gamma<1/1000$ and $(1-4\gamma)^2>1-\xi/2$. Work in $W$ for $P_*$, removing points of global $G$-degree greater than $Kn/(\gamma t)$. This costs at most $\gamma n$. We will first pick two lists of $\lfloor\gamma^2 t/(10K)\rfloor$ pairs each. After every choice delete the closed $G$-neighborhoods of both endpoints. Over both lists this costs less than $\gamma n$ for large $t$.

For the first list use the intersection with the original packing set $W'$ for cutoff $13n/14$, of size at least $(95/602)n-13$. Removals leave a positive fraction of the host there. In any remaining subset of size at least $n^{9/10}$ there is an edge of $P_*$ with at least $n/14-2$ blue completions. To see this, take a clean sample as in [the earlier group argument](Pairs.md#finding-a-group-in-any-large-remainder), using the pairs heavy at $1-t^{-2}$ and the retained pairs $P_*$. Classify sampled pairs first as heavy at $13n/14$, next as retained in $P_*$ and outside that heavy class, and finally as neither. A clique of order $t$ of the last kind is blue by cleanliness, since the first class includes the edges heavy at $1-t^{-2}$. The first class avoids a clique of order $Ct^{40}$ on $W'$. The three-color graph Ramsey estimate therefore supplies the desired edge. To preserve the ordering condition, first partition by colors against the already chosen pairs and use a largest cell for this sample. Its size is at least $n^{1-o(1)}$, which suffices for exactly the same sampling estimate. These first-list pairs will be distinguished.

For the second list, use the entire surviving portion of $W$ after the degree and neighborhood deletions. Partition it by the vector of colors given to all previously chosen pairs, including any pairs already chosen for the second list. Ignore cells smaller than $n^{9/10}$. Their combined size is $o(n)$ since there are $\exp(O(t))$ cells. Choose a remaining cell randomly in proportion to its size and select any $P_*$ pair inside it. Both endpoints give identical colors to each first-list pair. Repeat after the neighborhood deletions. For every fixed first-list pair and at every step, conditionally on the past, the chance that both endpoints give blue is at least $1/20$. Indeed at least $n/14-2$ vertices gave blue initially and at most $2\gamma n+o(n)$ have been lost or ignored.

For $l$ steps let $X$ count the successes for one distinguished pair. Successive conditioning gives $\mathbb E 2^{-X}\le(39/40)^l$. The probability of fewer than $l/40$ successes is at most $(2^{1/40}39/40)^l$, exponentially small. A union bound over the distinguished pairs gives both lists simultaneously. Any three representatives from different pairs give blue automatically, and all triples containing the distinguished double are blue by the choice of its successful pairs.

Finally apply Sections 2–4 to the surviving set, which has at least $(1-4\gamma)n$ points. With sufficiently small fixed $\epsilon$ this gives at least $(1-\xi)t/K$ additional pairs. The earlier color vectors can be included in the optional partition, so the uniformity from earlier pairs to later groups is retained.

## 6. Scope and checks

The [Lean file](Erdos161Doubles.lean) checks the scalar estimates for deleting a heavy atom, the score mean, conditioning gain, the strict margin before removing collisions, and the reciprocal step. The spectral partition, selection of the groups, simultaneous refinement and asymptotic arguments are written proofs.

The [conditional tournament example](Doubles.md#6-why-a-proof-using-all-the-groups-faces-a-barrier) shows the limitation of the one-double statement. A chosen pair can be compatible with linearly many groups and still require dropping too many others. The full [local Ramsey question](Cover.md#1-statements-and-quantifiers) remains unresolved.
