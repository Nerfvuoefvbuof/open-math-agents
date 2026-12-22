# Large local obstructions in both colors across consecutive scales

**Written result for Erdős 161(i).** The [criterion across scales](Local.md#4-an-equivalent-bound-across-scales) asks for a bound on a sum in one color. One might hope that each summand decays as a fixed negative power of the scale, perhaps after passing to a large subset. We give a counterexample to that stronger estimate, even if the color can change at every scale.

Let $t$ be even and put $L=\lceil\log_2t\rceil$. On a vertex set $W$ use all injections of $[t]$ into $W$. For $S\subseteq[t]$ and $F\subseteq\binom S3$, let $p_W(F)$ be the proportion of injections giving every triple of $F$ a specified color. Write $m(S,F)=\binom{|S|}3-|F|$. For an integer $a\ge16$ define

$$
D(s)=\min_{S,F:\,p_W(F)>0}
\left(a t^2(t-|S|)+\log_2\frac1{p_W(F)}+s\,m(S,F)\right).
$$

At any minimizer write $m_s=m(S,F)$ and let $q_s$ be the expected number of local obstructions as in the criterion. We use only the [local estimate](Local.md#3-fewer-omissions-allow-stronger-bias) $q_s\ge3m_s/4$ for $s\ge6$.

**Theorem.** There are absolute constants $c_0,c_1>0$ such that for every sufficiently large even $t$ and every $N\ge2^{100t^2}$ there is a triple coloring on $N$ vertices with the following property. On every $W$ of size at least $2^{95t^2}\log_2 N$, in both colors, for every integer $a\ge16$ and every minimizer at every scale

$$
s=6\cdot2^\ell,\qquad \ell=0,1,2,\ldots,\qquad s\le c_0t/L^2,
$$

we have

$$
s\,q_s\ge c_1t^3/L^2.
$$

In particular, for $N=2^{t^3}$ this covers every subset of size at least $2^{100t^2}$. The sum over the indicated scales is at least a constant times $t^3/L$ in each color. This is consistent with the $O(t^3)$ bound needed for the endpoint. The result rules out a uniform upper bound $Ct^3/s^\epsilon$ on the individual terms for any fixed $C,\epsilon>0$.

## 1. Pair labels and a table of bits

We use several possible numbers of roles for the vertices of a clique. More roles cost more bits of probability but lead to fewer omitted triples. Set

$$
r_j=L^2 2^j,\quad 0\le j\le J,\qquad
c=2^{-200},\quad u=c/L^2,\quad c_j=(j+1)u,
$$

where $J$ is maximal with $r_J\le t/16$.

For each $j$ choose a symmetric table $\chi_j$ of bits on pairs of distinct roles in $[r_j]$. On the product of any two sets of $h=1000L$ roles, each bit must occur on at least $h^2/3$ ordered pairs. The sets may overlap and the diagonal counts toward neither bit. To see existence, use independent fair bits on unordered pairs. The mean for each bit is at least $(h^2-h)/2$, and changing one bit changes the count by at most two. The sum of squared change bounds is at most $4h^2$. The bounded differences inequality gives failure probability at most $\exp(-h^2/100)$ per bit and product for large $h$. There are at most $2t^{2h}$ choices per table, so the union bound suffices.

Independently label every unordered vertex pair. For each $j$ give the pair type $R_j$ with probability $2^{-2tc_j}$ and type $B_j$ with the same probability. Assign distinct roles uniformly to its two endpoints from $[r_j]$. Its bit is the table entry of the two roles. The remaining probability gives a neutral pair with bit zero. The sum of the nonneutral probabilities is at most $2(J+1)2^{-2tu}=o(1)$.

Force a triple red in either of the following cases.

* All three pairs have type $R_j$ for one $j$, and at each vertex its two incident pairs assign it the same role.
* Two pairs have type $B_j$ for one $j$ and give the same ordered pair of roles when read from their common endpoint. The opposite pair has bit different from their common bit.

Force blue by interchanging $R$ and $B$. The first rule uses three distinct vertex roles, so the two equal ordered pairs of roles required by the opposite second rule are impossible. The two second rules cannot both apply, since each needs two edges of its own type. Assign independent fair coins to all triples, independent also of the labels, and use them where neither color is forced.

The second rule is important. Repeating a role at two vertices can force the opposite color with many third vertices. The bits prevent this rule alone from forcing nearly all triples in a large set.

## 2. What nearly complete forcing implies

Call any pair of type $R_j$ an R-pair. In this section a triple is exceptional if it is **not forced red**, regardless of its final color.

**Lemma.** Suppose that on $d$ vertices, $t/2\le d\le t$, at most $\delta d^3$ triples are exceptional, where $0\le\delta\le10^{-50}/L$. Then for some $j$ all but at most $10^{15}\delta d^2$ pairs have type $R_j$, and at least $10^{-3}d^3/r_j$ triples are forced blue.

**Proof.** First consider any subset $U$ of size $v\ge d/500$ with at most $\beta v^2$ non-R pairs, where $\beta\le10^{-4}$. Put $\Delta=\delta(d/v)^3$, so there are at most $\Delta v^3$ exceptional triples inside $U$.

Discard vertices with more than $0.04v$ non-R neighbors in $U$, at most $50\beta v$ vertices. At each remaining $x$, group the R-pairs from $x$ into $U$ by index $j$ and role at $x$. Let $D_x$ be their total number and $M_x$ the size of a largest group. Mark the pairs outside that group at $x$. Two R-pairs in different groups at $x$ give an exceptional triple, and the number of such unordered pairs of neighbors is at least $D_x(D_x-M_x)/2$. Since $D_x\ge0.95v$, the total number of marks is at most $7\Delta v^2$, counting each exceptional triple at most three times.

Discard any further vertex incident with more than $0.01v$ marks at either endpoint combined. At most $1400\Delta v$ vertices are lost. The remaining set $V$ has size at least $(1-50\beta-1400\Delta)v\ge0.99v$. Call an R-pair inside $V$ consistent if neither endpoint marked it. Each vertex has at least $0.93v$ consistent neighbors in $V$. Thus the graph of consistent pairs is connected. Its edges have one common index $j$, since the largest groups at their endpoints must have that index. Assign each vertex its role from its largest group.

Two vertices of equal assigned role have at least $0.86v$ common consistent neighbors. Every resulting triple is exceptional. Indeed the pair joining the equal roles cannot be compatible with them, and two R-pairs already exclude the second red rule. Thus there are at most $4\Delta v^2$ equal-role pairs. The distribution $\mu$ of roles on $V$ satisfies

$$
\sum_i\mu_i^2\le 10\Delta+2/v.
$$

**Both bits are frequent.** For at least $0.9|V|$ vertices, each bit occurs with at least $0.25|V|$ partners in the table of assigned roles. To prove this, take any subset of at least $0.05|V|$ vertices and let $\nu$ be its role distribution. Then $\sum_i\nu_i^2\le400\sum_i\mu_i^2$. For large $t$ both sums of squares are below $10^{-7}/L$, since $\Delta\le500^3\delta$ and $v\ge t/1000$. In each distribution remove atoms larger than $1/(2h)$. Their total mass is at most $2h\cdot10^{-7}/L=0.0002$. After normalization every atom is at most $1/h$. Any probability vector with this cap is a convex combination of uniform distributions on $h$-sets. Indeed an extreme point cannot have two entries strictly between zero and $1/h$, since they can be perturbed in opposite directions, and the sum condition excludes just one such entry. The table property now gives each bit probability at least $(1-0.0002)^2/3>0.3$ under $\nu\times\mu$. Taking the subset of vertices deficient in either fixed bit proves the claim.

At each of these vertices at most $0.07v$ partners in $V$ are lost by requiring consistency. Consequently each bit occurs on more than $0.05v^2$ actual unordered pairs of $U$.

**Removing the assumption on R-pairs.** No subset $U$ of size $v\ge d/500$ can have all but $10^{-5}v^2$ pairs of one bit. Otherwise at most $(10^{-5}+\Delta)v^3$ triples in it are exceptional or have unequal bits. Every other triple must have three R-pairs, by the forcing rules. Each non-R pair belongs to $v-2$ triples, so the number of non-R pairs would be at most $3(10^{-5}+\Delta)v^3/(v-2)\le10^{-4}v^2$. The preceding argument would give both bits on more than $0.05v^2$ pairs, a contradiction.

On the full $d$ vertices set aside those incident with more than $10^{-12}d^2$ exceptional triples, at most $3\cdot10^{12}\delta d$ vertices. Each remaining vertex has fewer than $d/100$ non-R neighbors. Otherwise choose at least $d/200$ of them with one common bit on their pairs to this vertex. For a forced red triple the pair between two such neighbors must have the opposite bit. There are at most $10^{-12}d^2$ exceptions, contradicting the preceding paragraph. Every non-R pair between two remaining vertices now forms an exceptional triple with at least $0.9d$ common R-neighbors. Each such triple has only one non-R pair. Counting these triples and the pairs incident with set-aside vertices gives at most $4\cdot10^{12}\delta d^2$ non-R pairs overall.

Apply the first argument to the full set with $\beta=4\cdot10^{12}\delta$ and $\Delta=\delta$. Pairs incident with discarded vertices, non-R pairs and marked pairs together account for at most $(51\beta+1407\delta)d^2\le10^{15}\delta d^2$ pairs. All others have type $R_j$ for one $j$.

Among the vertices with both bits frequent there are at least $0.85d$ vertices. By Cauchy–Schwarz they give at least

$$
\tfrac12\left((0.85d)^2/r_j-d\right)\ge0.25d^2/r_j
$$

equal-role pairs, using $r_j\le d/8$. For each such pair $y,z$, take partners of $y$ with table bit opposite to the actual bit of $yz$. The table bit to $z$ is the same because their roles agree. At least $0.25|V|-2(0.07d)>0.1d$ partners are consistent with both. Each gives a forced blue triple by the second blue rule. Counting each triple at most three times gives the lemma. $\square$

## 3. Two estimates uniform over large subsets

Put $z=\log_2 N$. Write $p(F)$ for the probability of satisfying $F$ in a specified color on any fixed injection before the random coloring is chosen. With probability tending to one as $t$ increases, uniformly in $N$, the following hold simultaneously.

1. For every $W$ of size $m\ge2^{95t^2}z$, every $F$ and both colors, $p_W(F)\le2p(F)$.
2. Between any two disjoint sets of size at least $2^{t^2}z$, each specified pair label, including endpoint roles in the indicated order, has density at least half its probability.

For the first estimate, fix $W,F$ and the color. Sample $T=\lceil mt^4z\rceil$ independent uniform injections into $W$ with replacement, independently of the coloring. After each injection expose all internal labels and triple coins, including unused coins. Mark all vertex pairs in that injection. For the next injection let $b$ be the largest size of a matching of previously marked pairs on its vertices. Conditional on the past, for each $i\ge1$,

$$
\Pr(b\ge i)\le
\left(\frac{t^2\cdot2T\binom t2}{(m-t)^2}\right)^i
\le (8t^8 z/m)^i .
$$

Indeed choose the pairs of positions and their ordered images among the marked pairs. The $2i$ distinct specified images cost a factor at most $(m-t)^{-2i}$.

For a fixed next injection with $b=i$, the endpoints of a maximum matching meet every previously marked pair in it. Thus at most $2it$ of its labels and at most $2it^2$ of its coins have been exposed. Every positive label probability is at least $2^{-3t}$ for large $t$, since $c_j\le1$ and there are at most $t^2$ ordered role choices. The exposed values on the new injection have joint probability at least $2^{-8it^2}$ under a fresh draw. All its other variables retain their independent laws because the injections were sampled independently of them. Conditioning on the exposed values can therefore increase its success probability to at most $2^{8it^2}p(F)$. Averaging over the next injection gives an upper bound

$$
p(F)\left(1+\sum_{i\ge1}(2^{8t^2}8t^8z/m)^i\right)\le \tfrac32 p(F).
$$

The probability all $T$ samples succeed is $\mathbb E[p_W(F)^T]$, so for $p(F)>0$ the probability of $p_W(F)>2p(F)$ is at most $(3/4)^T$. If $p(F)=0$ success is impossible. For each $m$ there are at most $2^{mz}$ subsets and $2^{1+\binom t3}$ choices of color and family. Since $T\ge mt^4 z$, the union bound summed over $m$ tends to zero.

For the second estimate, a label of probability $\pi$ between sets of sizes $x,y$ has lower tail at most $\exp(-\pi xy/8)$ by the binomial bound. Use $\pi\ge2^{-3t}$, $xy\ge2^{t^2}z(x+y)/2$, at most $2^{z(x+y)}$ choices of sets and $O(t^2 L)$ labels. Summing the resulting geometric bounds proves the estimate.

Fix a realization satisfying both conclusions.

## 4. Cost at each scale

All estimates below apply on every allowed $W$ and to either color. Use red for the proof. All constants in the error terms are absolute.

**Upper bound.** For each $j$, distribute the $t$ positions as evenly as possible among the $r_j$ roles. Keep all positions active. Omit just those triples with a repeated role. The number of equal-role pairs is at most $t^2/(2r_j)$ since each position has at most $t/r_j$ partners of its role. Thus at most $t^3/r_j$ triples are omitted. Prescribe $R_j$ with the assigned roles on every pair of positions of different roles, forcing all kept triples red.

To count injections, split $W$ into $t$ parts of size at least $m/(2t)$ and choose one vertex from each in order. For each required pair to a later part keep at least a fraction $\rho=2^{-2tc_j}/(2r_j^2)$ of the current candidates in that part with the prescribed label. All candidate sets have size at least $m\rho^t/(2t)>2t\cdot2^{t^2}z$, since $\rho\ge2^{-3t}$ for large $t$. For each later part fewer than $2^{t^2}z$ current choices can fail its requirement, by the second estimate of Section 3. Thus at least half the current candidates can be chosen. Each prescribed pair costs a factor $\rho$ in the product of these lower bounds. Dividing by at most $m^t$ injections gives

$$
p_W(F)\ge (4t)^{-t}\rho^{\binom t2},
\qquad
\frac{D(s)}{t^3}\le c_j+\frac{s}{r_j}+O\left(\frac{\log t}{t}\right).
\tag{1}
$$

Take $s=6\cdot2^\ell$, $H=204$ and $\ell+H\le J$. Substituting $j=\ell+H$ in (1), using $6\cdot2^{-H}<c$, gives

$$
D(s)/t^3\le(\ell+H+2)u\le 2c/L .
\tag{2}
$$

**Lower bound.** Choose any minimizer $S,F$, put $d=|S|$ and $m_s=m(S,F)$. Expose just the labels on the pairs of $S$ in the random experiment defining $p(F)$. There are at most $2^{O(t^2\log t)}$ possible assignments. Any assignment forcing blue on a member of $F$ contributes zero. For a remaining assignment let $e_j$ count all its pairs of type $R_j$ or $B_j$, and $w$ the number of unforced triples in $F$. The probability of this assignment and success is at most $2^{-2t\sum_j c_je_j-w}$ by independence of the remaining coins. Take an assignment with largest contribution. By the first estimate of Section 3,

$$
D(s)\ge a t^2(t-d)+s m_s+2t\sum_j c_j e_j+w-O(t^2\log t).
\tag{3}
$$

By (2) the four nonnegative terms together are at most $3ct^3/L$ for large $t$. Hence $d\ge (1-c/L)t$, and at most $m_s+w\le3ct^3/L$ triples on $S$ are exceptional. The lemma applies with $\delta=24c/L$. The resulting index $j$ satisfies

$$
e_j\ge\binom d2-10^{15}\delta d^2,\qquad
m_s\ge10^{-3}d^3/r_j\ge10^{-4}t^3/r_j,
$$

since every forced blue triple has to be omitted. In particular

$$
\frac{2t c_j e_j}{t^3}\ge
c_j\left(1-6\cdot10^{16}c/L-1/t\right).
$$

The loss here is less than $u/4$ for sufficiently large $t$, using $c_j\le2c/L$ and $c=2^{-200}$. The normalized error in (3) is also less than $u/4$. We obtain

$$
\frac{D(s)}{t^3}\ge
(j+1)u+\frac{6\cdot10^{-4}2^{\ell-j}}{L^2}-u/2
\ge(\ell+1/2)u.
\tag{4}
$$

For $j\ge\ell$ the first term already suffices before subtracting $u/2$. For $j<\ell$ use $2^{\ell-j}\ge\ell-j$ and $6\cdot10^{-4}\ge c$.

## 5. Passing from costs to obstructions

Put $P=H+4$. When $\ell+P+H\le J$, apply (4) at $2^P s$ and (2) at $s$. Evaluating any minimizer at $s$ also at the larger argument gives

$$
(2^P-1)s m_s\ge D(2^P s)-D(s)\ge ut^3 .
$$

Thus $s q_s\ge 3ct^3/(4(2^P-1)L^2)$. The condition on $\ell$ holds throughout the stated range with $c_0=2^{-420}$, since $2^J>t/(32L^2)$. This proves the theorem with $c_1=3c/(4(2^P-1))$. $\square$

## 6. What the same coloring can also do

We can require the following extra conclusions simultaneously. For clarity take $N=2^{t^3}$, $k=t/2$ and the full vertex set. All are consequences of additional events of probability tending to one in the same construction. They show that several ways of coupling the two colors are consistent with the large summands above.

**Both colors in all links.** Every link contains cliques of size $t^2$ in both colors inside every subset of the other vertices of size at least $N/(64k^2)$. This exceeds the sizes tested in [the common subset theorem](Pivots.md#1-what-holds-on-the-common-set).

To see this, the nonneutral probability $2\sum_j 2^{-2tc_j}$ is smaller than every fixed inverse power of $t$. By a binomial tail bound and a union bound over the $N$ vertices, every vertex has at most $N/t^6$ nonneutral neighbors with probability tending to one. For example, if the probability is $p$, with $h=\lceil N/t^6\rceil$ the probability of at least $h$ such neighbors at a particular vertex is at most $(eNp/h)^h$.

After fixing the labels, at a vertex $x$ restrict to its neutral neighbors. Every pair there gives an independent fair coin in the link, since at least two pairs of its triple are neutral. With probability tending to one, for every $x$ every subset of at least $2^{t^2}$ neutral neighbors has at least a quarter of its pairs in each color. For a fixed size $v$ the union bound costs at most $2N^{v+1}\exp(-\binom v2/8)$ by Hoeffding's inequality. The sum over $v\ge 2^{t^2}$ tends to zero.

Start with any allowed subset, discard the nonneutral neighbors and choose a desired color. Repeatedly choose a vertex of at least average degree in that color and keep its neighbors in the color. Each step retains at least one eighth of the current set while the estimate applies. We can take $t^2$ steps because $(N/(64k^2)-N/t^6)8^{-t^2}\ge 2^{t^2}$ for large $t$.

**Oppositely biased tests at shared pairs.** The graph and the four fixed tests in [Section 1 of the two sweeps](Sweeps.md#1-the-tests-and-the-result) can also exist here, with zero target fraction. We verify the stated properties of those tests and graph directly.

Partition the vertices as equally as possible into $q=4t^2$ classes. Let $G$ contain all pairs between classes. At least $N^t/2$ ordered $t$-tuples lie in distinct classes, by a union bound over the pairs of positions. For each pair of classes $A,B$ choose a third class $C$. For either bit $\beta$ and either target color use the following graph $H$, with no anchors.

* Between $A$ and $B$ take all pairs of bit $\beta$.
* Between $C$ and each of $A,B$ require one exact common ordered label, read from $C$. For a red target use type $R_0$, and for a blue target use $B_0$. In either case fix roles of table bit $1-\beta$.
* Include no other edges.

The two choices of bit exist in the table by Section 1. All triangles of $H$ have color opposite to the target by the collision rule. Each of its three pair requirements has probability at least $p_0=2^{-3t}$. With probability tending to one, in every such graph, every fixed pair from two of the three classes has at least $p_0^2 N/(4q)$ vertices of the third class meeting the other two requirements. This counts completions even before checking the fixed pair's own requirement. Indeed the trials at different third vertices are independent and their expectations sum to at least $p_0^2N/(2q)$. Also each base $A,B$ has at least $p_0N^2/(8q^2)$ pairs of the prescribed bit. Binomial tail bounds and a union bound over $O(q^2N^2)$ choices prove these claims.

Thus every edge in each graph is good, since $p_0^2/(4q)>\delta/8$ for the sweep parameter $\delta=2^{-72k^2-2}$. Each test has $U=L\ge p_0^3N^3/(32q^3)>\delta N^3$ and $J=0$. Each pair of $G$ has both tests as a base pair by taking its own bit. There are at most $2\binom q2$ tests per target. For the four-test statement take one blue-target graph and restrict to the order $A,B,C$. Each of its three pair bits is fixed, so choose the three respective red-target tests having those class pairs as bases. The count in just this order is already at least $p_0^3N^3/(32q^3)$.

**Support inside the same graph.** In fact the graph $G$ just constructed, complete between distinct classes, satisfies all three conclusions of [the common graph theorem](Core.md#1-statement) on the full vertex set. For the tests, use the same auxiliary graphs. All support edges lie in $G$, all target counts vanish, and all the size bounds exceed the weaker thresholds in that theorem. For a fixed edge of $G$, start an ordered $t$-tuple with that edge and successively choose vertices from unused classes. At each step at least $N/2$ vertices remain available. Thus at least $(N/2)^{t-2}$ ordered $t$-cliques contain the edge.

For any ordered edge $xy$ of $G$, exclude the class of $x$, the vertex $y$ and all nonneutral neighbors of $x$ or $y$. This leaves at least $N/2$ possible vertices $z$. Given the labels, the colors of $xyz$ on these choices are independent fair coins, regardless of the label of $xy$. A binomial bound and a union bound over at most $N^2$ edges ensure at least $N/8$ choices of each color at every ordered edge, with probability tending to one. Add this event to those required earlier. For either color, the corresponding choices of $z$ are neutral neighbors of $x$ outside its class. By the link estimate above, within them we can choose the other $r-1$ members of a clique of that color in the link at $x$, where $r=\lfloor k/\log_2 k\rfloor$. Including $y$ gives the required link clique inside the neighborhood of $x$ in $G$.

**Many full cliques.** Nevertheless, for each color at least a fraction $\tfrac12\,4^{-\binom t3}$ of the ordered injections are monochromatic in that color. In particular on the full vertex set **both** weighted sums from [the scale criterion](Local.md#4-an-equivalent-bound-across-scales) are at most $2(1+2\binom t3)$, by (5) of that note.

Here are the details of this last count. Use the independent coin on every triple, including those that are ultimately forced. For either color and every triad of ordered distinct triples cut out by three arbitrary pair tests, the coin count differs from half the triad size by at most $2^{-4t^2}N^3$ with probability tending to one, simultaneously. Indeed each independent coin can affect at most six terms, so the bounded differences inequality gives failure probability at most $2\exp(-2^{-8t^2}N^3/18)$ per test. There are at most $2^{3N^2}$ tests.

Fix the labels and coins satisfying these bounds. For a family $F$ of triples of positions, let $Z(F)$ count injections for which all pairs are neutral and the required coins in $F$ have the specified color. By the nonneutral degree bound, $Z(\varnothing)$ is at least half the injection count. For $e\notin F$, put $F_0=\{u\in F:u\cap e=\varnothing\}$. Fix the entries outside $e$. The requirements of $F$ and pair neutrality on the remaining entries give a triad. For every outside choice extendible for $F_0$, at least $N^3/2$ ways to fill $e$ satisfy the requirements for $F_0$. Indeed at each of three choices at most $t+tN/t^6$ vertices are excluded by distinctness and neutrality. Therefore

$$
Z(F\cup\{e\})\ge\tfrac12 Z(F)-2^{1-4t^2}Z(F_0).
$$

Induct on $|F|$ to obtain $Z(F\cup\{e\})\ge Z(F)/4$. At most $3\binom{t-1}{2}$ constraints were removed, so earlier induction steps give $Z(F_0)\le 4^{3\binom{t-1}{2}}Z(F)$. The error is at most $Z(F)/4$ for large $t$, including the case $F=F_0$. Multiplying the bounds gives the claim, since the actual coloring agrees with the coins on every all-neutral tuple.

Thus the shared-pair tests, large cliques in links, and the lower bound on many summands can coexist with a small total in each color. None of these lower bounds establishes the failure of the scale criterion.
