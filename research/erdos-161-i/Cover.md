# A Ramsey question equivalent to excluding sparse exact cycles at two prices

An arbitrary sparse exact cycle can be reduced to **one triple coloring and one graph on the same vertices**. The graph must have few edges and every red triple must contain one of them. Apart from ruling out a large blue clique, there are just fourteen local counts to check. A converse constructs cycles in both colors from a failure of this Ramsey bound. It uses no tournament or partition into tags.

The equivalence concerns the cost lower bounds. The Ramsey bound itself remains unproved. The converse does not specify the exact numbers of omissions of the winning patterns.

## 1. Statements and quantifiers

Write $H(v)=\binom v3$ and
$$
L(v)=\max\{0,39v-582,78v-1456\}.
$$

**Local Ramsey assertion.** For each fixed $K>0$ there exists $C>0$ such that the following holds for all sufficiently large $t$ and all $n\ge 2^{Ct^2}$. Color triples on $n$ vertices red or blue. Suppose a graph on the vertices has edge density at most $K/t$, and every red triple contains an edge of the graph. Then either there is a blue $t$-clique or some $v$-set, $15\le v\le28$, contains **fewer** than $L(v)$ blue triples.

| $v$ | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| $L(v)$ | 3 | 42 | 81 | 120 | 159 | 198 | 237 | 276 | 338 | 416 | 494 | 572 | 650 | 728 |

For the cycle use the [smaller test](Boundary.md#1-what-is-ruled-out-and-what-remains). Here $w=78j$ for positive odd $j$, $T=7(2^w-4)$, $q=T/14$ is even, $A=aT^2$, $s=(A-w)/78$, and $N\ge 2^A$. An admissible $a$ is an integer at least $2^{42}$ divisible by 78. Denote the minimum of
$$
A(T-z)+ph+I
$$
for target color $b$ at price $p$ by $D_b(p)$. There are $z\le T$ active slots, $h$ triples omitted among these slots, and $I$ is minus the base-two logarithm of the probability of satisfying all required triples under a uniform host injection. The corresponding maximum score is $AT-D_b(p)$.

A sparse exact red cycle has $q$ disjoint parts of size at least $cN/T$ and graphs $G_i$ inside them. The only blue triples in the region meeting multiple parts are exactly the triples with a pair from $G_i$ and a vertex from the next part in cyclic order. There are at most $C_1N^3/T^3$ such triples. Internal colors are arbitrary, as are triples extending outside this region.

**Cycle exclusion assertion.** For each fixed $c,C_1>0$ there exists an admissible $a$ such that for all sufficiently large test sizes no host with a sparse exact red cycle satisfies
$$
D_{\rm red}(s),D_{\rm blue}(s)\ge26sT,\qquad
D_{\rm red}(2s)\ge (26+52/5)sT. \tag{1}
$$

**Theorem.** The two assertions are equivalent. In the forward direction every sufficiently large admissible $a$ works. The equivalence is unchanged if exclusion is required only for hosts with two disjoint opposite cycles and the cost inequalities in both orientations.

The hypotheses in (1) follow, for instance, if both first optimizers have $26T$ omissions and a red second optimizer has $52T/5$ omissions. For the last inequality evaluate that second optimizer at $s$ first.

## 2. From a cycle to one local coloring

Assume a host with (1). Use the [first-price sampling argument](CyclePaths.md#2-enforcing-the-local-tests) with the same bad and discarded indices. Outside $O_{c,C_1}(1)$ indices there are trimmed sets $U_i$ of size at least $3|B_i|/4$. A uniform sample of
$$
m=2^{\lfloor s/120\rfloor}
$$
vertices from each such $U_i$ has, with probability $1-o(1)$, the following properties. Every red triple is covered by its source graph, no sample contains a blue $T$-clique, and every $v$-set for $v\le28$ has at least $78v-1456$ blue triples. The last property uses successor load zero in the local test.

Call a retained index exceptional at the second price if some fixed labeled triple coloring on $v\le28$ vertices, with $h$ blue triples and $39v-h\ge583$, occurs on a uniform injection in $U_i$ with probability at least $2^{-s/2}$. On either parity of the cycle occupy every such exceptional index, leaving all other parts empty. The $k$ occupied parts need at most $28k\le T$ slots. No two are consecutive. Prescribe the labeled requirements separately in each occupied part, omitting its $h$ blue triples. The specification may depend on the index. Conditional on membership, the injections inside the parts are independent. Membership costs only $O_c(T\log T)$ bits.

By (1), comparison at price $2s$ gives
$$
(2\cdot583-1/2)sk-O_c(T\log T)
\le AT-(26+52/5)sT=582.4sq+wT.
$$
Since $T\log T=o(s)$, each parity satisfies $11655k\le5824q+o(1)$. Thus at least $(7/11655-o(1))q$ indices are retained and nonexceptional. On any one of them a union bound over labeled colorings and subsets shows that the probability the sample violates $h\ge39v-582$ is at most
$$
29\cdot 2^{H(28)} m^{28}2^{-s/2}=o(1).
$$

By the crossing bound the sum of all the graph densities on the original parts is $O_{c,C_1}(1)$. Restricting to $U_i$ raises any density by at most a factor two for large $T$. Among the retained nonexceptional indices, choose one with density $O_{c,C_1}(1/T)$. The expected sampled density is the same, so with probability at least $1/2$ it is at most twice this bound. All other sample conditions hold with probability $1-o(1)$. Consequently one sample meets all the local avoidance conditions with $t=T$ and some $K$ depending only on $c,C_1$.

If the local Ramsey assertion holds with exponent $C$ for that $K$, fix any admissible $a>9360 C$. Then $\log_2 m=(a/9360)T^2-O(\log T)>CT^2$ for large $T$. This contradiction proves cycle exclusion.

## 3. From a failure to a host with two cycles

Suppose the local Ramsey assertion fails at a fixed $K$. Fix any admissible $a$. Put $F=1000\cdot2^{157}$. Take arbitrarily large $t$ with a coloring on $n\ge2^{aF^2t^2}$ vertices and a covering graph of density at most $K/t$, having no blue $t$-clique and satisfying $h\ge L(v)$ on every $v$-set for $v\le28$. For $v\le14$ the bound is automatic. Choose the first test size $T\ge1000t$. Successive test sizes have ratio tending to $2^{156}$, so $T<Ft$ for large $t$.

Make a host of $N=2qn$ vertices with two equal halves. In the red half put one copy of the given coloring in each of $q$ parts. Use the given graph in each part as the source graph for the exact red cycle. Use the color reversal in the other half. A triple meeting both halves has the color opposite to the name of the half used twice.

Here $N\ge2^A$, each part has size $7N/T$, and in each half the crossing minority count is at most
$$
q(K/t)\binom n2 n\le\frac{49}{4}K\frac{T}{t}\frac{N^3}{T^3}.
$$
Thus the same constants $c=7$ and $C_1=(49/4)KF$ work for every $a$.

We prove (1) in both orientations. Target red by symmetry and suppose an optimizer violates the corresponding lower bound at $p=s$ or $2s$. Then $z>T/2$ since the cost of inactive slots alone at $z\le T/2$ exceeds both thresholds. Every active slot has omitted degree at most $D=78$ or $39$ respectively. Indeed deleting a slot increases the inactive cost by $A$ and saves $p$ per incident omission while information cannot increase. Here $\lfloor A/p\rfloor=D$.

Fix a satisfying placement. The graph joining every pair in an omitted triple has maximum degree at most $2D$. Thus among any $r$ positions a greedy independent set gives a red clique of size at least $r/157$. In the blue half a red clique has size below $2t$, since it meets at most two parts and has fewer than $t$ entries in each. So fewer than $314t$ positions are in the blue half. Over $T/2-314t\ge186t$ are in the red half. Even one blue-half entry would form a wrong triple with every pair of these entries, violating its degree cap. All entries are in the red half.

## 4. Two local counts control all successor loads

Let a part have $v$ selected vertices inducing $h$ blue triples and $e$ graph edges. Write $u$ for the number selected in the next part. The charge for the part is $h+ue$, and all these charged triples have to be omitted. When $u>0$ we have $e\le D$, since each selected vertex of that successor sees all $e$ pairs.

At the first price $v\le28$. Otherwise averaging the $L(28)=728$ lower bound on all 28-subsets gives average blue degree at least $(2/9)\binom{v-1}2>78$. At the second price $v\le22$, since any 23-subset has at least $338$ blue triples and $3\cdot338>39\cdot23$.

Use these constants and potentials.
$$
\begin{array}{c|c|c|c|c}
D&U&b&P(0)&P(b)\\ \hline
78&728&13&0&728\\
39&291&10&-21&270
\end{array}
\qquad
P(x)=D\min(x,b)-H(\min(x,b))\quad (x>0).
$$
We claim
$$
Dv-h-ue\ \le\ U+P(v)-P(u). \tag{2}
$$

For $v=0$ this follows from $P(u)\le P(b)$ and the displayed constants. Write $r=\min(u,b)$. For $1\le v<b$, every red triple contains a graph edge, so $H(v)-h\le (v-2)e$, also valid for $v=1$ since $e=0$. At the first price use $v-2\le10$, $e\le66$ and at the second use $v-2\le7$, $e\le36$. Thus the excess of the left side over $P(v)$ is bounded by $66(10-r)_+$ or $36(7-r)_+$. These expressions are at most $U-P(r)$ for $0\le r\le b$, by the [first](Erdos161Cycle.lean) and [second](Erdos161Cover.lean) small-load checks. At $r=0$ the negative second-price potential only increases the allowance.

For $v\ge b$ and $u=0$, (2) is exactly $78v-h\le1456$ or $39v-h\le582$. These are the two terms defining $L(v)$.

For $v\ge b$ and $u>0$ use the [count of incident pairs of graph edges](CyclePaths.md#5-equality-with-oversized-groups), which gives
$$
3vh\ \ge\ B(v,e)
=\max\{3vL(v),\,3vH(v)+4e^2-(3v(v-2)+2v)e\}.
$$
The [finite inequalities](Erdos161Cover.lean) are
$$
3vD(v+r)\ \le\ 3v\big(U+P(b)+H(r)+re\big)+B(v,e).
$$
They hold for $13\le v\le28$, $1\le r\le13$, $0\le e\le78$ in the first row and $10\le v\le22$, $1\le r\le10$, $0\le e\le39$ in the second. Dividing by $3v$, using $P(r)=Dr-H(r)$ and $ue\ge re$, gives (2). This is where having a graph covering every red triple matters.

Sum (2) around the cycle. The potentials cancel. Writing $h_{\rm tot}$ for all omissions we obtain $Dz-h_{\rm tot}\le Uq$. Since $A=pD+w$, the score is at most $pUq+wT$. At price $s$ this equals $AT-26sT$. At price $2s$ it is $582sq+wT<AT-(26+52/5)sT$. Both contradict the assumed violation. This proves the reverse implication, including the version with both cycles.

## 5. What remains

The reduction leaves a Ramsey problem about a sparse graph and the triples it covers. The graph restriction is significant. Every independent set is a blue clique, but a graph of density $K/t$ can have independence number below $t$ for large fixed $K$. The fourteen counts would also have to hold.

The construction gives the cost bounds for both colors. It does not compare the information costs of all tied integer scores at the first price, or enforce a prescribed winner at the second price. The [tournament construction](Tournament.md) makes more assumptions and handles those comparisons. Conversely the [nine-vertex test](Nine.md) can be used for exclusion even without the sparse crossing hypothesis.

[Lean](Erdos161Cover.lean) checks the two tables for positive successor loads, their use after bounding $3vh$, the small second-price loads, the cancellation at the second price and several scalar comparisons. The sampling, construction and equivalence are written proofs. After building the preceding cycle files, run

~~~sh
lake env lean -o Erdos161Cover.olean Erdos161Cover.lean
~~~
