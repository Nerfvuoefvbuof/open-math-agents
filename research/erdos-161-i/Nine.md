# Nine vertices suffice for the exact cycle test

The [earlier test](Cliques.md) used 15-cliques and both prices. Here **a lower bound on the red nine-clique density in every part rules out the exact cycle using only the first price**. We also obtain a list of forbidden dense configurations that need not contain a nine-clique. The results are conditional implications and unconditional restrictions on hypothetical examples. The full exclusion remains open.

## 1. Result

Use the [smaller test](Boundary.md#1-what-is-ruled-out-and-what-remains) with $T=7(2^w-4)$, $w=78j$ for positive odd $j$, $q=T/14$, $A=aT^2$, $s=(A-w)/78$, $N\ge 2^A$ and $a$ a fixed integer divisible by 78 with $a\ge2^{42}$. Assume the minimum cost at price $s$ is at least $26sT$ in each color. This follows, for example, when both first optimizers have $26T$ omissions. For $z$ active slots and $h$ omissions the cost is $A(T-z)+sh+I$ where $I$ is minus the base-two logarithm of the success probability under a uniform host injection.

Consider $q$ disjoint parts $B_i$, each of size at least $cN/T$ for some fixed $c>0$. Give each part one successor $\sigma(i)\ne i$. In their union assume all triples meeting multiple parts are red except possibly triples with two entries in $B_i$ and one in $B_{\sigma(i)}$. No rule inside a part is assumed. In particular this includes [the exact template](OneTarget.md#1-the-exact-template). Write $p_i$ for the probability that nine uniform distinct entries of $B_i$ form a red clique.

* **Single cycle.** If $\sigma$ is one directed cycle, even with no upper bound on the number of blue crossings, a fixed positive fraction of the parts on **each parity** have
$$
p_i<2^{-s/10000}. \tag{1}
$$
* **Sparse exact template.** Suppose each internal pair has either the whole successor or none of it as its set of outside blue completions, and there are at most $C_1N^3/T^3$ blue crossings, $C_1$ fixed. Then (1) holds on **all but $O_{c,C_1}(1)$ parts**, for any successor function. If every source graph of pairs with blue completions has density at most $1/182$, (1) holds on every part.
* **Ramsey consequence.** Each part satisfying (1) contains a set of at least $2^{\lfloor s/80000\rfloor-1}$ vertices with no red nine-clique and no blue $T$-clique. Thus $R_3(9,t)\le2^{Ct^2}$ for some fixed $C$ would exclude these cases at any sufficiently large admissible $a$, for example $a>6240000C$.

The names of the colors can be interchanged. In the first assertion the count $q=(2^w-4)/2$ is even for every test size. The second assertion uses the sparse count to allow a local improvement in one part at a time. [Section 6](#6-a-family-of-dense-patterns) strengthens the conclusions with a family of small patterns.

## 2. Why a red triple can replace one entry

Fix one part $B$. Any $U\subseteq B$ of relative size at least $2^{-2s}$ has red triple density at least
$$
\frac{1}{2\binom T3}.
$$
Indeed otherwise a uniform $T$-injection in $U$ is blue monochromatic with probability at least $1/2$ by a union bound. Prescribing all $T$ positions there costs at most $2sT+O_c(T\log T)$ bits since $|U|-T\ge 2^{-2s}cN/(2T)$ for large $T$. This contradicts the blue cost bound.

Take a pattern of required red triples on at most 28 labeled positions in $B$, with success probability $p\ge2^{-s}$ for a uniform injection. Replace a single position by $m=2$ or $3$ positions. Retain all requirements off that position, and impose each requirement involving it separately for each new position. For $m=3$ also require the triple of new positions to be red. Assume the enlarged size is at most 28. Its success probability $p'$ satisfies
$$
p'\ge\frac{p^m}{64\binom T3}. \tag{2}
$$

To see this, first expose a uniform injection of the unchanged slots. Among the $b$ remaining choices in $B$ for the old position let $x$ be the fraction giving success. Here $b\ge |B|-27$, and $x=0$ if any unchanged constraint fails. Then $\mathbb E x=p$ and $\mathbb E[x\mathbf1_{x\ge p/2}]\ge p/2$. On $x\ge p/2$, the set of $xb$ choices has size at least $2^{-2s}|B|$ for large $T$. For $m=3$ the probability all new values lie there and form a red triple is at least
$$
\frac{(xb)_3}{(b)_3}\frac{1}{2\binom T3}
\ \ge\ \frac{x^3}{8\binom T3}
\ \ge\ \frac{p^2 x}{32\binom T3},
$$
using falling factorials and $xb\ge4$. For $m=2$ the probability of two distinct choices there is at least $x^2/2\ge px/4$. Averaging gives (2). The calculation does not require independent red events or an assumption on the structure inside $B$.

Write $J=-\log_2 p$ and $L_*=\log_2(64\binom T3)$. One replacement gives $J'+L_*\le m(J+L_*)$. Thus a succession of replacements with product of multiplicities $D$ costs at most $D(J+L_*)$ provided each **input** still has probability at least $2^{-s}$. We verify this separately in each application.

## 3. Twenty-seven active positions across two parts

Suppose $p_i\ge2^{-s/10000}$. Start from the complete system on nine positions and replace each of its original positions by a red triple as above. Each step has an input cost at most
$$
3^8(s/10000+L_*)<s,
$$
by induction using (2). The final information cost within $B_i$ is at most
$$
3^9(s/10000+L_*)<1.99s
$$
for large $T$, since $3^9=19683$ and $L_*=O(\log T)$. This calculation allows arbitrary dependencies in the coloring.

Leave the successor empty. All triples using three distinct original roles have been required red, and all nine triples inside roles have also been required red. The only omissions in the occupied part use two positions in one role and one in another. Their count is
$$
9\binom32\cdot24=648.
$$
There are thus $27\binom93+9=2277$ required red triples out of $\binom{27}3=2925$. Use the score $Az-sh-I$, equal to $AT$ minus cost. In units of $s$ and ignoring the nonnegative $wz$ term, this pattern before information scores
$$
78\cdot27-648=1458=2\cdot728+2.
$$
Two ordinary blocks of fourteen, each with all its triples omitted, score $2(78\cdot14-364)=1456$. Requiring the nine internal triples matters. Omitting them instead would lose nine points, more than the margin of two.

More generally call a part profitable if some pattern on $v\le28$ positions inside it, with $h$ omissions and local information $J$, satisfies
$$
78v-h-J/s\ \ge\ 1456+1/100. \tag{3}
$$
In particular the construction above makes $B_i$ profitable. The next comparisons also work for any other fixed positive margin.

## 4. Using the cycle or the sparse condition

In a directed cycle choose a parity and use one such pattern in every profitable part of that parity, with all other parts empty. If there are $k$ such parts then $28k\le T$, and all triples between occupied parts are red. Prescribing the memberships of the occupied slots in the host costs $O_c(T\log T)$ bits since at least $cN/T-T$ choices remain at each step. Conditional on memberships the injections into the different parts are independent and uniform. Thus the score divided by $s$ is at least $(1456+1/100)k-o(1)$. The red first-price score is at most
$$
(AT-26sT)/s=728q+wT/s=728q+o(1).
$$
Hence the fraction of **unprofitable** parts on that parity is at least $1/145601-o(1)$. Either parity can be used.

Under the sparse exact hypothesis write $G_i$ for the pairs in $B_i$ sending blue triples to the whole successor. Let $\delta_i$ be the edge density of $G_i$. Then
$$
\sum_i\delta_i\binom{|B_i|}2|B_{\sigma(i)}|\le C_1N^3/T^3,
$$
so $\sum_i\delta_i=O_{c,C_1}(1)$. There are only $h_0=O_{c,C_1}(1)$ bad parts with $\delta_i>1/182$. In any other part fourteen uniform distinct entries avoid all the graph edges with probability at least $1/2$ by the union bound.

Choose $k=72801h_0+1$. If at least $3k$ parts are profitable, select $k$ of them with no successor relation among them. Every induced subgraph of the undirected successor graph has at most as many edges as vertices, so one can choose a vertex of degree at most two and remove it and its neighbors repeatedly. Occupy the selected parts with their profitable patterns. Leave $k$ other parts empty, including every successor of a selected part, padding this list if necessary. Skip any other bad parts, numbering $h'\le h_0$. Use fourteen entries avoiding all graph edges in each remaining part, omitting all within-part triples there.

All crossing triples are red. Membership and ordinary graph avoidance cost $O_c(T\log T)$ bits in total, so the normalized score is at least
$$
(1456+1/100)k+728(q-2k-h')-o(1)
\ge 728q+k/100-728h_0-o(1).
$$
This exceeds the optimum bound, a contradiction. If $h_0=0$ one profitable part alone suffices, with its own successor vacant. This proves Section 1's assertions about densities. The proof uses a prescribed arrangement of slots for each competitor, so it needs no union bound over possible patterns.

## 5. Extracting a Ramsey obstruction

In an unprofitable part take $m=2^{\lfloor s/80000\rfloor}$ random distinct vertices. By (1) the expected number of red nine-cliques is at most $m^9 2^{-s/10000}/9!\le m/9!$. Also, the blue first-price bound shows that the probability of a full blue $T$-clique on a uniform host injection is at most $2^{-26sT}$. Restricting to this part and taking a union bound over indices in the sample gives probability at most
$$
m^T(2T/c)^T 2^{-26sT}=o(1).
$$
Thus some sample has no blue $T$-clique and fewer than $m/2$ red nine-cliques. Delete one vertex per red nine-clique. This proves the claimed extraction. Since $s=(aT^2-w)/78$, it contradicts a bound $R_3(9,T)\le2^{CT^2}$ for fixed $a>6240000 C$ and large $T$.

The cost assumptions still allow monochromatic sets in the host. The extracted coloring genuinely avoids both specified cliques.

## 6. A family of dense patterns

The extracted set in Section 5 can simultaneously have **fewer than $e$ red triples on every $k$-subset** for all the rows below, with the same size bound and no blue $T$-clique. The last three columns count the original roles left single, doubled and tripled in the proof.

| $k$ | $e$ | $x$ | $y$ | $z$ |
| ---: | ---: | ---: | ---: | ---: |
| 9 | 84 | 0 | 0 | 9 |
| 10 | 117 | 0 | 5 | 5 |
| 11 | 156 | 0 | 8 | 3 |
| 12 | 201 | 0 | 11 | 1 |
| 13 | 254 | 0 | 13 | 0 |
| 14 | 319 | 1 | 13 | 0 |
| 15 | 395 | 3 | 12 | 0 |
| 16 | 481 | 5 | 11 | 0 |
| 17 | 579 | 8 | 9 | 0 |
| 18 | 688 | 10 | 8 | 0 |
| 19 | 809 | 12 | 7 | 0 |
| 20 | 942 | 14 | 6 | 0 |
| 21 | 1088 | 17 | 4 | 0 |
| 22 | 1247 | 19 | 3 | 0 |
| 23 | 1420 | 21 | 2 | 0 |
| 24 | 1606 | 23 | 1 | 0 |
| 25 | 1807 | 25 | 0 | 0 |
| 26 | 2029 | 26 | 0 | 0 |
| 27 | 2276 | 27 | 0 | 0 |
| 28 | 2549 | 28 | 0 | 0 |

To prove this, suppose in an unprofitable part that a uniform $k$-set has at least $e$ red triples with probability at least $2^{-(k-1)s/80000}$. Among all labeled choices of required triples some fixed set of $e$ requirements then has information
$$
J\le (k-1)s/80000+\binom k3.
$$
Put $v=x+2y+3z$, $D=2^y3^z$. Of the $\binom v3$ triples, the number using three different roles is
$$
M=\binom v3-y(v-2)-z(3(v-3)+1).
$$
Assign the multiplicities uniformly at random to the $k$ labels. Each original edge then contributes $M/\binom k3$ required triples in expectation by symmetry. Choose an assignment with at least $\lceil eM/\binom k3\rceil$ such triples. Tripling contributes another $z$ required triples. Thus at least
$$
R=\left\lceil\frac{eM}{\binom k3}\right\rceil+z
$$
triples will be red in the enlarged pattern. No restrictions on where the missing triples occur were used.

The [finite checks](Erdos161Nine.lean) for every row include $v\le28$, $D\le19683$, $(k-1)D\le157464$ and
$$
78v-\binom v3+R-1456\ \ge\ \frac{(k-1)D+1600}{80000}. \tag{4}
$$
Each input to a replacement has accumulated multiplicity product at most $D/2$. Consequently its information is at most $(157464/160000)s+O(\log T)<s$, and the successive uses of (2) are valid by induction. The final local information is at most $D(J+L_*)$. By (4) its normalized score is at least $1456+0.02-o(1)$, contradicting unprofitability. This also works directly with no replacements when $D=1$.

Return to the sample of $m$ vertices in Section 5. The expected total number of violating subsets over **all** rows is at most
$$
\sum_{k=9}^{28}\frac{m^k}{k!}2^{-(k-1)s/80000}\le m\sum_{k=9}^{28}\frac1{k!}<m/4.
$$
Markov's inequality gives a sample with fewer than $m/2$ violations and no blue $T$-clique. One deletion per violation suffices.

For instance, the 14-vertex row detects an example whose largest red clique has only five vertices. Split fourteen points into six and eight. Make all triples meeting both sides red and all triples of the six blue. In the eight take three classes of sizes $3,3,2$ in cyclic order. Color blue precisely the triples inside one class or with two in one class and one in the successor. There are $2+9+6+3=20$ blue triples on the eight and no red four-set there. Indeed a four-set either has three in one class, two in each of two classes, or uses every class with one repeated. Thus there are $364-20-20=324$ red triples overall, and the red clique number is $2+3=5$. The witness need only be present as a red subhypergraph.

It therefore suffices to force **one of the twenty density violations or a blue $t$-clique** on $2^{Ct^2}$ vertices for a fixed $C$. This allows more red witnesses than the nine-clique test. The proof does not establish either Ramsey hypothesis.

## 7. Verification

The [Lean file](Erdos161Nine.lean) checks the fiber averaging inequality, the loss for three distinct choices, the cost recurrence, the 27-slot counts, the first-price arithmetic, the parity bound and the twenty integer profiles. The density argument, competitor construction and extraction of the subset are written proofs. After building `Erdos161OneTarget.olean`, run

```sh
lake env lean -o Erdos161Nine.olean Erdos161Nine.lean
```
