# A finite Ramsey family for the tournament construction

For the [single directed cycle](OneTarget.md) with the tournament rule inside each part, the obstruction at two prices is equivalent to an off-diagonal Ramsey bound for **one finite family of triple systems**. The family has eleven possible orders, from 13 to 23. Its Ramsey bound remains open here.

The converse uses the internal tag structure. A cycle specifying only the destination of each crossing error need not have this structure.

## 1. The family and the equivalence

Write $H(r)=\binom r3$ and $C(r)=\binom r2$. Define $\mathcal F$ to consist of all triple systems on $r$ vertices with **strictly fewer** than $\lambda_r$ missing triples, using this table.

| $r$ | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| $\lambda_r$ | 3 | 39 | 75 | 111 | 147 | 183 | 226 | 296 | 368 | 440 | 512 |

Write $R_3(\mathcal F,t)$ for the least host size forcing a red copy of a member of $\mathcal F$ or a blue $t$-clique. A red copy need not be induced. Equivalently, some $r$-set has at most $\lambda_r-1$ blue triples.

Every member contains a complete four-set. Otherwise every five-set would have at least three missing triples, since a missing triple covers only two of its five four-sets. Averaging would give at least $3H(r)/10$ missing triples, more than $\lambda_r-1$ in every column. The complete system of order 13 itself belongs to the family. Hence
$$
R_3(4,t)\le R_3(\mathcal F,t)\le R_3(13,t).
$$
Avoidance of the family allows a complete red twelve-set in isolation. The family also detects some patterns with no complete red five-set. For example, on classes of sizes 11 and 12 take all triples meeting both classes. Every five-set contains three vertices of the same class, and the $H(11)+H(12)=385$ missing triples are fewer than 512.

Use the [smaller test](Boundary.md#1-what-is-ruled-out-and-what-remains). For odd positive $j$ and a fixed integer $a\ge2^{42}$ divisible by 78 put
$$
w=78j,\qquad K=2^w,\qquad T=7(K-4),\qquad
q=T/14,\qquad A=aT^2,\qquad s=(A-w)/78 .
$$
Then $210\mid T$ and $q=(K-4)/2$ is even. We consider sufficiently large $T$ and $N\ge 2^A$. Let $D_b(p)$ denote the [minimum cost](Bands.md#1-statement) in color $b$ at price $p$. A requirement on $z$ active positions with $h$ omitted triples costs
$$
A(T-z)+ph+I,
$$
where $I$ is minus the base-two logarithm of the probability of satisfying the requirement under a uniform injection. Equivalently we maximize the score $Az-ph-I$.

A **red tournament region** is a set of vertices partitioned into $q$ groups arranged in one directed cycle. Each group is partitioned into at least fourteen tags, each of size at least $N/T^3$. Its tag pairs are oriented by a tournament. Inside the region use the following rules.

* A triple meeting more than one group is red except when a pair in one tag has its third entry in the successor group. Exactly these exceptions are blue.
* In one group a triple from three distinct tags is blue. A triple with two vertices in tag $i$ and one in a different tag $j$ is blue exactly if $i\to j$.
* Triples in one tag are unrestricted.

There is no assumption on triples involving vertices outside the region. A blue tournament region has the reversed colors.

**Theorem.** The following two statements are equivalent.

1. There exists $C_0>0$ such that $R_3(\mathcal F,t)\le 2^{C_0t^2}$ for all sufficiently large $t$.
2. For some fixed admissible $a$ and all sufficiently large test sizes $T$, no host coloring with a red tournament region satisfies all three inequalities
$$
D_{\rm red}(s)\ge26sT,\qquad
D_{\rm blue}(s)\ge26sT,\qquad
D_{\rm red}(2s)\ge(26+52/5)sT.
\tag{1}
$$

The equivalence still holds if statement 2 only excludes **simultaneous two-price equality** in both colors with disjoint tournament regions of their respective colors, complete first-price omitted groups of fourteen, and the local counts of [OneTarget, Section 1](OneTarget.md#1-the-exact-template). Indeed first-price optimizers with $26T$ omissions imply the first two inequalities. A red second-price optimizer with $52T/5$ omissions implies the last one by evaluating that optimizer at $s$.

We first prove that failure of statement 1 produces the stronger examples for **every** admissible $a$ along arbitrarily large test sizes. We then prove directly that statement 1 implies statement 2.

## 2. Conditional construction and degree bounds

Assume statement 1 fails. Use [the construction of OneTarget](OneTarget.md#2-construction-without-additional-crossings), changing only the base coloring. For completeness, let $F$ tend to infinity through integers, choose an integer $B_0\ge a(2^{157}F)^2$ for each $F$, and take an arbitrarily large $t$ with a coloring of $n=2^{B_0t^2}$ vertices containing no red member of $\mathcal F$ and no blue $t$-clique. Take the first odd $j$ with $T\ge Ft$. Since consecutive sizes along the odd indices have ratio tending to $2^{156}$, we have $T<2^{157}Ft$ for large $t$. Thus $n\ge2^A$ and $t=o(T)$.

Each half has a main layer with $q$ groups, $b=\lfloor(8/15)T-5000t\rfloor$ tags per group and $n$ vertices per tag. In particular $b\ge T/2$ eventually. The main layers are precisely the red and blue tournament regions. Use the base coloring in each red main tag and its reversal in each blue main tag.

Keep the [rare layer and the rules between layers and halves](Boundary.md#2-a-coloring-under-the-failure-hypothesis). More explicitly put
$$
M=13T/15,\qquad P=Tb/7,\qquad d=A-72s,\qquad
n'=C_*Pn\,2^{-d},\qquad N=Pn+2Mn'
$$
for a fixed integer $C_*>4\cdot14!$. Each rare layer has $M/14$ groups of fourteen tags of size $n'$, with $2^{72s}\le n'\le n$ and $n'$ integral. We have
$$
N/n=P+o(1),\qquad N/n'=2^d/C_*+2M,
$$
so every main tag exceeds $N/T^3$ for large $T$. Use the restriction of the base coloring in each red rare tag. In that layer two tags give blue, and three distinct tags give blue exactly on the prescribed copies of the degree-36 system $J$ from Boundary. Each pair in a group has at least two completions in $J$. Triples spanning layers in the red half give blue. Reverse these rules in the blue half. A triple spanning halves gets the color opposite to the half used twice.

Target red by symmetry. The full main comparison uses fourteen distinct tags in each group, omitting all triples within each group. The full rare comparison uses every rare tag once, omitting just the copies of $J$. Their costs at $s$ and $2s$ respectively are at most
$$
26sT+O(T\log T),\qquad AT-48sM+O(T).
\tag{2}
$$
For these upper bounds prescribe the tags in order, using $M\log_2(N/n')=dM+O(T)$ in the second comparison. Every optimizer therefore has $z\ge (8/15)T-o(1)$ active positions. Deleting a position cannot increase the information. Thus the omitted degree at each position is at most $D=78$ or $39$ since $A=78s+w$ and $w<s$.

In any satisfying placement of the active positions, called a survivor, every wrong triple must be omitted. The graph joining all pairs in omissions has maximum degree at most 156. Every $v$ positions therefore contain a red clique of size at least $v/157$. The change of base gives at most $157\cdot12$ entries per tag on the red side, since the base has no red 13-clique, and at most $157t$ on the blue side.

The [opposite-half argument](OneTarget.md#3-locating-the-survivors) uses just the latter bound. Two occupied blue main groups give at most $314t+78$ entries in that layer. In a single group the repeated tags induce a tournament of maximum outdegree at most 78, since every out-neighbor contributes a wrong triple through a fixed source vertex. There are at most 157 such tags, and at most one has size fourteen or more since its pairs give over 78 errors at any occupied in-neighbor. Hence the bound in one group is $b+157\cdot12+157t$. The blue rare layer contributes at most $157\cdot14t$ since a red clique there meets at most fourteen tags. The subtraction of $5000t$ in $b$ leaves a diverging number of red-half entries. One blue-half entry would see too many wrong triples with pairs of them. Therefore every survivor is entirely in the red half and then in a single layer, since a mixed-layer pair makes a wrong triple with every other entry. A repeated rare tag leaves at most 78 entries outside itself, impossible even with the new bound $157\cdot12$ inside it. The same localization applies directly to the two full comparison patterns by their sizes and degree caps.

## 3. Charging a main group

Extend the table by $\lambda_r=0$ for $r<13$ and
$$
\lambda_r=\left\lceil512H(r)/H(23)\right\rceil \qquad (r>23).
$$
In a red main tag, $r$ entries have at least $\lambda_r$ blue triples. For $13\le r\le23$ this is precisely avoidance of the family. For larger $r$ average over all 23-subsets.

In a main group let $v$ be the number of entries, $u$ the number in its successor, and $\mathbf r=(r_1,\ldots,r_k)$ its positive tag occupancies sorted in nonincreasing order. The empty group has the empty list. Charge to this group its internal wrong triples and those with a pair in the group and a third entry in the successor. Write $h_*$ for this actual charge. The charges count each wrong triple exactly once.

Put $v_i=\sum_{j>i}r_j$. We have
$$
h_*\ \ge\ L_u(\mathbf r)
=\sum_i \left(\lambda_{r_i}+uC(r_i)+r_i C(v_i)\right).
\tag{3}
$$
Indeed for $i<j$ the two-tag count is either $C(r_i)r_j$ or $r_iC(r_j)$, hence at least the latter. The triples meeting three tags are all wrong. Summing the two-tag lower bound and the three-tag count by their first occupied tag gives $\sum_i r_i C(v_i)$. The term $uC(r_i)$ counts the errors sent to the successor. In particular (3) holds for **every tournament**.

Define the potential $P_D$ by
$$
\begin{array}{c|c|c|c}
D&B&U&P_D(0)\\ \hline
78&14&728&0\\
39&10&291&-21
\end{array}
\qquad
P_D(v)=D\min(v,B)-H(\min(v,B))\quad(v\ge1).
$$
At the second price we use the available slack between the score of ten ordinary entries and the rare comparison. In particular $P_{39}(10)=270$ while $U=291$.

The [integer certificate](check_tournament.py) checks the following bounds and all their numerical equality cases.

* The minimum of $L_0$ over partitions of 28 is $730>78\cdot28/3$, and over partitions of 23 it is $340>39\cdot23/3$. Any subset of this size from one group would have too many internal errors for the degree cap, by summing degrees in the subset. Thus at the two prices respectively both $v$ and $u$ are at most 27 or 22.
* Over these ranges, for every partition of $v$ including the empty one,
$$
U+P_D(v)-P_D(u)-Dv+L_u(\mathbf r)\ \ge\ 0.
\tag{4}
$$

Here is the complete list of zeros in (4). A list of $v$ ones includes the empty list for $v=0$.

| $D$ | Successor load $u$ | Occupancy lists $\mathbf r$ giving zero |
| --- | --- | --- |
| 78 | $u\ge13$ | $v$ ones for $0\le v\le14$ |
| 78 | $u=0$ | $(r,m)$ or $(r,m-1,1)$ for $(r,m)=(19,5)$ or $20\le r\le23,\ m=4$ |
| 39 | $u\ge10$ | Empty list only |
| 39 | $u=0$ | $(r,m)$ or $(r,m-1,1)$ for $(r,m)=(13,4)$ or $13\le r\le18,\ m=3$ |

A numerical zero can give actual equality only if (3) is tight. In particular the empty group can tie locally at either price.

For reproducibility, the script enumerates all nonincreasing integer partitions by choosing the next part from 1 through the smaller of the previous part and the remaining sum. It checks the formula for $L_u$ in (3) against a separate count of two-tag and three-tag triples, then checks the sign and the exact zero set for each $u$. It includes the full range of successor loads, with 412,776 cases and 235 zeros at the first price and 103,684 cases and 27 zeros at the second. The minimum margins in (4) for positive $v$ outside $v\le B,\ u\ge B-1$ are as follows.

| $D$ | $u$ | Minimum margins in order |
| --- | --- | --- |
| 78 | $0,\ldots,13$ | 0, 98, 182, 192, 196, 202, 197, 173, 138, 100, 64, 34, 12, 13 |
| 39 | $0,\ldots,10$ | 0, 19, 58, 95, 104, 92, 73, 52, 35, 30, 27 |

For higher $u$ the displayed final margin is a lower bound, since the potential is constant there and (3) is nondecreasing in $u$.

## 4. What equality on the cycle permits

Sum (4) around the cycle. The potentials cancel and $h\ge\sum h_*\ge\sum L_u$. We obtain
$$
78z-h\le728q\quad\text{at }s,\qquad
39z-h\le291q\quad\text{at }2s.
\tag{5}
$$
These inequalities only use the indicated degree cap and a main-layer placement. Equality requires all the local inequalities to be tight and **no extra omissions**.

At the first price, every nonempty group either uses distinct tags and at most fourteen entries, or has an oversized occupancy list in the second row of the zero table. Each oversized group must be followed by an empty group, and each empty group must be preceded by an oversized group. Every nonempty group has a predecessor of the first row, so its size is at least thirteen. The ordinary groups therefore have thirteen or fourteen entries on distinct tags. An oversized group and its empty successor together use $v=r+m$ entries, between 24 and 27, in at most three tags.

All omissions are now internal to the occupied groups. For ordinary groups they are complete triple systems. In every oversized group, the largest tag is strictly larger than each other tag. For equality in the two-tag count of (3), if another tag has size $y$ the count must be $rC(y)$, since $C(r)y>rC(y)$. Hence **every** triple with one entry in the largest tag and two of the $m$ others is wrong, including those using two different smaller tags. Since $m\ge4$, these triples connect all entries of the group in the graph joining pairs in omissions. Consequently each occupied group is precisely one connected component of that graph. Its size distinguishes ordinary from oversized groups in every main placement of the same pattern. This identification is needed to count placements.

## 5. Competition between the layers

For any optimizer take a layer contributing at least half its probability. Using just that layer increases the information by at most one bit. If it is the main layer at $s$, a strict loss in (5) costs at least $s$ against the full main comparison before information, since the score before information is $s(78z-h)+wz$ and $z\le T$. This exceeds $O(T\log T)+1$. At $2s$ the main score is at most
$$
2s\cdot291q+wT=582sq+wT.
$$
The rare comparison scores at least $48sM-O(T)$ by (2). Since $48M=(2912/5)q=582.4q$ and $wT=o(sq)$, its advantage exceeds the one-bit allowance for all sufficiently large $T$.

The [rare-layer argument](Boundary.md#4-the-two-competing-costs) is unchanged. The information of the rare contribution is at least $dz-O(T\log T)$ by counting at most $M^z$ assignments to distinct tags. With $dz$ in place of information the effective reward per tag is $72s$. At $s$ the full rare score in this estimate is $60sM=728sq$. Each deletion costs at least $36s$. At $2s$ the first deletion per group costs zero and the second costs at least $2s$, since a pair in $J$ has a completion. Subsequent deletions cannot gain, and each extra omission costs the price. These strict losses exceed the possible $O(T\log T)$ error and the bit for selecting a layer. Thus only the full rare pattern can compete at $s$, and at $2s$ each rare group can be short by at most one tag. There are no extra omissions.

Any remaining rare pattern with $y\le M/14$ vacancies has omitted degree at most 36 and
$$
39z-h=39(M-y)-(12M-36y)=27M-3y>291q.
$$
So it has no main placements by the second bound in (5), even when tested at the first price. The full main pattern has no rare placements since $T>M$. Nor can an oversized group occur in any placement of the full main pattern, since an oversized group and its empty successor lose at least one position from the full count. This establishes the localization needed in counting both full comparisons.

## 6. Why the extra ties lose

The full main pattern has exactly $q!(b)_{14}^q$ tag assignments, where $(x)_j=x(x-1)\cdots(x-j+1)$. Its probability is that count times $n^T/(N)_T$. Consider a candidate at $s$ whose chosen layer is main. It must attain equality in (5) and every main survivor has the structure of Section 4. Suppose it has $\ell$ oversized components of sizes $v_i$ and $y$ ordinary components of size thirteen. Then there are $q-2\ell$ ordinary components in total and
$$
T-z=y+\sum_{i=1}^{\ell}(28-v_i),\qquad 1\le28-v_i\le4.
$$
The noninformation cost exceeds that of the full main comparison by $w(T-z)$ since the integer scores $78z-h$ agree.

There are at most $q!$ assignments of the components to host groups, by injectivity. The empty groups are then determined by the unassigned groups. Each ordinary component can use at most $(b)_{14}$ tag assignments, divided by $b-13$ if short by one. Each oversized component has at most $3^{27}b^3$ assignments, by choosing up to three tags in an ordered list with repetitions allowed and assigning each position an index from that list. For any tag assignment the number of vertex choices is at most $n^z$, even if a tag is repeated. Thus, dividing the **main contribution** to the probability by the full main probability and using $(N)_T/(N)_z\le N^{T-z}$, the ratio is at most
$$
\left(\frac{N/n}{b-13}\right)^y
\prod_{i=1}^{\ell}
\frac{3^{27}b^3 (N/n)^{28-v_i}}{(b)_{14}^2}.
\tag{6}
$$
Here
$$
\frac{N/n}{b-13}\le\frac T7+\frac{26}7+o(1)<\frac T7+4=K
$$
by $b\ge T/2$. Every product factor is $O(T^{-17})$ uniformly, since $b=\Theta(T)$ and $N/n=O(T^2)$. If $\ell>0$, even twice (6) is strictly below $K^{T-z}$ for large $T$. This covers any contribution from the other layer by the choice of the main layer. If $\ell=0$, then $z\ge13T/14>M$, so there is no other contribution and (6) is strictly below $K^y$ for $y>0$. The information saved can never repay $w(T-z)$ for a pattern with a vacancy.

For the rare comparison the [placement argument of Boundary](Boundary.md#5-counting-placements-and-breaking-the-tie) applies. Each punctured group is connected because each surviving pair retains a completion. The probability ratio for $y>0$ missing tags is at most $(14!N/n')^y<2^{dy}$, while the actual noninformation cost at $2s$ increases by $dy$. The full rare pattern therefore wins at $2s$. The full main and full rare information costs are respectively
$$
I_0=\frac{13}{14}T\log_2 T+O(T),\qquad
I_1=dM-\frac M{14}\log_2 T+O(T).
$$
These follow from the full main count above and the full rare count $(M/14)!\,|\operatorname{Aut}(J)|^{M/14}$ on tags, as in Boundary. At $s$ the full rare cost minus the full main cost is
$$
wT-\frac{M+13T}{14}\log_2 T+O(T)=\frac1{105}T\log_2 T+O(T)>0.
$$
This completes the layer comparison for every optimizer.

Every omitted triple is wrong in every survivor of either winning pattern. Keeping the three tags at a local test supplies at least $(n-T)^3$ or $(n'-T)^3$ replacements. The [local test bounds](Boundary.md#6-equality-and-the-unresolved-step) apply unchanged, giving in each color
$$
q_s=h_s=26T,\qquad q_{2s}=h_{2s}=52T/5.
$$
The first omitted system consists of $q$ disjoint complete groups of fourteen. The [density calculation](OneTarget.md#5-optimizers-and-densities) uses only the tag and group counts and the crossing rules, so each region still has size $(1/2-o(1))N$, minority density $(196+o(1))/T^2$, and crossing minority density $(2205/2+o(1))/T^3$. This finishes the conditional construction.

## 7. From a Ramsey bound to exclusion

Now assume statement 1, increasing $C_0$ to a positive integer. Fix any admissible $a\ge10^4 C_0$ and suppose that a host with a red tournament region satisfies (1). We need no information about how it was constructed.

### Finding a fixed pattern inside a tag

In each tag sample $n_*=2^{C_0T^2}$ vertices in uniform order without replacement. This is possible since the tag has at least $N/T^3$ vertices. If the sample contains a blue $T$-clique with probability at least $1/2$, a union bound over the index sets gives blue $T$-clique density at least $1/(2n_*^T)$ in this tag. Prescribing all $T$ positions there costs only $O(T\log T)$ additional bits. This gives a blue competitor of cost at most $C_0T^3+O(T\log T)<26sT$, contrary to (1).

Thus in every tag the sample contains a red member of $\mathcal F$ with probability at least $1/2$. Choose a fixed labeling for each member of a finite list representing the family. A union bound over that list and all ordered index choices gives, in each tag, some fixed red requirement on $r$ entries with at most $\lambda_r-1$ omissions and probability at least
$$
\frac{1}{2|\mathcal F|\, n_*^r}
$$
for a uniform injection into the tag. Its information within the tag is at most $r C_0T^2+O(1)$. We also have a red clique requirement on any needed number $k\le4$ of positions with information at most $k C_0T^2+1$ in any tag. For this last bound apply the union bound directly to $k$ index positions, since each red family member contains a complete four-set.

### Using the tournament

In each group choose a tag $X$ with two in-neighbors and label two of them $Y,Z$ so that
$$
Z\to Y,\qquad Y\to X,\qquad Z\to X.
$$
Such $X$ exists by the average indegree. Fix a family requirement on $r$ entries of $X$ as above. Take $m-1$ entries forming a red clique in $Y$ and one entry in $Z$, where
$$
m=3\ \ (13\le r\le18),\qquad m=5\ \ (r=19),\qquad m=4\ \ (20\le r\le23).
$$
The $m$ auxiliary entries together form a red clique. A pair from $X$ and a single auxiliary entry give red. One entry of $X$ and any two auxiliary entries give blue, by the orientation if both are in $Y$ and by the three-tag rule otherwise. Thus omitting the prescribed triples of $X$ and these mixed blue triples costs at most
$$
\lambda_r-1+r C(m)
$$
omissions in total. Leave the successor group empty. Then no crossing errors arise from this group. In every use below the other occupied groups either also have empty successors or have one entry per occupied tag, so all required crossings are red.

The table was chosen to give the exact identities
$$
\begin{aligned}
78(r+m)-(\lambda_r-1)-r C(m)&=1457 &&(19\le r\le23),\\
39(r+m)-(\lambda_r-1)-r C(m)&=583 &&(13\le r\le18).
\end{aligned}
\tag{7}
$$
In all cases $r+m\le28$, so replacing two groups fits within the slot budget.

Prescribing a tag for each active position costs $O(T\log T)$ bits in total since at least $N/T^3-T$ choices remain at every step. Conditional on these tag memberships, the injections within distinct tags are independent and uniform. Thus with $k$ uses of the replacement the information is at most
$$
27 C_0T^2 k+O(T\log T),
\tag{8}
$$
since at most 23 entries of $X$ and four of $Y$ per replacement require any internal constraints. For our choice of $a$, $27 C_0T^2<s/4$ eventually.

### The two prices

If even one chosen $X$ has $r\ge19$, make this replacement in its group and use fourteen entries in distinct tags in each of the $q-2$ other ordinary groups, omitting all triples within each ordinary group. By (7) the integer score $78z-h$ is at least
$$
728(q-2)+1457=728q+1.
$$
Consequently the score at $s$ is at least $(728q+1)s-I$, while (1) bounds it above by $AT-26sT=728sq+wT$. This is impossible by (8) with $k=1$ and $wT=o(s)$.

Otherwise every chosen $X$ has $13\le r\le18$. Since $q$ is even and the groups form one directed cycle, use the replacement in every other group, leaving all their successors empty. Then $39z-h\ge583q/2$. The score at $2s$ is at least $583sq-I$, while (1) bounds it above by
$$
AT-(26+52/5)sT=582.4sq+wT.
$$
Now (8) with $k=q/2$ gives $I\le sq/8+O(T\log T)$, again a contradiction. This proves statement 2.

## 8. A sufficient hypothesis using eight vertices

The table gives a shorter route from a clique bound to the family bound. For $M=R_3(8,t)$ and $t\ge8$ we have
$$
R_3(\mathcal F,t)\le M^{10376}.
$$
To see this, take any coloring of $n=M^{10376}$ vertices with no blue $t$-set. Every $M$-subset contains a red eight-clique. Thus eight independently sampled vertices with replacement form a red eight-clique with probability at least
$$
\frac{(n)_8}{n^8}\frac{1}{\binom M8}\ \ge\ M^{-8}.
$$
The first inequality follows by counting eight-subsets of a uniform $M$-set, the second by $(n)_8/n^8\ge(M)_8/M^8$.

Replace four roles of this eight-clique by groups of three positions and the other four by groups of two. Require just the triples meeting three groups to be red. In the independent experiment use the convention that a triple with a repeated vertex never satisfies a red requirement. Replacing one role by $b$ copies raises a lower bound $p$ for success to $p^b$ by conditioning on the other roles. Indeed the new success probability is the $b$th moment of the conditional success probability. After all replacements it is at least $M^{-8\cdot3^4 2^4}=M^{-10368}$. The probability of any collision among the twenty draws is at most $190/n<M^{-10368}$.

Thus one obtains twenty distinct vertices with at most
$$
4(3\cdot17+1)+4\cdot18=280<296
$$
blue triples, giving the order-twenty row of the family. In particular an upper bound $R_3(8,t)\le2^{O(t^2)}$ would exclude the tournament model. It remains an additional hypothesis. For the arbitrary cycle the [nine-vertex argument](Nine.md) requires no tournament rule.

## 9. Scope and verification

The proof of exclusion needs only one red tournament region and the cost bounds in (1). The tag size requirement there could be replaced by $N/T^c$ for any fixed $c\ge3$, since it only affects the $O(T\log T)$ information cost. The construction gives the stated $N/T^3$ version. It also gives a second region of the opposite color and the stronger equality counts.

The use of the three tags $X,Y,Z$ in (7) is why this equivalence does not resolve the [arbitrary single-destination template](OneTarget.md#1-the-exact-template). For such a template one cannot infer these auxiliary red completions just from knowing where the crossing errors go.

Run `python check_tournament.py` from this directory to reproduce the finite certificate. It uses integer operations and checks the cutoff counts, every margin and zero in Section 3, the four-set calculation for all eleven columns, and the gains in (7). [Lean](Erdos161Cycle.lean) checks the integer counts for the eight-vertex reduction in Section 8. The construction, asymptotic comparisons, probability bounds and equivalence are written proofs.
