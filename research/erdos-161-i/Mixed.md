# Joining cliques using density tests on mixed triples

**Partial result for Erdős 161(i).** We prove two sufficient conditions for a quadratic Ramsey bound. Both allow triples meeting both sides of a split to have either color. They use the pair tests from the [transfer theorem](Structure.md#3-transferring-a-count-through-a-change-of-colors). The arguments here are written proofs and have not been formalized in Lean.

* The first condition tests whole blocks at specified sizes. It gives a necessary obstruction in every coloring with no monochromatic $k$-set on at least $2^{8192k^2}$ vertices.
* The second tests smaller boxes within the blocks. It allows an additive error proportional to $2^{-16k}$ times the size of the box. Its hypotheses apply over a range of sizes.

Neither argument proves that arbitrary colorings admit the required blocks.

## 1. Tests and the two criteria

Fix a red-blue coloring of the triples of an $n$-vertex set. A clique of a specified color is a set whose triples all have that color. Sets of at most two vertices count in either color.

For a box $A_1\times A_2\times A_3$, choose arbitrary sets of ordered pairs $E_{12},E_{13},E_{23}$. Count the ordered triples of **distinct** vertices in the box with $(x_i,x_j)\in E_{ij}$ for all $i<j$. Write $M$ for their number and $J$ for the number in a specified color. The box passes with error $\varepsilon$ if every such choice satisfies

$$
M\le 4J+\varepsilon |A_1||A_2||A_3|.
\tag{1}
$$

For disjoint nonempty $X,Y$, the two mixed boxes are $X\times X\times Y$ and $X\times Y\times Y$. Permuting coordinates makes no difference to the test.

Fix an integer $k\ge3$. For $3\le a,b\le k$ put $U=a^2+b^2$. In a set $S$ of size $m$ we ask for one of the following choices.

* **Red.** Disjoint $X,Y\subseteq S$, each of size at least $m\,2^{-2a^2}$, passing the indicated tests in red.
* **Blue.** Disjoint $X,Y\subseteq S$, each of size at least $m\,2^{-2b^2}$, passing the indicated tests in blue.

**Theorem 1 (whole boxes).** Suppose that for each $a,b$ in this range and every $S$ of size exactly $m=2^{4096U}$, one of the two choices is available. Require (1) on both mixed boxes with $\varepsilon=m^{-1/2}$. Then for $n\ge2^{8192k^2}$ there are at least $n^k2^{-32k^3}$ ordered monochromatic $k$-tuples of distinct vertices in one color.

**Theorem 2 (local boxes).** Suppose instead that for each $a,b$ in the range and every $S$ of size $m\ge 2^{4096(k^2+U)}$, one of the two choices is available. In each mixed box require (1) on every subbox retaining at least a $2^{-32k^2}$ fraction of each coordinate set, with $\varepsilon=2^{-16k}$ relative to that subbox. Then for $n\ge 2^{12288k^2}$ there are at least $n^k2^{-10k^3}$ ordered monochromatic $k$-tuples of distinct vertices in one color.

The two assumptions differ in both the tested sizes and the permitted error. In Theorem 2 the extra $k^2$ in the size cutoff keeps the subboxes large even at the last splits.

**A product condition for either theorem.** It suffices to have two blocks $(X,Y)$ and $(Z,W)$, passing the relevant tests in red and blue respectively, with

$$
|X||Y||Z||W|\ge m^4 2^{-2U}.
$$

The blocks may overlap each other. If both size choices failed, one red side would be smaller than $m\,2^{-2a^2}$ and one blue side smaller than $m\,2^{-2b^2}$, contradicting the product bound. In Theorem 1 the right side is $m^{4-1/2048}$.

**An obstruction for arbitrary colorings.** By Theorem 1, if a coloring on at least $2^{8192k^2}$ vertices has no monochromatic $k$-set, there are $a,b,S$ as in that theorem such that every pair of sides meeting the red size requirement fails a red test on at least one mixed box. The same $S$ has the analogous property for blue, with the blue size requirement. The offending pair tests can depend on the sides and color.

## 2. Selecting tuples with many ways to change one entry

For a family of tuples, a fiber in coordinate $i$ is the set of choices for entry $i$ when every other entry is fixed. We will prune families so that every nonempty fiber is large.

We use an elementary projection inequality. If $\mathcal C$ is a nonempty family of $d$-tuples and $1\le j\le d$, some projection onto $j$ positions has at least $|\mathcal C|^{j/d}$ different tuples. To see this, take $Z$ uniform on $\mathcal C$ and use base-two entropy. For a uniform $j$-subset $I$ of positions, the chain rule and the fact that conditioning reduces entropy give

$$
\mathbb E_I H(Z_I)
\ge \mathbb E_I \sum_{i\in I} H(Z_i\mid Z_1,\ldots,Z_{i-1})
=\frac jd \log_2|\mathcal C|.
$$

Entropy is at most the logarithm of the support size. This proves the inequality.

Let $a\ge3$, $d=\lfloor 3a/4\rfloor$, and $U'=d^2+b^2$ for an integer $b\ge 3$. Suppose $A$ is a set in which the density $p_d$ of ordered red $d$-cliques is at least $2^{-16dU'}$. Always use $|A|^i$ as the denominator in the density $p_i$ of ordered, injective red $i$-cliques.

**Selection lemma.** For either $\ell=\lfloor a/2\rfloor$ or $\ell=\lceil a/2\rceil$, there is a family of ordered red $\ell$-cliques in $A$ with density at least $2^{-1-16\ell U'}$. Every nonempty fiber has size at least $|A|2^{-80U'}$.

**Proof.** Projection from the $d$-cliques gives $p_i\ge2^{-16iU'}$ for $1\le i\le d$. There is an $i$ between $\lceil a/2\rceil$ and $d$, inclusive, such that

$$
p_i\ge 2^{-64U'}p_{i-1}.
$$

Indeed $4(d-\lceil a/2\rceil+1)\ge d$, as one checks in the four residue classes modulo four. Multiplying strict reverse inequalities would contradict the lower bound on $p_d$.

Start with all ordered red $i$-cliques. Repeatedly delete any nonempty fiber of size below $|A|2^{-80U'}$. In each coordinate there are at most $p_{i-1}|A|^{i-1}$ possible choices of the other entries. A deleted fiber is never used again. Thus the number removed is at most

$$
i\,p_{i-1}|A|^i2^{-80U'}
\le i\,2^{-16U'}p_i |A|^i
<\tfrac12 p_i |A|^i.
$$

Apply the projection inequality to the remaining family, keeping $\ell$ entries. The resulting density is at least $(p_i/2)^{\ell/i}\ge 2^{-1-16\ell U'}$. Each projected tuple has a lift to a surviving tuple. Changing one retained entry in that lift proves the same lower bound on the nonempty fibers of the projection. $\square$

## 3. Proof of Theorem 1

For $2\le a,b\le k$, we prove by induction on $a+b$ that every set of size at least $2^{4096U}$ has red $a$-clique density at least $2^{-16aU}$ or blue $b$-clique density at least $2^{-16bU}$, using ordered injective tuples as above. If either target is two, its density is $1-1/|S|$, so the assertion holds.

It suffices to prove twice the indicated bounds at the exact size $m=2^{4096U}$. In a larger set, at least half its $m$-subsets meet one common alternative. For each fixed tuple length $j$, the density normalized by the number of ordered distinct tuples averages exactly over the $m$-subsets. Conversion to the denominator $|S|^j$ only improves this comparison as $|S|$ increases, since $\prod_{i=0}^{j-1}(1-i/|S|)$ increases.

Assume the red choice is available at the exact size. The proof with the colors and targets exchanged is identical. Use $d,U'$ from Section 2. Since $U-U'\ge 7a^2/16$, both $X$ and $Y$ have size at least $2^{4096U'}$. Apply induction with targets $d,b$ on each side. A blue success on either side gives blue $b$-clique density in $S$ at least

$$
2^{-2a^2b-16bU'}\ge 2\cdot 2^{-16bU}.
$$

Otherwise apply the selection lemma to get two families, one on $X$ with $\lceil a/2\rceil$ entries and one on $Y$ with $\lfloor a/2\rfloor$. Concatenate their tuples. These tuples have distinct entries, since $X,Y$ are disjoint. It remains to impose red on all triples of positions meeting both sides.

For any family $F$ of these mixed triples let $Z(F)$ count concatenations satisfying the red constraints in $F$. For every $e\in F$ we claim

$$
Z(F)\ge Z(F\setminus\{e\})/8.
\tag{2}
$$

Induct on $|F|$, proving this for every choice of the deleted edge. Put $F_-=F\setminus\{e\}$ and let $F_0$ consist of the constraints in $F$ disjoint from $e$.

Fix all positions outside $e$. The two family memberships now restrict a pair of entries on one side and a single entry on the other. Every other triple constraint restricts at most two of the three entries. Their conjunction can therefore be imposed by three pair tests in (1), including the restrictions on single entries.

Write $V_e$ for the volume of the mixed box of $e$, either $|X|^2|Y|$ or $|X||Y|^2$. For any outside assignment with a completion counted in $Z(F_0)$, the number of such completions is at least $2^{-240U'}V_e$. In fact, start from one completion and vary the three entries in order. At each stage all previous changes have stayed in the two families, so the next nonempty fiber has the promised size. The choices give different final tuples, and the constraints in $F_0$ do not involve the entries being changed.

Thus the number of relevant outside assignments is at most $2^{240U'} Z(F_0)/V_e$. Summing (1) gives

$$
Z(F_-)\le4 Z(F)+2^{-2048U+240U'}Z(F_0).
$$

At most $3a^2$ constraints of $F_-$ meet $e$. The induction hypothesis, applied repeatedly to smaller families, gives $Z(F_0)\le8^{3a^2} Z(F_-)$. Since $U'\le U$ and $a^2\le U$, the error is less than or equal to $Z(F_-)/2$. This proves (2), including the case of a single constraint.

All mixed constraints together cost a factor of at most $8^{\binom a3}\le 2^{a^3/2}$. Including the sizes of the sides and the two selected densities, the resulting red density in $S$ is at least

$$
2^{-2a^3-2-16aU'-a^3/2}\ge 2\cdot 2^{-16aU}.
$$

Here $16a(U-U')\ge 7a^3$. This closes the induction, and setting $a=b=k$ proves Theorem 1. $\square$

## 4. Proof of Theorem 2

We keep track of the domains for every position throughout the recursion. This avoids treating a sparse relation between two coordinates of a previously selected family as if it were a product of two sets.

**Choosing the domains.** With targets $a,b$ and $|S|\ge 2^{4096(k^2+U)}$, we claim there is a list of $a$ domains in $S$ designated red or a list of $b$ domains designated blue. Each domain has size at least $2^{-4U}|S|$. For any three different positions, the three domains are contained coordinatewise in a mixed box of a split passing the local tests for the designated color. Each domain retains at least a $2^{-8k^2}$ fraction of the corresponding side of that split. Domains may overlap at this stage.

Induct on $a+b$ for $2\le a,b\le k$. A target of two is realized by taking $S$ twice, with no triple to check. Suppose a red split is available and put $d=\lceil a/2\rceil$. In this proof $d\le 2a/3$, and $4d^2+2a^2\le4a^2$. Both sides are large enough for induction at $d,b$. If one returns a blue list, keep it. Otherwise concatenate the two red lists, dropping one position if $a$ is odd. In all cases each retained domain has size at least

$$
2^{-4(d^2+b^2)}\,2^{-2a^2}|S|\ge 2^{-4U}|S|.
$$

A triple in a single child already has the required split. For a triple meeting both children, use the present split. Its domains retain at least $2^{-4(d^2+b^2)}\ge2^{-8k^2}$ of the corresponding sides. The blue case exchanges the colors and targets.

At the root use $a=b=k$, producing $k$ domains of one color. Make them disjoint by considering the domains in order of increasing size and keeping $\lfloor |V|/k\rfloor$ unused vertices from each domain $V$. The earlier choices use at most $(k-1)|V|/k$ vertices. Every domain has size at least $2k$, so it retains at least a $1/(2k)$ fraction. Call the disjoint domains $V_1,\ldots,V_k$, in their original positions. Each has size at least $n2^{-9k^2}$, and retains at least a $2^{-9k^2}$ fraction of its side in every split used for a triple involving it.

**Imposing the triples.** Start with the full product $\prod_i V_i$. Let $Z(F)$ count the tuples satisfying any family $F$ of triple constraints in the designated color. All tuples are injective. Again prove (2) by induction on $|F|$ for every deletion $e\in F$. Write $F_-=F\setminus\{e\}$, and define

$$
F_0=\{f\in F_-: |f\cap e|=0\},\qquad
F_1=\{f\in F_-: |f\cap e|\le1\}.
$$

Fix the entries outside $e$ satisfying $F_0$. The remaining constraints of $F_1$ just restrict the three individual coordinates of $e$ to subsets $A_i\subseteq V_i$.

* If one $|A_i|<2^{-20k^2}|V_i|$, there are fewer than $2^{-20k^2}\prod_{i\in e}|V_i|$ completions for $F_-$. Summing over such outside choices costs at most $2^{-20k^2}Z(F_0)$.
* Otherwise the box $\prod_{i\in e} A_i$ retains at least a $2^{-29k^2}$ fraction in each coordinate of the split associated to $e$. Every constraint in $F_-\setminus F_1$ is a pair test on this box. Apply (1) on this subbox. Its volume counts the completions for $F_1$ exactly.

Together these give

$$
Z(F_-)\le 4Z(F)+2^{-20k^2}Z(F_0)+2^{-16k}Z(F_1).
$$

At most $3k^2$ constraints of $F_-$ meet $e$, and at most $3(k-3)$ share a pair with it. Induction therefore bounds the two errors together by

$$
\left(2^{-20k^2}8^{3k^2}+2^{-16k}8^{3k}\right) Z(F_-)
\le \tfrac12 Z(F_-).
$$

This proves (2). The distinction between $F_0$ and $F_1$ is what permits a linear exponent in the local error. Only constraints sharing a pair are charged against that error. The count is over the entire list of $k$ positions, including triples that arise at earlier splits.

Finally the number of ordered cliques in the chosen color is at least

$$
\left(n2^{-9k^2}\right)^k 8^{-\binom k3}
\ge n^k2^{-10k^3}.
$$

This proves Theorem 2. $\square$

**A smaller family of tests suffices in Theorem 2.** Each pair test used in its proof has a special form. Fix a set of at most $k-3$ outside vertices. Accept a pair if it forms a triple of the designated color with every one of those vertices. The three tests can use different subsets of a common set of at most $k-3$ vertices disjoint from the subbox. Indeed, for each pair in $e$, the relevant outside entries are precisely the third entries in constraints of $F_-\setminus F_1$ using that pair. The disjoint domains keep all these outside entries out of the subbox. Thus Theorem 2 still holds if (1) is required only for these tests. This restriction need not cover the two-coordinate family memberships used in Theorem 1.
