# Three local counts and an unconditional bound

The [local Ramsey question](Cover.md#1-statements-and-quantifiers) asks for a blue $t$-clique at $n\ge2^{C_Kt^2}$. I do not have that bound. Here are two reductions and a weaker unconditional estimate.

* For this question one can keep **only the counts on 25, 26 and 27 vertices**. With a change of constants the covering graph can be replaced by a bound on the size of a family of red triples sharing no pairs.
* The 27-vertex count alone forces a blue $t$-clique for $n\ge 2^{O(t^5\log t)}$, even with no graph assumption. Equivalently it guarantees a blue clique of size $\Omega((\log n/\log\log n)^{1/5})$.
* A [separate argument](Completions.md) uses the graph and the 26-vertex count to reach the proposed scale under an extra hypothesis on the number of red completions of its edges.

## 1. Reducing fourteen tests to three

Let $H(v)=\binom v3$ and $L(v)=\max(0,39v-582,78v-1456)$. For a fixed $K>0$ a covering graph has edge density at most $K/t$ and contains at least one pair from every red triple. Consider the following assertion, quantified over all fixed $K>0$ with the constant $C_K$ allowed to depend on $K$. On $n\ge2^{C_Kt^2}$ vertices, for all sufficiently large $t$, such a covering graph and the three indicated lower bounds on the count of blue triples in every subset of the given size force a blue $t$-clique.

| Subset size | 25 | 26 | 27 |
| --- | --- | --- | --- |
| Minimum blue count | 494 | 572 | 650 |

**This assertion is equivalent to the fourteen-test assertion.** Clearly the three-test assertion would suffice. For the converse we will pass to a smaller sample, retaining a fixed positive power of the original size. We make no claim that the three tests imply all the others pointwise in the original coloring.

### Duplicating positions

For a pattern of required red triples on labeled positions take independent uniform draws with replacement, counting any required triple with a repeated vertex as a failure. If success has probability $p$, replace one position by $b$ copies. Keep all other requirements, and require each triple involving that position separately for every copy. The new probability is at least $p^b$. Indeed conditioning on the other draws gives the $b$th power of the original conditional probability, so the claim follows by convexity. Success after a series of replacements therefore has probability at least $p^D$, where $D$ is the product of the multiplicities. The probability of any collision among $v$ final draws is at most $\binom v2/n$.

Suppose the three tests hold. The 28-test follows by averaging the 27-test, since $28\cdot650=25\cdot728$. For $15\le v\le24$ consider any labeled pattern requiring all but $h\le L(v)-1$ triples to be red. Double $y=26-v$ of its positions, chosen uniformly without replacement. The enlarged pattern leaves $24y$ triples unrestricted because of two occurrences of one original label. The other $H(26)-24y$ triples use three distinct labels. By symmetry the expected number of unrestricted triples is
$$
24y+h\frac{H(26)-24y}{H(v)}<572 .
$$
The ten strict comparisons are [checked in Lean](Erdos161Routing.lean). Choose a doubling with fewer than 572 unrestricted triples. It cannot succeed injectively. Consequently $p^{2^y}\le325/n$, and $p<n^{-1/4096}$ for all sufficiently large $n$, since $2^y\le2048$.

Take a uniform sample without replacement of $m=\lfloor n^{1/200000}\rfloor$ vertices. Conditional on distinctness a fixed pattern on $v$ slots has probability at most $2p$ for large $n$. Summing over the finitely many patterns and their labeled placements in the sample, the chance of any violation at sizes 15 through 24 is $O(m^{24}n^{-1/4096})=o(1)$. The expected graph density stays at most $K/t$, so some such sample satisfies every test with graph density at most $2K/t$. A blue $t$-clique there is also one in the original coloring. For instance the exponent $200001(C_{2K}+1)$ suffices if $C_{2K}$ works for the fourteen tests.

### A formulation using only triples

Equivalently one can replace the graph hypothesis by a bound $Kn^2/t$ on the maximum size of a collection of red triples any two of which intersect in at most one vertex. A covering graph uses a distinct edge for each triple in such a collection. Conversely take an inclusion-maximal collection. The graph formed by all its pairs covers all red triples by maximality and has at most $3Kn^2/t$ edges. The constants can change because the assertion ranges over every fixed $K$.

### First-price costs alone

This also identifies the same Ramsey question for the [sparse exact cycle](Cover.md) with just the two first-price cost bounds. Indeed under those bounds, [the sampling construction](CyclePaths.md#3-choosing-the-samples) supplies the three counts by taking successor load zero. As in [the two-price extraction](Cover.md#2-from-a-cycle-to-one-local-coloring), choose one retained part of graph density $O(1/T)$ and require at most twice its expected sampled density. No second-price comparison is needed here. If the local assertion holds, choosing sufficiently large fixed $a$ gives the contradiction. If it fails, the [reverse construction](Cover.md#3-from-a-failure-to-a-host-with-two-cycles) already gives both price bounds. This reasoning concerns cost bounds and leaves open which pattern optimizes the cost.

## 2. A bound from just the 27-vertex test

Call a set of seventeen distinct vertices a witness if five designated vertices form its core and every triple meeting the core is red. There is no condition on the other twelve vertices. We first show that avoiding any 27-set with fewer than 650 blue triples makes witnesses rare.

In the independent experiment above, triple every core position, leaving the twelve other positions single. Of the 27 positions, at most
$$
5\big(3\cdot24+1\big)+\binom{12}3=585
$$
triples are unrestricted. They use two or three positions from one tripled role, or lie entirely in the twelve remaining positions. Since $585<650$, all successful draws have a collision, giving $p^{243}\le351/n$. Sampling $m=\lfloor n^{1/5000}\rfloor$ vertices without replacement now gives a sample with no witness. Indeed the expected number of labeled witnesses is at most $2m^{17}(351/n)^{1/243}=o(1)$.

We give the tree argument for such a sample. It adapts the reservoir and biased pair choices in [Conlon, Fox and Sudakov, *Hypergraph Ramsey numbers*, Section 2](https://arxiv.org/pdf/0808.3760#page=5). The stopping condition here uses the five core vertices and the twelve unrestricted positions.

Start with the entire sample as a pool. Repeatedly take one vertex $y$ out of the pool. Insert it into a rooted binary tree, starting at the root. At any occupied node with vertex $x$, take the red branch if at least a fraction $1/(2t)$ of the current pool forms a red triple with $x,y$, and the blue branch otherwise. Restrict the pool to vertices giving the selected color before continuing. At an empty node install $y$. Stop descent after the fifth red decision and store all vertices reaching this terminal location together.

For any node $x$, every pair of vertices routed through its same child forms a triple of that child's color with $x$. Indeed when the earlier of the two was inserted, the later was still in the pool and survived the restriction. This property also applies to vertices stored at a terminal location.

* A path with $t$ blue decisions gives a blue $t$-clique on the ancestors making those decisions. In each triple use the earliest ancestor.
* Twelve vertices at one terminal location give a witness together with its five red-decision ancestors. In a required triple its earliest vertex is such an ancestor.

If neither event occurs, an upper bound $B(a,b)$ for the number of insertions in a subtree with $a$ red and $b$ blue decisions remaining is given by
$$
B(0,b)=11,\qquad B(a,0)=0\quad(a>0),\qquad
B(a,b)=1+B(a-1,b)+B(a,b-1)\quad(a,b>0).
$$
Pascal's identity gives $B(a,b)+1\le12\binom{a+b}{a}$. At most five red and $t$ blue choices occur in any insertion. Hence at least a fraction
$$
(2t)^{-5}(1-1/(2t))^t\ge1/d,\qquad d=2(2t)^5,
$$
of the pool after removing $y$ is retained. A pool of at least $d^{k+1}$ before insertion leaves at least $d^k$ vertices after it, by integer rounding. Thus a sample of size at least $d^{12\binom{t+5}5}$ forces a blue clique or a witness. For $t\ge5$ these steps have a nonempty pool whenever a decision is needed. Taking $n$ at least the 5000th power of this sample bound proves the claimed exponent for all sufficiently large $t$.

## 3. Verification

[Lean](Erdos161Routing.lean) checks the conditional second moment calculation, the ten order reductions, the counting margins, the tree capacity recurrence bound, the per-insertion fraction and integer rounding. The random sampling, pattern embeddings, tree construction and equivalence are written proofs. After building the files through Erdos161Cover.olean, run

~~~sh
lake env lean -o Erdos161Routing.olean Erdos161Routing.lean
~~~
