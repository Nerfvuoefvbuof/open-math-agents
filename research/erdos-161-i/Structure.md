# Quadratic Ramsey bounds for two classes of triple colorings

**Partial result for Erdős 161(i).** Our [Lean proof](Erdos161Structure.lean) gives the quadratic bound for arbitrary binary trees whose triple colors depend on their two branch points. It also proves a counting theorem that transfers this bound to some colorings with many changed triples. Sections 1–3 describe the formal results. Sections 4–5 give written applications and a limitation.

For the unrestricted problem we need a single positive integer $C$ for which every coloring on $2^{Ck^2}$ vertices contains a monochromatic $k$-set, or a proof that no such constant exists. See the [threshold reduction](README.md#three-equivalent-statements). These results do not decide between those alternatives.

## 1. A product bound for an arbitrary coloring

For each set $S$ write $a(S), b(S)$ for the largest sizes of red and blue cliques of triples inside it. Every set of at most two vertices counts as a clique of either color.

A red block consists of two disjoint, nonempty subsets $X,Y$ of $S$ such that **every triple in their union meeting both parts is red**. There is no restriction on triples in a single part. Define blue blocks in the same way.

**Product criterion.** Suppose that in every $S$ of size at least two we can find a red block $(X,Y)$ and a blue block $(Z,W)$ satisfying

$$
|S|^2 \le 2^{D(a(S)+b(S))}|X||Y||Z||W|
$$

for a fixed integer $D\ge 0$. The two blocks may overlap each other. Then the entire vertex set $V$ satisfies

$$
|V|\le 2^{2D(a(V)-1)(b(V)-1)}.
$$

Here and below the size bound is for nonempty vertex sets. The Lean theorem is `Split161.rich_bound`.

**Proof.** Induct on the number of vertices. Write $a=a(S), b=b(S)$ at the current step. Joining largest red cliques from the two sides of a red block gives $a(X)+a(Y)\le a$. Both blue capacities are at most $b$. As the two sides are proper subsets, induction gives

$$
|X||Y|\le 2^{2D(a-2)(b-1)}.
$$

Likewise $|Z||W|\le 2^{2D(b-2)(a-1)}$. The resulting exponent for $|S|^2$ is at most $4D(a-1)(b-1)$, with slack $D(a+b-4)\ge0$. This closes the induction.

## 2. A binary tree with arbitrary colors on pairs of branch points

Use the leaves of a finite rooted binary tree as vertices. Each triple has an upper split where its leaves divide two to one and a lower split separating the two leaves on the same side. Give it a color that is an arbitrary function of **those two nodes**. Neither the shape nor the height of the tree is restricted. For example, in the familiar binary string construction the two nodes record the two first-difference levels, including which side contains the closer pair. Here different nodes at the same level can behave differently. For background on the classical stepping-up construction see [Wigderson's Ramsey theory notes, §10.2](https://ywigderson.math.ethz.ch/math/static/RamseyTheory2024LectureNotes.pdf#page=105).

The recursive definition `Split161.Tree` uses two consequences of this rule. At a split into $L,R$ inside $S$,

* for a fixed vertex outside $S$, all choices of one vertex in $L$ and one in $R$ give the same triple color, and
* for a fixed pair in one child, the color is independent of the choice of a third vertex in the other child.

**Theorem.** With $a,b$ the largest red and blue clique sizes, the number of leaves satisfies

$$
n\le 2^{4(a-1)(b-1)}.
$$

In particular, more than $2^{4k^2}$ leaves force a monochromatic $(k+1)$-set. The Lean statements are `Split161.Tree.rich`, `Split161.Tree.bound` and `Split161.Tree.ramsey`.

**Proof.** We verify Section 1 with $D=2$ on every subset $U$ of at least two leaves. Ignore empty branches, so all the following sizes refer to the leaves in $U$.

Fix a split into nonempty sides $L,R$. For a pair inside $L$, color that pair by its triple with a vertex in $R$. This is well defined. At any split inside $L$, all pairs across the split have one color. Such a pair graph has a red clique and a blue clique whose sizes have product at least $|L|$. To see this, induct from the leaves. With a red split, add the two red clique sizes and take the larger blue size. The product is at least the sum of the two previous products. Reverse the colors for a blue split. Apply the same argument to $R$. The red cliques from the two sides form a red block, and the blue cliques a blue block. The product of the four sizes is at least $|L||R|$.

Let $m$ be the largest size of a smaller side among all such splits. Follow a branch with more leaves at each split, choosing arbitrarily at ties. Collect one representative from each discarded side, then the final leaf. For this sequence $W$ we have $|U|\le m|W|$. In any triple of representatives, its two splits are determined by the first two representatives in sequence order. Hence the triple color is a function of the first two entries. Graph Ramsey applied to that function gives

$$
|W|\le 2^{a(U)+b(U)}.
$$

This last argument is formalized in `Split161.canonical_bound` and `Split161.Tree.collect`. At a split attaining $m$, both sides have size at least $m$. Their four sets therefore have product at least $m^2\ge |U|^2 2^{-2(a(U)+b(U))}$, as required.

## 3. Transferring a count through a change of colors

Let $g$ be a reference coloring on $n>0$ vertices and $c$ a second coloring on the same set. Fix one color $b$. Choose arbitrary sets of ordered pairs $E_{12},E_{13},E_{23}$. Test the ordered triples of distinct vertices whose three corresponding pairs belong to these sets. Let $M$ count tested triples of color $b$ in $g$, and $J$ count those that have color $b$ in **both** colorings.

**Transfer theorem.** Suppose $k\ge3$, $A$ is a nonnegative integer and $g$ has at least $n^{2k}2^{-A(2k)^3}$ unordered $2k$-cliques of color $b$. If every choice of the three pair sets satisfies

$$
M\le 4J + 2^{-((24A+147)k^2+2)}n^3, \tag{1}
$$

then $c$ contains a $k$-clique of color $b$. This is `Transfer161.transfer`.

The formal definition `Relative` allows other positions in a tuple to be fixed as parameters. With these fixed, a test ignoring one of the three positions is exactly a condition on the other two. Apply (1) separately for each choice of the other entries satisfying the external condition $Q$ and sum. Conversely one can take $Q$ always true and use pair tests that ignore the extra entries. The formal error is expressed using integers after clearing denominators.

**Proof.** Use $t=2k$ positions, a subset $S$ of those positions, and a family $F$ of triples of positions inside $S$. Let $Z(S,F)$ count maps of all $t$ positions to vertices for which every triple inside $S$ maps to three distinct vertices of color $b$ in $g$, and every triple in $F$ also has color $b$ in $c$. All positions outside $S$ are free.

Set

$$
R=2^{(8(A+4)+1)k^2},\qquad
G=R^3\,16^{3t^2},\qquad D=4G=2^{(24A+147)k^2+2}.
$$

Maximize $R^{|S|}16^{|F|}Z(S,F)$ over all choices. Starting with every position and no extra constraints gives score at least $R^t n^t 2^{-At^3}$. This exceeds $R^k16^{t^3}n^t$, the crude upper bound if $|S|\le k$. Thus the maximizing set contains more than $k$ positions and has positive score.

Suppose there is an untested triple $e$ of $S$. Denote by $Z_+$ the count after adding $e$ to $F$, and by $Z_-$ the count after deleting the three positions of $e$ from $S$ and all incident constraints from $F$. Keep all $t$ slots in the domain of the maps. We claim

$$
DZ(S,F)\le 4D Z_+ + Z_- .
$$

Fix all entries outside $e$. Each other triple constraint uses at most two entries of $e$, so their conjunction restricts the three pair sets in (1). The constraints disjoint from $e$ decide whether to use this choice of outside entries at all. The additive errors sum to $Z_-/D$ before clearing the denominator, since each surviving outside choice contributes $n^3$ maps to $Z_-$. This proves the claim.

Maximality gives $16Z_+\le Z(S,F)$. Deleting three positions removes at most $3t^2$ constraints, so $Z_-\le G Z(S,F)$. Substitution gives $DZ(S,F)\le DZ(S,F)/2$, impossible. All triples are therefore tested. The map is injective on $S$ because each pair of positions lies in a tested triple. Any $k$ of the images give the desired clique.

**Application to a binary hierarchy.** Fix $t\ge1$ and $n\ge 2^{4t^2}$. Every $2^{4t^2}$-subset of a tree coloring contains a monochromatic $t$-set by the product bound in Section 2. Counting incidences and taking the more frequent color gives at least $n^t 2^{-6t^3}$ such sets in that color. In detail, put $s=2^{4t^2}$. The count is at least $\binom nt/(2\binom st)$, and $\binom nt\ge(n/t)^t$. This calculation is `Transfer161.tree_count`.

Consequently if $n\ge 2^{16k^2}$ and both colors pass (1) relative to the tree with error $2^{-(291k^2+2)}n^3$, then $c$ has a monochromatic $k$-set. This is `Transfer161.robust_tree`.

## 4. Pair labels give a different application

This section and Section 5 are written arguments. Let $k\ge3$, $t=2k$ and $n\ge 2^{4t^2}$. Label the pairs of vertices arbitrarily using $q$ labels, where $1\le q\le t$ and $q\log_2 q\le t$. For each label $i$ specify a preferred triple color $b_i$.

Suppose that on **every** selection of triples by three pair tests, among the $M_i$ tested triples whose three labels are $i$, the number $J_i$ of color $b_i$ satisfies

$$
M_i\le 4J_i + 2^{-(291k^2+2)} n^3. \tag{2}
$$

Then $c$ contains a monochromatic $k$-set. There are no assumptions on triples with different pair labels.

To prove this, put $s=2^{4t^2}$. Every $s$-subset contains a $t$-set with just one pair label. For $q\ge2$, repeatedly select a vertex and retain its largest single-label neighborhood. There are enough vertices to make $q(t-1)+1$ selections because $q^{q(t-1)+1}\le s$ and $1+q+\cdots+q^{q(t-1)}\le q^{q(t-1)+1}$. If the final vertex has no remaining neighbor, assign it any label. At least $t$ selected vertices have the same retained label and give the required set. The case $q=1$ is immediate.

By incidence counting, one label $i$ occurs on all pairs of at least

$$
\frac{\binom nt}{q\binom st}\ge n^t 2^{-6t^3}
$$

different $t$-sets. Define the reference coloring to have color $b_i$ precisely on the triples all of whose pairs carry $i$. Now (2) for that label is exactly the needed comparison in (1) with $A=6$.

In particular, the conclusion holds for any fixed rule on three ordered pair labels that gives a specified color on each constant input. The number of labels can grow on the order of $k/\log k$ under the displayed constraint.

There is a useful necessary condition here. In a coloring avoiding a monochromatic $k$-set, **for every such labeling** there is a label $i$ accounting for at least the displayed number of $t$-sets and on which (2) fails for each of the two choices of preferred color. The two failures may use different pair tests. This follows by applying Section 3 twice to the same label.

## 5. Why the reference coloring matters

Here is a coloring for which no tree passes the comparison for both colors, even though Section 4 settles the example.

Divide $n=5m$ vertices, $m\ge1$, into five equal parts arranged around a cycle. Give a pair label 1 if its parts are adjacent on the cycle and 0 otherwise. Color each triple by the parity of its three pair labels. This satisfies (2) with zero error, using the common label as the preferred color. To apply Section 4 take $5m\ge 2^{16k^2}$.

Every five vertices chosen one per part have the following property. For any two of them $x,y$ there are two others $z,w$ for which the colors of $xzw$ and $yzw$ differ. Indeed the three remaining vertices include one adjacent to exactly one of $x,y$ and one adjacent to both or neither. This holds whether $x,y$ are adjacent or at distance two on the cycle.

In a binary tree restricted to those five leaves, pick the two leaves at a deepest remaining split. Interchanging them in a triple containing two other leaves does not change either branch point. Thus the reference coloring must disagree with the parity coloring on at least one triple of every transversal. Each such triple belongs to $m^2$ transversals, so there are at least $m^3$ disagreements on triples from three different parts.

One of the ten choices of three parts accounts for at least $m^3/10=n^3/1250$ disagreements. Test one vertex from each of these parts in a fixed order, taking $b$ opposite to the constant parity there. Then $M\ge n^3/1250$ and $J=0$, violating (1) for the constants in the tree application.

This example rules out choosing a tree for every coloring on its full vertex set. It does not establish a jump. The remaining problem is to handle arbitrary colorings that evade the sufficient conditions, or to construct colorings avoiding monochromatic $k$-sets beyond every quadratic exponent.

## Verification

Use the [pinned Lean project](README.md#verification-and-sources). After building its threshold dependency, place the original file and the [new file](Erdos161Structure.lean) in the project root and run

```sh
lake env lean -o Erdos161Multiplicity.olean Erdos161Multiplicity.lean
lake env lean Erdos161Structure.lean
```

All six axiom reports in the new file use only `propext`, `Classical.choice` and `Quot.sound`. The incidence argument adapts the earlier `Erdos161Sup.mono_count` from [@TheWaler's proof](https://github.com/lefttosolve2/open-math-agents/pull/9460), with credits in the Lean source. No complete solution has been submitted.
