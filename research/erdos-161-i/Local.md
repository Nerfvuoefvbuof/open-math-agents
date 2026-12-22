# Simultaneous local obstructions in arbitrary triple colorings

**Partial result for Erdős 161(i).** Fix a color and suppose it has no clique of size $k$. On $2k$ positions we can impose a single family of constraints in that color and find more than $k/3$ disjoint triples of positions left out of the family. For at least half of the surviving tuples, at least half of these disjoint triples exhibit a strong bias against the desired color, with explicit lower bounds on how many replacements are allowed. The bounds are most informative on large vertex sets. This holds for **every coloring**. It does not rule out these biases in both colors.

[Lean](Erdos161Local.lean) verifies the fixed and variable position theorems in Sections 1–3. Section 4 is a written argument giving a criterion equivalent to the missing Ramsey bound. Two further written results explain [how to combine local tests at different splits](Mixed.md) and [why the earlier reference colorings can fail](Barrier.md).

## 1. What the tests measure

Take $t$ positions and a nonempty family $W$ of maps from the positions to the $n$ vertices. For the main application choose all injections, with $n\ge t$. Write $b$ for the chosen color. A constraint on a triple of positions requires three distinct values forming a triple of color $b$. Let $A(F)$ be the tuples in $W$ satisfying all constraints in a family $F$, and $Z(F)=|A(F)|$.

For $x\in A(F)$ and a triple $e\notin F$, keep all entries outside $e$ fixed to those of $x$. Count the allowed replacements of the three entries under four descriptions.

| Count | Constraints imposed in addition to membership in $W$ |
| --- | --- |
| $V$ | Members of $F$ disjoint from $e$ |
| $U$ | Members of $F$ meeting $e$ in at most one position |
| $L$ | All members of $F$ |
| $J$ | All members of $F$ and also $e$ |

The counts include the original entries when allowed. For positive integers $B,R$ call $e$ a **local obstruction at $x$** if the original entries fail the constraint on $e$ and

$$
BJ\le16L,\qquad U\le16 B^{3t}L,\qquad V\le16 R^3L. \tag{1}
$$

This is `Local161.Strong`. The first inequality bounds the desired color fraction. The other two guarantee many replacements.

For all injections, $V=(n-t+3)(n-t+2)(n-t+1)$. The $U$ choices are the distinct triples in a product of three subsets of the unused vertices, since each new constraint restricts one entry. To get $L$ we impose at most $3(t-3)$ further pair conditions. Each asks that a pair form a triple of color $b$ with one of the fixed outside entries. The $L$ surviving choices thus give a test of the kind used in the [earlier comparison argument](Structure.md#3-transferring-a-count-through-a-change-of-colors). The $U$ and $V$ bounds track the cost of the pair restrictions and the total cost separately. For general $W$ the counts are taken within $W$, which can itself impose arbitrary relations.

## 2. The simultaneous conclusion

Fix $t\ge k\ge3$ and an integer $B\ge16$. Take $R=B^{t^2}$. Choose $F$ maximizing

$$
B^{|F|}Z(F).
$$

Then $Z(F)\ge |W|B^{-|F|}$ by comparison with the empty family. For every omitted triple $e$, at least three quarters of $A(F)$ exhibit (1) and fail the constraint on $e$.

If the coloring has no $k$-clique of color $b$, there is a set $M$ of pairwise disjoint omitted triples with

$$
3|M|>t-k.
$$

For at least half of $A(F)$, at least half of $M$ are local obstructions at the same tuple. These statements are `Local161.Peak.locally` and `Local161.simultaneous`.

For example, take $t=2k$, $B=64$ and all injections. There are at least

$$
\tfrac12\,64^{-\binom{2k}{3}}\,|W|
$$

tuples with more than $k/6$ disjoint local obstructions. At each one, the original triple has the opposite color, at most a quarter of the $L$ replacements have color $b$, and

$$
L\ge 2^{-36k-4}U,\qquad L\ge 2^{-72k^2-4}V.
$$

The triples can depend on the tuple. The replacements are counted by varying one triple at a time. Simultaneously carrying out arbitrary replacements on different triples can violate other constraints.

**Proof.** For any family $H$ of omitted triples, maximality gives

$$
Z(F\cup H)\le B^{-|H|}Z(F).
$$

Deleting $j$ constraints can increase the count by at most $B^j$. To pass from $L$ to $U$ we delete at most $3t$ constraints, each specified by a pair in $e$ and a third position. To pass from $L$ to $V$ we delete at most $3t^2$, by specifying one position of $e$ and two others. These comparisons are for total counts before the outside entries are fixed.

Group the surviving tuples by their outside entries. Each group contains $L$ tuples. In groups with $BJ>16L$, the sum of the $L$ values is at most $B Z(F\cup\{e\})/16\le Z(F)/16$. The groups with $U>16B^{3t}L$ have total size at most $Z(F)/16$ by the first deletion estimate. The same bound holds for $V>16R^3 L$ by the second. Finally, at most $Z(F)/B$ original tuples satisfy the constraint on $e$. The four exceptional fractions sum to at most $1/4$.

Take a maximal disjoint collection $M$ of omitted triples. All triples among the remaining positions belong to $F$. If $k$ positions remained, any surviving tuple would give a $k$-clique, as every pair of those positions lies in a constrained triple. This proves the bound on $|M|$. Averaging the number of failures of the local obstruction test over $M$ gives at most $|M|/4$ per tuple on average. At least half the tuples therefore have at least $|M|/2$ local obstructions.

## 3. Fewer omissions allow stronger bias

With independent integers $B\ge16$ and $R\ge1$, allow an active set $S$ of positions and constraints $F\subseteq\binom S3$. Put $m(S,F)=\binom{|S|}3-|F|$. Maximize

$$
R^{|S|} B^{-m(S,F)} Z(F). \tag{2}
$$

All $t$ positions remain in the domain. For each omitted triple in $S$, the same three-quarters conclusion holds, with (1) using the new $R$. This is `Local161.Best.locally`.

For a fixed $S$, adding or deleting constraints has the same effect as before. For the $V$ estimate, discard the three positions of $e$ from $S$ and all incident constraints from $F$. There can be no new omitted triples in the smaller active set. Consequently the total count increases by at most $R^3$, however large $B$ is. The argument with the four exceptional fractions now applies unchanged.

Suppose $F_0$ on all $t$ positions has $m_0$ omissions and

$$
R^r |W| B^{m_0}<R^t Z(F_0). \tag{3}
$$

Then (2) at its maximum exceeds $R^r |W|$, forcing $|S|>r$. In the absence of a $k$-clique of color $b$ the same matching argument gives $3|M|>|S|-k$, with the same simultaneous conclusion. This is `Local161.sharpen`.

For instance, take even $t=2k$, $r=\lfloor3t/4\rfloor$ and suppose $Z(F_0)\ge 2^{-Ct^3}|W|$ for an integer $C\ge0$. If $1\le m_0\le t^3/6$, use

$$
R=2^{(4C+5)t^2},\qquad B=2^{\lfloor t^3/m_0\rfloor}.
$$

Indeed $R^{t-r}\ge2^{(C+5/4)t^3}$ and $B^{m_0}\le 2^{t^3}$, proving (3). This gives more than $k/6$ disjoint omitted triples, with at least half giving local obstructions on at least half of the surviving tuples in the sense of Section 2. The bounds now include

$$
J/L\le 2^{4-\lfloor t^3/m_0\rfloor},
\qquad L/V\ge 2^{-4-(12C+15)t^2}.
$$

Thus $m_0=O(t^2)$ gives exponentially small desired color fraction in $t$, at a cost in $L/V$ independent of $m_0$. For injections, if the available tuples have at most $m_0$ wrong triples in varying positions, pigeonholing their exact sets of wrong triples costs a factor of at most $2^{\binom t3}$ in their count. This can be absorbed by increasing $C$ by one.

## 4. An equivalent bound across scales

This section is a **written proof**. We can use the local tests to express the full endpoint question as a bound on a sum with only logarithmically many terms. The same color must be used at every scale.

Fix an integer $a\ge16$ and an even $t\ge 2$. Use all injections for $W$, with $n\ge t$. Set $R=2^{a t^2}$ and take the list

$$
s=6,12,24,48,\ldots,\qquad s<3a t^2.
$$

For each $s$, maximize (2) with $B=2^s$ in the chosen color $b$. Write $S_s,F_s$ for a maximizing choice and $m_s=m(S_s,F_s)$. Draw a uniformly random tuple from $A(F_s)$. Let $q_s$ be the expected number of omitted triples in $S_s$ that are local obstructions at this tuple. By Section 3,

$$
\tfrac34 m_s\le q_s\le m_s.
$$

**Criterion.** There is no jump at zero density for triples if and only if some integer $a\ge16$ has the following property. For each even $t\ge2$ and all sufficiently large $n$ depending on $t$, every coloring has one color $b$ for which

$$
\sum_{s} s\,q_s \le \frac{a}{8}t^3. \tag{4}
$$

It is enough that suitable choices of maximizers exist. In the forward direction all choices work.

**Proof.** For every real $u\ge0$ define the minimum cost

$$
D(u)=\min_{S,F:\, Z(F)>0}
\left(a t^2(t-|S|)+\log_2\frac{|W|}{Z(F)}+u\,m(S,F)\right),
$$

where $F\subseteq\binom S3$. This gives the same optimizers at $u=s$ as (2). We have $D(0)=0$ and $D(6)\le6\binom t3\le t^3$ by taking all positions and no constraints. Evaluating the optimizer at $s$ at the two neighboring scales gives

$$
D(2s)-D(s)\le s\,m_s\le 2\bigl(D(s)-D(s/2)\bigr). \tag{5}
$$

If there is no jump, the [cubic counting theorem](README.md#three-equivalent-statements) supplies a uniform $C$ and one color with $Z(\binom{[t]}3)\ge2^{-Ct^3}|W|$ for sufficiently large $n$. Here the density is the same for ordered injections and unordered sets. Thus $D(u)\le Ct^3$ at every scale. The right inequality of (5) telescopes to give $\sum_s s q_s\le2Ct^3$. Choose $a\ge\max(16,16C)$.

Conversely, suppose (4) holds. Let $s_*$ be twice the last listed scale, so $s_*\ge3a t^2$. The left inequality of (5) yields

$$
D(s_*)\le t^3+\tfrac43\sum_s s q_s
\le (1+a/6)t^3<\tfrac a4 t^3 .
$$

At a minimizing pair $S,F$ for $s_*$, this implies $t-|S|+3m(S,F)<t/4$ and $Z(F)>2^{-a t^3/4}|W|$. Delete all positions of the omitted triples from $S$. More than $3t/4$ positions remain, and all their triples are constrained. Fix $d=t/2$ of them. Restricting a uniform injection to these positions gives a uniform injection on $d$ positions. Thus a fraction at least $2^{-2a d^3}$ of the $d$-sets are monochromatic in color $b$. Since this works for every $d$, the cubic counting theorem gives no jump.

**A finite consequence for arbitrary colorings.** If $t=2k$ and there is no monochromatic $k$-set, then in each color every admissible $S,F$ with $Z(F)>0$ satisfies $|S|-3m(S,F)<k$. Hence $D(s_*)> a t^3/2$ and

$$
\sum_s s q_s > \tfrac34(a/2-1)t^3.
$$

This consequence holds for every integer $a\ge16$. When $n$ is small compared with $R$, (1) may detect a single replacement. In a hypothetical family with $\log_2 n/k^2$ unbounded, $a$ can be fixed first and $n$ taken so large that the lower bound on $L$ forces very many replacements.

**What is missing.** The estimates are compatible with a large sum in both colors. Proving (4) for a single uniform $a$, or disproving its stated quantifiers, would resolve the endpoint. The finite implication alone gives neither conclusion.

## Verification

In the [pinned Lean checkout](README.md#verification-and-sources), put the three files in the project root after building the threshold dependency and run

```sh
lake env lean -o Erdos161Multiplicity.olean Erdos161Multiplicity.lean
lake env lean -o Erdos161Structure.olean Erdos161Structure.lean
lake env lean Erdos161Local.lean
```

The six axiom reports in the [new file](Erdos161Local.lean) use only `propext`, `Classical.choice` and `Quot.sound`. The numerical examples, the argument of Section 4 and the two accompanying notes are written mathematics.
