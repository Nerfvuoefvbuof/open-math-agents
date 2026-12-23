# Triples meeting three different cliques

Consider the [nested construction](Common.md#iterating-the-intersections). On a path following the red choices, two vertices of an earlier clique and one later vertex always give red. We can select the path and thin its cliques so that **every triple meeting three different cliques is blue**. We can also make all triples with two vertices in the later clique blue. The cost is a shorter path.

## 1. Result

Let $n\ge 2^{t^2}$ for sufficiently large $t$. Each triple is red or blue, each 26-set contains at least 572 blue triples, and there is no blue $t$-clique. Every red triple contains an edge of a graph $G$. We can allow any density for $G$ in this argument.

Use the [same assignment](Common.md#1-results). Let $F$ be the edges of $G$ having at least $13n/14$ red completions. Assign each red triple avoiding $F$ to any one of its edges in $G$. Let $P$ consist of edges receiving at least $\sqrt n$ assignments. All conclusions hold for every fixed assignment.

**Theorem.** There are absolute constants $c,c'>0$ such that for any integers $m,h\ge2$ with
$$
m^{14}h^{26}\le c\,t/\log_2 t
$$
there are disjoint sets $A_1,\ldots,A_m,Z$ forming a single clique of the **graph** $P$, with
$$
|A_i|=h,\qquad |Z|\ge c'\left(\frac{t^2}{m\log_2 t}\right)^{1/5}.
$$
Regard $Z$ as the last group. The triple colors are as follows.

| Positions | Color |
| --- | --- |
| Three different groups | Blue |
| Two in an earlier group, one in a later group | Red |
| One in an earlier group, two in a later group | Blue |
| Three in $Z$ | Blue |
| Three in one $A_i$ | Unspecified |

Thus **every** choice of one vertex per $A_i$ extends $Z$ to a blue clique of size $m+|Z|$. For fixed $h$, one can take $m$ of order $(t/\log t)^{1/14}$. Both $m$ and $h$ can have order $(t/\log t)^{1/40}$.

If the colors of $A_i A_j A_j$ for $i<j\le m$ are left unspecified, the sufficient condition improves to
$$
m^{14}h^{13}\le c\,t/\log_2 t.
$$
We still get all three-group triples blue, all $A_iZZ$ blue, and the same extension of $Z$. In this version $m,h$ can both have order $(t/\log t)^{1/27}$.

**The common neighborhoods survive.** At every step $j$ there are at least $n^{89/100}$ outside vertices that give blue with all pairs of $A_j$, red with every pair internal to any one preceding $A_i$, and blue with every pair from two different groups among $A_1,\ldots,A_j$. After the last step at least $n^{89/100}$ outside vertices give red with all pairs internal to each $A_i$, blue with all pairs crossing two groups including $Z$, and blue with every pair in $Z$. Each such witness is adjacent in $P$ to all vertices of the indicated groups. The choices at step $j$ concern just the prefix through $j$.

The conclusion concerns a carefully chosen path. The proof does not recolor a given path or require arbitrary previously selected cliques to have this property.

## 2. Starting sample and the graphs to avoid

By [the 13-set packing](Edges.md#2-finding-a-large-set-with-no-large-clique-of-heavy-pairs) there is a set $W$ of size $\Omega(n)$ with no $F$-clique of order $M=Ct^{40}$ for an absolute integer $C$. Take a uniform sample of $\lfloor n^{1/5000}\rfloor$ points from $W$. Fix a sample satisfying three conditions.

1. Every sampled red triple has an edge in $F\cup P$. There are at most $n^{5/2}$ missed triples in the host by the load threshold, so the expected sampled count is $o(1)$.
2. There are no 17 distinct vertices with five designated vertices such that every triple meeting those five is red. To see this using only the 26-test, drop one of the other twelve positions and apply [duplication](Routing.md#duplicating-positions) to the remaining sixteen roles. Triple each of the five designated roles. This leaves at most
$$
5\left(3\cdot23+1\right)+\binom{11}{3}=515<572
$$
unrestricted triples. They either repeat a tripled role or use only the eleven other roles. For independent uniform draws in $W$, if the probability of the required triples on sixteen roles is $p$, the enlarged probability is at least $p^{243}$ by conditional convexity. Success requires a collision, so $p^{243}\le325/|W|$. The union bound over even 17 sample positions is $o(1)$ since $17\cdot243<5000$. Conditioning the original fixed number of draws on distinctness costs at most a factor two.
3. For each list of at most $t^2$ host vertices, prescribe a color with an outside point for every pair on the list and require $P$-adjacency to the list. If fewer than $2n^{89/100}$ points satisfy these requirements in the host, fewer than $t^4$ such points lie in the sample. Indeed, for any fixed specification the probability of failure is at most
$$
\binom{\lfloor n^{1/5000}\rfloor}{t^4}
\left(\frac{2n^{89/100}}{|W|}\right)^{t^4}
\le n^{-t^4/10}
$$
for large $t$. There are at most $(t^2+1)n^{t^2}2^{t^4}$ specifications. This last condition lets us pass from large sample neighborhoods to large host neighborhoods.

Use $E$ for the graph of all pairs outside $F$, and $H$ for the graph of pairs outside $F\cup P$. As in [the sample argument](Common.md#2-preparing-a-sample-in-any-large-subset), $H$ has clique number below $t$, $P=E\setminus H$, and any current pool $U$ of size at least $D=2M$ has a vertex of $E$-degree at least $|U|/D$ inside $U$.

We construct temporary groups $Y_i$ of size $r$, where
$$
r=128mh^2\quad\text{or, for the version without } A_iA_jA_j\text{ control,}\quad r=128mh .
$$
The pool after stage $i$ consists of common red completions for every pair of $Y_i$, as well as of all earlier groups. Maintain a family of graphs called forbidden graphs, initially just $H$. For each selected $Y_i$ add one graph for every 13-set $T\subseteq Y_i$. Its edges are the pairs $uv$ in the later pool with $xuv$ red for every $x\in T$.

**Each added graph has clique number less than $t$.** Otherwise take any thirteen vertices $S$ of a $t$-clique in it. All mixed triples between $S,T$ are red in both directions. Since $2\binom{13}{3}=572$, the 26-test forces every internal triple on each side to be blue. Varying $S$ gives a blue $t$-clique. Consequently a pair avoiding all forbidden graphs gives red with at most twelve points of each earlier $Y_i$.

## 3. Paying for earlier constraints only once

Here the total number of forbidden graphs is at most $1+m\binom r{13}$. We need repeated selections in which all pairs used avoid all current forbidden graphs. Charging their clique numbers afresh at each stage would waste a factor of order $m$.

Fix $L=t^{100}$, $q=t+26$ and $b=1+q(6r+1)$. For large $t$, $m,r\le t$ and $L\ge D(1+m\binom r{13}+6q+2)$. On the current pool $S$ let $\Phi(U)$ be the sum of the clique numbers of the current forbidden graphs restricted to $U\subseteq S$. Choose $V\subseteq S$ maximizing
$$
|V| L^{-4\Phi(V)} .
$$
Comparing to $S$ and then to subsets of $V$ gives
$$
|V|\ge |S|L^{-4(\Phi(S)-\Phi(V))},\qquad
|U|\le |V| L^{-4(\Phi(V)-\Phi(U))}\quad(U\subseteq V). \tag{1}
$$
We will have room for a uniform sample of $s=L^{3b}$ points in $V$. The total size calculation is in Section 5.

### Why most samples need few restrictions

Given a forbidden graph and a vertex of a pool, restricting to its neighborhood in that graph drops the graph's clique number by at least one. All other clique numbers are nonincreasing. Starting with $V$, any ordered sequence of $b$ such restrictions, each centered at a point still present, therefore leaves at most $|V|L^{-4b}$ points by (1).

Use [the disagreement procedure](Common.md#3-comparing-the-colors-given-by-two-vertices) on the sample, replacing the single graph $H$ there by the current family of forbidden graphs. Include every forbidden graph when restricting to a neighborhood of relative size above $1/L$, and discard the neighbors in all these graphs when taking a reference or a pivot. Use $E$ for the degree guarantee. When the fixed graphs all have maximum degree at most the current size divided by $L$, the choice of $L$ ensures that each step keeps at least a $1/L$ fraction. On the retained pairs, membership in $E$ and avoidance of $H$ guarantee membership in $P$.

Suppose a configuration has not yet been found. The steps other than the forbidden-graph restrictions number at most $b$. There is one reference choice, at most $q$ pivots, and at most $6rq$ disagreement restrictions in total. Each pivot introduces six graphs, with sum of clique numbers at most $6r$. In more detail, these graphs record disagreement between the reference and the pivot on a pair, split by the reference color and by which of the three pairs receives the red triple. A clique of order $r$ in one graph on usable pairs is already a success. Each graph is formed on the retained pool after the pivot choice, using only pairs in $E$ outside all forbidden graphs. If the pivot procedure finishes, the middle vertex determines every triple color in the sequence of pivots, giving a red 26-clique or a blue $t$-clique. Both are excluded.

If the procedure reaches a $b$th forbidden-graph restriction, at least $s/L^{2b}=L^b$ sample points remain. Forget all intervening steps and replay the $b$ forbidden-graph restrictions alone on $V$. Their centers are still present at their respective steps, and the final set contains all those surviving sample points. We bound the probability that such a sequence exists.

Write $g$ for the number of current forbidden graphs. There are at most $(sg)^b$ choices of ordered sample indices for the distinct centers and of graphs. Expose just the centers for a fixed choice. An invalid sequence can be ignored. For a valid sequence the final intersection has at most $|V|L^{-4b}$ points, with all centers excluded. The remaining sample positions are uniform without replacement. The probability of at least $L^b$ hits is at most
$$
\binom{s}{L^b}(2L^{-4b})^{L^b}
\le (2L^{-b})^{L^b}.
$$
Even after multiplying by $(sg)^b$ this tends to zero, uniformly in the stages. This handles adaptive choices without a union bound over the vertices of the host. With probability at least half the sample therefore contains the desired configuration.

### What one selection provides

Double count configurations as in [the witness count](Common.md#counting-common-witnesses). At least half the $s$-sets in $V$ contain an $r$-clique $Y$ and two opposite witnesses, with all pairs on the $r+2$ points in $P$ and outside all current forbidden graphs. There are at least $(|V|/s)^{r+2}/2$ such configurations and at most $3|V|^r$ choices of $Y$ and assignment type. Some $Y$ has at least
$$
|V|/(6s^{r+2})
$$
witnesses of each color. Every pair within $Y$ or between $Y$ and either witness set avoids the earlier forbidden graphs. No condition on pairs *within* a witness set is needed.

## 4. Making the color independent of the last vertex

At stage $j$ choose $Y_j$ by Section 3. For each $i<j$, $y\in Y_j$ and witness $z$ of either color, form the list
$$
C_i(y,z)=\{x\in Y_i:xyz\text{ is red}\}.
$$
This has size at most twelve because $yz$ avoids every earlier forbidden graph. Partition each witness set separately by the vector of all these lists. There are at most $(r+1)^{12(j-1)r}$ vectors, by listing up to twelve elements in order with padding. Keep a largest class on each side. Save the blue class for the alternative choice at this stage and continue inside the red class. Only then add the graphs for $Y_j$.

For $y\in Y_j$ let $C_{ij}(y)$ be the union of the two fixed lists, one for each class. It has size at most 24. Thus for $x\in Y_i$ outside this list, $xyz$ is blue for **every** $z$ in either class. This includes the entire rest of the red path and any later alternative. For distinct $y,y'\in Y_j$ the list
$$
R_{ij}(y,y')=\{x\in Y_i:xyy'\text{ is red}\}
$$
also has size at most twelve, since the pair $yy'$ itself avoids all earlier forbidden graphs. Set the diagonal list to be empty. In the version leaving the reverse colors unspecified just use empty lists for all $R_{ij}$ in the selection below.

## 5. Total size and a final blue clique

All logarithms in this calculation are base two. The sum of the decreases $\Phi(S)-\Phi(V)$ in (1) over the entire construction is at most
$$
t\left(1+m\binom r{13}\right).
$$
Indeed $H$ starts with clique number below $t$, each new graph adds less than $t$, and restriction can only decrease the existing clique numbers. The same accounting includes any further forbidden-graph restrictions in the final step. This is the reason for optimizing before each sample.

The remaining losses in the logarithm of pool size over the $m$ stages are at most
$$
m\log_2(6s^{r+2})+12m^2r\log_2(r+1)
=O(mr^2t\log t+m^2 r\log t).
$$
Including (1), the total is $O(mr^{13}t\log t)$ since $m,r\le t$. This is at most a sufficiently small constant times $t^2$ by the respective hypotheses of Section 1. The same bound allows space for the next sample since $\log_2 s=O(rt\log t)$. In particular we can leave at least $n^{1/10000}$ points throughout by taking $c$ sufficiently small. Every saved alternative is also at least this large. All bounds on prefix costs use only the number of graphs added so far, so the estimate applies successively from the first stage.

### Choosing the terminal vertices

We give the details to ensure that two vertices in the terminal group and one earlier vertex can also have prescribed color. Put
$$
a=\left\lfloor c_1\left(\frac{t^2}{m\log_2 t}\right)^{1/5}\right\rfloor
$$
for an absolute sufficiently small $c_1>0$. Run the [binary tree procedure](Routing.md#2-a-bound-from-just-the-27-vertex-test) on the final red pool with target $a$ blue decisions and five red decisions. Before each insertion do the following.

1. Restrict to a neighborhood in a forbidden graph whenever its degree exceeds the current pool size divided by $L$. As before, these steps are charged to the total clique number.
2. At pool size $u$ take a vertex $v$ with at least $u/D$ neighbors in $E$. Keep these neighbors, discarding neighbors in any forbidden graph. At least $u/L$ remain, all joined to $v$ in $P$.
3. For every remaining $w$ the record $\{x\in Y_i:xvw\text{ is red}\}$ has size at most twelve for each $i$. Keep a largest class by the vector of these records over $i$, at a cost of a factor at most $(r+1)^{12m}$. Denote the fixed lists by $J_i(v)$. For every vertex $w$ inserted later or left in the final pool, $xvw$ is blue whenever $x\in Y_i\setminus J_i(v)$.

Now insert $v$ starting at the root. At a node with earlier vertex $u'$ take the red child if at least a fraction $1/(2a)$ of the remaining pool gives red with $u',v$, and take the blue child otherwise. Restrict to that color before continuing. Install $v$ at an empty node. After five red decisions store it at the corresponding terminal location. Stop when a path makes $a$ blue decisions.

Two vertices passing through a common child give the child's color with the parent, by the restriction made at the earlier insertion. Thus twelve vertices at one terminal location together with the five red ancestors would violate condition 2 in Section 2. The [tree capacity recurrence](Erdos161Routing.lean) therefore gives a path with $a$ blue decisions within $12\binom{a+5}{5}$ insertions. The $a$ ancestors making blue decisions form a blue clique $Z_0$. Also, each pair of them gives blue with every point still in the pool, by the restriction made when the later of that pair was inserted.

The additional cost per insertion apart from the charged restrictions is at most
$$
\log_2 L+12m\log_2(r+1)+5\log_2(2a)+1=O(m\log t),
$$
using $(1-1/(2a))^a\ge1/2$. Thus the additional cost is $O(a^5m\log t)$, small enough to leave at least $n^{1/20000}$ points by the choice of $c_1$. This also guarantees all required degree steps. All inserted vertices, including $Z_0$, form a clique of $P$ and are adjacent in $P$ to all $Y_i$.

## 6. Selecting the groups backwards

Process $i=m,m-1,\ldots,1$. Given the already selected $A_j$ for $j>i$, exclude from $Y_i$ all the lists
$$
C_{ij}(y)\quad(y\in A_j),\qquad
R_{ij}(y,y')\quad(y,y'\in A_j).
$$
At most $m h(24+12h)$ vertices are lost, or at most $24mh$ in the version ignoring reverse colors. In each case at least $r/2+h$ candidates remain.

We also control the effect on $Z_0$. For each available $x$ give it cost
$$
w_i(x)=|\{v\in Z_0:x\in J_i(v)\}|.
$$
The sum over all candidates is at most $12|Z_0|$. Take $h$ vertices of smallest cost as $A_i$. At each choice at least $r/2$ candidates remain, so the total cost in this group is at most $24h|Z_0|/r$. After all the choices discard each $v\in Z_0$ for which some $J_i(v)$ meets $A_i$. At most $24mh|Z_0|/r\le |Z_0|/2$ are discarded. Write $Z$ for the survivors.

For $i<j<k$, any $x\in A_i,y\in A_j,z\in A_k$ give blue because $x\notin C_{ij}(y)$ and $z$ was in the continuing class at stage $j$. The same statement applies when $z\in Z$. For the reverse direction with $y,y'\in A_j$ use $x\notin R_{ij}(y,y')$ in the stronger version. For two vertices of $Z$, use the lists of the earlier insertion to obtain blue with all $A_i$. Every triple with two vertices of $A_i$ and one later vertex is red by the original common-neighborhood choices. This proves the table.

The same lists apply to points still in the pool after the last insertion. For each saved blue class, the union in $C_{ij}(y)$ included the alternative at $j$, and the class was inside the continuing class from every preceding step. These facts give all the asserted witness colors. Each of the lists of vertices on which they are prescribed has length at most $mh+a\le t^2$. The saved classes and the final pool contain more than $t^4$ points, so condition 3 of Section 2 lifts the bounds to at least $n^{89/100}$ witnesses in the host. Indeed condition 3 gives at least $2n^{89/100}$ before excluding any later selected vertices, and there are at most $t^2$ such vertices.

## 7. What is checked and what remains

The [Lean file](Erdos161Nested.lean) proves the maximizing-set inequalities, the potential decrease along a sequence of fixed-graph restrictions, and the short-list bound. The theorem **thin** performs the backward selection for arbitrary lists subject to the size bounds. **all_blue** proves the three-group and reverse color conclusions from the lists. The file also checks the 26-vertex calculation, the available room, and the cost inequalities for keeping half the terminal clique. The probability estimates, adaptation of the selection and routing procedures, combined construction with costs, and asymptotic bounds are written proofs.

After building Erdos161Common.olean, run

~~~sh
lake env lean -o Erdos161Nested.olean Erdos161Nested.lean
~~~

The earlier obstruction from triples meeting three cliques is removed on the selected path. Yet a blue clique using a later vertex can use at most one vertex of each earlier group, because any two there give red with that later vertex. One point from the final outside pool can also be added, so the guarantee is $m+|Z|+1$. The proved lower bound for this size is still below $t$. The many outside completions control triples with one outside point. Two arbitrary outside points can still give red with an earlier point. The [local Ramsey question](Cover.md#1-statements-and-quantifiers) and the full triples case remain unresolved.
