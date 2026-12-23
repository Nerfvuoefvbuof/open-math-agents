# Erdős 161(i) · Partial results for triples

**Common-receiver bounds allow concentration.** The [seven-part example](Concentration.md) passes the 22- and 23-point exclusions and gives at most $1260 n^{1/100}$ receivers for every qualifying source. Every red link still contains many disjoint dense sets inside every sufficiently large domain. A positive fraction of seven-point configurations have just two blue triples.

[The transfer argument](Concentration.md#6-blue-cliques-and-the-strength-of-the-remaining-problem) shows that proving the quadratic exponent for this family would be equivalent to doing so for $R_3(4,t)$. The examples refuting the proposed exclusion have blue cliques. The full triples case remains open here. [Selecting pivots on specified pairs](SupportedPairs.md) gives another sufficient condition that allows unrestricted overlap on the other pairs.

[Lean](Erdos161Concentration.lean) checks twelve finite steps. An [integer enumeration](check_concentration.py) checks the thresholds for one and several roles. The construction, probability estimates and selection arguments are written proofs. See [verification](Concentration.md#7-verification) for commands.

**Selecting a blue clique from sparse red links.** Two conditional proofs reach $2^{O(t^2)}$.

* [Sparsity on smaller sets](ThinLinks.md) allows common-receiver steps to alternate with steps using only one red link. Failure forces concentrated link graphs on the same large set where compatible receivers are sparse. A link with low overall edge density must then contain many disjoint sets of much higher density.
* [Overlap of sparse sets](LinkOverlap.md) uses single-scale triangle counts under an additional bound on pair frequencies or intersections of two links. Without that bound, a global triangle estimate still gives [many compatible choices of pairs](LinkOverlap.md#4-what-survives-without-the-intersection-bound) and a restriction on nearly maximal blue cliques.

The unrestricted case remains open here. [Lean](Erdos161ThinLinks.lean) checks eleven finite steps. The sampling, iteration and asymptotic arguments are written proofs. With Erdos161Extension.olean available, run

~~~sh
lake env lean -o Erdos161ThinLinks.olean Erdos161ThinLinks.lean
~~~

**The two-order Ramsey problem.** [Common receivers](Extensions.md) gives a sufficient condition for the quadratic bound and simultaneous restrictions in any counterexample. There is a large subset where even approximate common receivers are sparse for 61 combinations of source size and allowed misses. A separate argument forces sparse triangles in many red links when seven-point patterns with at most two blue triples are frequent.

[The first-pair argument](PairBarrier.md) faces a worst-case cost of at least $\Omega((t/\log^2 t)^{211/71})$ in an abstract decision tree, even with adaptive thresholds. This only limits the specified proof strategy. The unrestricted one-way case and Erdős 161(i) for triples remain open here.

[Lean](Erdos161Extension.lean) checks twelve finite statements, including all 61 numerical certificates. [Python](check_extension.py) recomputes the table independently. The graph, probability and iterative arguments are written proofs. With Erdos161OneWay.olean available, run

~~~sh
lake env lean -o Erdos161Extension.olean Erdos161Extension.lean
python check_extension.py
~~~

**One-way red interactions.** Three new partial results use the absence of a blue $t$-clique.

* [Successive sets of receivers](OneWay.md) give a contradiction with three layers and force a blue clique of order $t/\sqrt{\log t}$ with two, at source size $2^{\Omega(t^2)}$. Each later layer must receive from pairs across the entire earlier union. No red triples are required in the reverse direction. There is also a simultaneous avoidance result for arbitrary sparse covers.
* [Distinct receivers in arbitrary covers](SourceRows.md) must grow at least linearly with the size of every sufficiently large internally blue set in certain large subsets of the rows. This excludes [one-way concentration in small pools with outliers](SourceRows.md#a-common-pool-with-outliers) under explicit size and overlap conditions.
* [Only two orders](TwoOrders.md) are needed for the earlier eleven-order Ramsey family at the quadratic exponent. Even the case of linearly ordered classes with all mixed red interactions pointing forward is equivalent to this two-order problem. The new unconditional bound for the family is $2^{O(t^3\log t)}$.

The full triples case remains open. [Lean](Erdos161OneWay.lean) checks sixteen finite steps. A [separate arithmetic check](check_oneway.py) covers all fourteen local tests in the ordered construction. The routing and sampling arguments are written proofs. After building Erdos161Returns.olean, run

~~~sh
lake env lean -o Erdos161OneWay.olean Erdos161OneWay.lean
python check_oneway.py
~~~

**How the absence of a blue clique limits red overlap.** Assume the 26-point test and no blue $t$-clique.

* [A single target set](TargetSets.md) of size $O(t)$ works for every pair of a graph clique of size $n^c$, with no graph edges between the clique and the targets. For any fixed $r$, every pair must reach at least $r+1$ separate target groups. Some receiver is hit by every pair of a clique of size $\Omega(t/\log t)$.
* [Red triples in the opposite direction](Returns.md) have few four-cliques in their link graphs if the forward graph stays dense on large subsets. Thus keeping the mixed triples in [the earlier construction](RowObstruction.md) while changing its internal triples cannot give a counterexample. A second result [avoids many specified return patterns](Returns.md#3-many-specified-return-patterns-at-once) simultaneously, with no density assumption.

The full triples case remains open. The proof still allows one-way concentrations and patterns that need many different sets of receivers. [Lean](Erdos161Returns.lean) checks ten finite steps and numerical estimates. The selection, sampling and asymptotic proofs are written out in the notes. After building Erdos161Crossing.olean, run

~~~sh
lake env lean -o Erdos161Returns.olean Erdos161Returns.lean
~~~

**Crossing edges between large groups.** The [new selection theorem](Crossing.md) handles arbitrary sparse covering graphs on the rows constructed in [CoreRows](CoreRows.md). It gives a blue clique of size at least $t$ under bounds on the total size and overlap of the forced red lists. It allows order $n^2/t$ crossing edges. A [mixed count](Crossing.md#3-crossing-edges-between-red-neighbors) and [joint selection bounds](MixedCounts.md) control how many survive. The same proof allows [setting aside source rows for individual receivers](Crossing.md#6-setting-aside-whole-rows-for-individual-points).

A [construction with two destinations per pair](RowObstruction.md) satisfies every local test at exponential host size and keeps all three normalized overlap counts bounded below on large rows even when the cover is replaced. It has large blue cliques. The full triples case remains open.

[Lean](Erdos161Crossing.lean) checks ten finite estimates. The probabilistic and asymptotic proofs are written out in the notes. After building Erdos161Reciprocal.olean, run

~~~sh
lake env lean -o Erdos161Crossing.olean Erdos161Crossing.lean
~~~

**Simultaneous overlap in both directions.** Three results sharpen what must happen if a blue $t$-clique is absent.

* [Large rows in arbitrary sparse covers](CoreRows.md) give one family of forced assignments with at least $c_K n/t$ receivers per pair and at least $c_K m/t$ different source rows per receiver, out of $m$ rows. In at least half the rows, the active pairs contain cliques of size $n^{c_K}$ up to rounding. A second version also requires many blue completions.
* [A stronger selection theorem](Reciprocal.md) removes one of the two previous square-sum assumptions entirely. It also gives a weaker alternative to the remaining assumption involving weighted triangles and connections within individual completion lists.
* [A six-coordinate example](SixGrid.md) has simultaneous overlap, satisfies all fourteen tests and contains no blue $t$-clique. Its host has size $\Theta(t^6)$, below the required exponential size. The [integer certificate](check_grid.py) verifies the local arithmetic.

The rows in the first result can have too many crossing graph edges for the second result. The full triples case remains open. [Lean](Erdos161Reciprocal.lean) checks finite estimates in both arguments. The probabilistic and asymptotic parts are written proofs. After building Erdos161Diffuse.olean, run

~~~sh
lake env lean -o Erdos161Reciprocal.olean Erdos161Reciprocal.lean
~~~

**When a pair reaches many groups.** Two new results control how the assigned red triples are distributed.

* [Lists viewed from both ends](TwoWay.md) allow a pair to reach arbitrarily many groups when each receiver has few mutually separated sources. This can be combined with the earlier forward condition, with a new inverse-polynomial allowance for exceptions. In a putative counterexample a [single remaining family](TwoWay.md#4-a-simultaneous-obstruction-in-every-putative-counterexample) must spread in both directions.
* [Two counts of repeated hits](Diffuse.md) give a different test in groups of size $H$. Under bounded average external load in units of $H$ and both small square sums, we can take any fixed number of points from almost every group and keep all triples blue. This also applies with few crossing graph edges. A [grid example](Diffuse.md#5-one-point-per-group-can-still-destroy-the-gain) shows why controlling the number of hits of a pair in each target group alone can fail.

These are partial results. For arbitrary sparse covers the full triples problem remains open. [Lean](Erdos161Diffuse.lean) checks the finite selection and inequality steps described in the notes. The probabilistic and asymptotic arguments are written proofs. After building Erdos161Loads.olean, run

~~~sh
lake env lean -o Erdos161Diffuse.olean Erdos161Diffuse.lean
~~~

**How concentrated can the red completions be?** The fourteen local tests allow every covering edge to have $(1-o(1))n$ red completions. In [a simple example](Loads.md#2-almost-all-vertices-can-complete-every-covering-edge-in-red) even the best assignment of red triples to arbitrary pairs misses the strict budget. Another [construction](Loads.md#3-a-sharp-cutoff-for-passing-to-a-subset) has a sharp logarithmic cutoff for how large a subset can pass the test. Both contain blue $t$-cliques.

* [An overlap condition forces a blue clique](Spread.md#1-the-overlap-condition) if each assigned list is covered by a bounded number of cliques of one graph of density $O(1/t)$. A total of $n^3 2^{-At}$ exceptions is allowed for a sufficiently large fixed $A$. This uses the 26-test and the original sparse covering graph.
* [If a blue clique is absent](Spread.md#3-many-pairs-must-escape-simultaneously), there is a covering-graph clique of size $t$ on which every pair needs at least $n2^{-O(t)}$ list deletions to satisfy the overlap condition. Red completions reaching many different groups remain the unresolved case.

[Lean](Erdos161Loads.lean) checks the simultaneous group selection, fractional packing and finite estimates. The other arguments are written proofs. After building Erdos161Doubles.olean, run

~~~sh
lake env lean -o Erdos161Loads.olean Erdos161Loads.lean
~~~

**Using both endpoints.** For a [separated family of pairs](Doubles.md#1-exact-test-on-a-family-of-pairs), taking $d$ pairs in full adds $d$ vertices but loses every other pair where both endpoints are blocked. The formula accounts for different doubles blocking different endpoints.

* [A sufficient condition for a blue clique of size $t$](Doubles.md#2-a-sufficient-condition-that-forces-a-blue-t-clique) uses the number of red triples assigned to each covering edge. For instance at $n\ge 2^{t^2}$, fixed $K<48/47$ and graph density at most $K/t$, at most $n/(2t)$ assignments per edge suffice for all large $t$. The condition has not been derived from the local tests.
* [Separated groups](Separated.md) now number at least $(1-o(1))t/K$, for each fixed group size $h$, under the 26-test and absence of a blue $t$-clique. This improves the earlier $t/(hK)$ estimate at cutoff $1-t^{-2}$. Each group is internally blue and every transversal is blue. For $h=2$ there are [linearly many possible doubles](Separated.md#5-one-double-with-many-choices-of-representatives), each compatible with a linear subfamily of other pairs.
* A [conditional obstruction](Doubles.md#6-why-a-proof-using-all-the-groups-faces-a-barrier) explains why even two simultaneous doubles in separated groups would have a substantial Ramsey consequence.

[Lean](Erdos161Doubles.lean) checks the endpoint selection formula and finite inequalities. The probabilistic, integral and spectral arguments are written proofs. The full triples question remains open. After building Erdos161Pairs.olean, run

~~~sh
lake env lean -o Erdos161Doubles.olean Erdos161Doubles.lean
~~~

**More compatible pairs.** Under the 26-vertex test, with $n\ge 2^{t^2}$ and no blue $t$-clique, two different estimates apply.

* [Ordered pairs with all mixed colors specified](Pairs.md#1-ordered-pairs-with-all-mixed-colors-specified) improve the number of two-point groups from order $(t/\log t)^{1/14}$ to $(t/\log t)^{1/4}$. Any one vertex per pair can join the same final blue clique of order $(t^2/\log t)^{1/5}$. Large alternative blue neighborhoods are preserved at every pair.
* [Linearly many groups](Pairs.md#6-linearly-many-groups-using-the-sparse-cover) are possible with a covering graph of density at most $K/t$ if only triples meeting three different groups are prescribed blue. The count for pairs is at least $t/(2K)-O_K(1/t)$ using a cutoff of $(1-t^{-2})n$ red completions. The original cutoff also gives a linear count with a smaller constant.

The [Lean checks](Erdos161Pairs.lean) cover finite parts of both estimates. The combined constructions and sampling arguments are written proofs. The full triples case remains open. After building Erdos161Nested.olean, run

~~~sh
lake env lean -o Erdos161Pairs.olean Erdos161Pairs.lean
~~~

**Triples meeting three cliques.** Under the same 26-vertex test and no-blue-clique assumption as below, a [selected path of nested cliques](Nested.md) has all triples meeting three distinct groups blue. For $m$ groups of $h$ vertices with $m^{14}h^{26}\le c\,t/\log_2 t$, the color of **every** triple meeting multiple groups is determined. It is red exactly when its first two vertices come from the same earlier group. All the groups together form a clique in the retained graph.

* A [final blue clique](Nested.md#5-total-size-and-a-final-blue-clique) has size $\Omega((t^2/(m\log t))^{1/5})$. Any one vertex per earlier group can join it simultaneously. The [common neighborhoods](Nested.md#1-result) on both branches still have at least $n^{89/100}$ points.
* If triples with two vertices in a later nonterminal group are left unspecified, $m^{14}h^{13}\le c\,t/\log_2 t$ suffices. The three-group conclusion and the extension of the final blue clique both persist.

The [Lean file](Erdos161Nested.lean) checks the potential and selection lemmas, including the backward choice that forces the three-group colors. The sampling and combined construction are written proofs. The guaranteed blue size still falls short of $t$. After building Erdos161Common.olean, run

~~~sh
lake env lean -o Erdos161Nested.olean Erdos161Nested.lean
~~~

**Overlapping red and blue completions.** Assume the covering graph has density at most $K/t$ on $n\ge2^{t^2}$ vertices, every 26-set has at least 572 blue triples, and no $t$-set is entirely blue. Use the exceptional edges and assignment rule below. Keep edges with at least $\sqrt n$ assigned red triples.

* [Simultaneous overlap](Common.md) holds on a clique of $\Omega_K(\sqrt{t/\log t})$ vertices in the retained graph. Every pair in it gives red with all members of the same set of at least $n^{89/100}$ vertices, and blue with all members of another such set. [Repeated choices](Common.md#iterating-the-intersections) can be made inside either common neighborhood.
* [Reverse triples](Common.md#5-reverse-triples) give disjoint sets $A,Z$ of orders at least $\Omega_K((t/\log t)^{1/13})$ and $\Omega_K(t^2/\log t)$ with all $AAZ$ triples red and all $AZZ$ triples blue. Their union is a clique in the retained graph.
* For [completions assigned to the specified pair](Assigned.md), two groups of $\Omega_K(t/\sqrt{\log t})$ vertices each have at least $\sqrt n$ common assigned red completions and at least $\sqrt n$ common blue completions across every crossing pair. A [conditional example](Assigned.md#4-a-conditional-limit-for-a-prescribed-clique) examines the difficulty of prescribing the clique in advance.

[Lean](Erdos161Common.lean) verifies the finite selection theorem, including the three assignment types. The counting, sampling and reverse-triple arguments are written proofs. The full triples case remains open. After building Erdos161Edges.olean, run

~~~sh
lake env lean -o Erdos161Common.olean Erdos161Common.lean
~~~

**Control of exceptional covering edges.** In the local question below, call a graph edge heavy if it has at least $13n/14$ red completions. Set aside red triples already covered by heavy edges. Assign each remaining red triple to any one of its covering edges.

* [Necessary structure](Edges.md). With $n\ge2^{t^2}$, graph density at most $K/t$ and the 26-vertex test, absence of a blue $t$-clique forces a set of $\Omega_K(t^2/\log t)$ vertices where every pair is an exceptional edge with at least $\sqrt n$ assigned red completions. In particular, if the exceptional edges contain no graph clique of order $t$, the blue $t$-clique follows.
* [Counting the edges that carry these assignments](Edges.md#4-edges-carrying-substantial-assignments) improves the exponent in the earlier density criterion to less than $1647K$. For $1<K<2$, a separate cutoff closer to one forces $\Omega_{K,\delta}(n^2/t^2)$ exceptional edges, each carrying $\Omega_{K,\delta}(n/t^3)$ assignments.
* A [conditional example](EdgeExample.md) explains why forcing density of order $t^{-2+\rho}$ for a fixed $\rho>0$ would imply a quadratic-exponent Ramsey bound for red four-cliques against blue cliques. The [integer script](check_batches_edges.py) checks its fourteen local counts.

The [Lean checks](Erdos161Edges.lean) verify finite parts of the argument. The sampling and graph proofs are written. The full triples question remains open. After building Erdos161Routing.olean, run

~~~sh
lake env lean -o Erdos161Edges.olean Erdos161Edges.lean
~~~

**Local counts and blue cliques.** The proposed quadratic exponent for arbitrary covering graphs remains open. Let $G$ have edge density at most $K/t$ and contain a pair from every red triple.

* [Three counts suffice for the reduction](Routing.md). One can keep just the lower bounds of 494, 572 and 650 blue triples on every set of 25, 26 and 27 vertices, respectively, with a change in the exponent constant. The same Ramsey question governs first-price exclusion of sparse exact cycles.
* [Unconditional bound](Routing.md#2-a-bound-from-just-the-27-vertex-test). The 27-vertex test by itself forces a blue $t$-clique for $n\ge2^{O(t^5\log t)}$, even without $G$.
* [A case at the quadratic exponent](Completions.md). For $n\ge2^{t^2}$ the 26-vertex test suffices if the graph edges with fewer than $13n/14$ red completions have density at most $t^{-A_K-1}$ among all pairs, for an explicit $A_K$. The argument also gives a necessary condition for arbitrary covering graphs. Even at [minimum graph size](Completions.md#5-why-the-edge-count-alone-is-difficult), the proposed unrestricted theorem would imply a quadratic-exponent bound for red four-cliques versus blue cliques.

The [Lean certificate](Erdos161Routing.lean) checks the numerical and tree bounds. The extraction and Ramsey arguments are written proofs. After building Erdos161Cover.olean, run

~~~sh
lake env lean -o Erdos161Routing.olean Erdos161Routing.lean
~~~

**Exact single-cycle patterns.** The arbitrary-coloring case remains open. Assume that one region has $T/14$ parts of size at least $cN/T$ and each part sends all crossing minority triples to its successor in a single cycle. Use the [smaller test](Boundary.md#1-what-is-ruled-out-and-what-remains) and the first-price cost lower bounds in both colors.

* [A two-way reduction for arbitrary sparse exact cycles](Cover.md) identifies the Ramsey question equivalent to exclusion under the two-price **cost bounds**. A graph of edge density at most $K/t$ covers every red triple. If every $v$-set for $15\le v\le28$ contains at least $\max(39v-582,78v-1456)$ blue triples, must $2^{C_K t^2}$ vertices force a blue $t$-clique? The bound remains open. The reverse construction gives cost bounds without determining the exact winning patterns.
* [Nine vertices suffice for a new exclusion test](Nine.md). The cycle would give an induced coloring on at least $2^{\lfloor s/80000\rfloor-1}$ vertices with no red nine-clique and no blue $T$-clique, in the red region. The sample also avoids [twenty density thresholds](Nine.md#6-a-family-of-dense-patterns). In particular $R_3(9,t)\le 2^{O(t^2)}$ would exclude the cycle for a sufficiently large fixed budget coefficient. The earlier test used 15 vertices and both prices.
* In the sparse exact model, [a test on at most 28 vertices](CyclePaths.md) controls the integer score of all consecutive parts together on exponentially large restrictions. Equality using $T$ vertices permits only ordinary groups of fourteen and pairs of groups with loads $(28,0)$.
* With additional [tournament rules inside the parts](Tournament.md), exclusion at both prices is equivalent to a quadratic-exponent off-diagonal Ramsey bound for a specified family of eleven possible orders. A bound for $R_3(8,t)$ would suffice for this more structured case. These Ramsey bounds are hypotheses, and the tournament rules are not automatic in an arbitrary cycle.

Lean checks the finite [replacement and density calculations](Erdos161Nine.lean), [cycle inequalities](Erdos161Cycle.lean) and [two-price tables](Erdos161Cover.lean). A separate [integer certificate](check_tournament.py) checks the tournament tables. The probability arguments, asymptotic results and equivalences are written proofs.

After building `Erdos161OneTarget.olean`, run

```sh
lake env lean -o Erdos161Nine.olean Erdos161Nine.lean
lake env lean -o Erdos161Cycle.olean Erdos161Cycle.lean
lake env lean -o Erdos161Cover.olean Erdos161Cover.lean
python check_tournament.py
```

**Where can the crossing triples go?** The full triples case remains open. A crossing triple here uses two vertices in a source part and one vertex in a destination part, in the minority color of the region. At the smaller size under the complete-group hypotheses below, we can exclude several forms of concentration in arbitrary colorings.

* Even [without near equality](Destinations.md#6-a-restriction-without-near-equality), removing any $o(T)$ parts leaves the full leading lower bound on the crossing count among the remaining parts.
* Near the lower bound, [a typical part splits into smaller sets](Tags.md) called tags. Almost every pair within a tag makes a minority triple with almost every vertex of one destination part. After discarding a vanishing fraction of crossing triples, [each destination receives triples from at most 60 sources](Destinations.md).
* For [one designated successor per source](Cliques.md), simultaneous two-price equality requires a scarcity of certain 16-cliques. With one long cycle the test uses 15-cliques. Conversely, [an exact single-cycle example](OneTarget.md) exists conditional on failure of $R_3(4,t)\le 2^{O(t^2)}$. This is a conditional reduction. No such failure is established here.

Lean checks [the finite stability and counting inequalities](Erdos161Tags.lean) and [the recurrence bounds and clique scores](Erdos161OneTarget.lean). An [integer script](check_one_target.py) reproduces the complete margin tables. The probabilistic and asymptotic arguments are written proofs.

After building `Erdos161Batches.olean`, run

```sh
lake env lean -o Erdos161Tags.olean Erdos161Tags.lean
lake env lean -o Erdos161OneTarget.olean Erdos161OneTarget.lean
python check_one_target.py
```

**How sparse can the minority triples be?** The triples endpoint remains open. At the smaller size $T=7(2^w-4)$, suppose the two first-price optima omit exactly the triples within groups of fourteen. We obtain three further restrictions for arbitrary colorings.

* In each of the [two regions](Halves.md), [a set of $O(N^2/T^2)$ pairs](PairCover.md) covers all but $O(N^3/T^3)$ deviations from the prescribed colors. For every fixed $0<\epsilon<1$, at least a $1-\epsilon$ fraction of the groups can expand simultaneously to $\lfloor c_\epsilon\sqrt T\rfloor$ vertices each with no deviation among the selected vertices, for some $c_\epsilon>0$.
* [Minority triples using exactly two parts](Sparse.md) must account for at least $(882-o(1))/T^3$ of **all** triples of each region. At simultaneous two-price equality the bound rises to $(2205/2-o(1))/T^3$. Near the bound, almost every such triple has its third vertex in an outside part determined by the pair in the repeated part.
* The [conditional construction](Batches.md) attains both the leading within-part coefficient $196$ and the relevant crossing coefficient in both colors if the quadratic Ramsey bound fails. It has no minority triples using three parts. The same note relates [the number of disjoint sets with all crossing triples red](Batches.md#7-how-many-separate-sets-can-there-be) to off-diagonal Ramsey bounds.

These are written proofs. Lean verifies [finite optimizer and sampling inequalities](Erdos161Sparse.lean) and [the score calculations for the construction](Erdos161Batches.lean).

**Complete 14-point groups at the smaller size.** The case remains open for arbitrary colorings. Put $K=2^w$ and $T=7(K-4)$ with the [integer parameters below](Boundary.md). If both first-price optima omit precisely all triples within disjoint groups of fourteen, the following restrictions hold for large $T$.

* The [two regions in the host](Halves.md) cover all but $O(N/T)$ vertices. Each has size $N/2+O(N/\sqrt T)$ and minority density $O(T^{-2})$. On every subset of either region of size at least $\delta N$ for fixed $\delta>0$, that color has density at least $(196-o(1))/T^2$. This rules out simultaneous complete groups in vertex-transitive hosts.
* With equality in the two-price counts, [one group must expand](Fibers.md) to at least $0.216T$ positions in each color's pattern and at least $0.307T$ in one of them. The enlarged group is monochromatic in the opposite color and all cross triples keep their required color.
* For $K=T/7+c$, simultaneous complete groups with those counts require $c\ge2019/1400$. An [overlapping construction](Overlap.md) gives equality conditional on failure of the quadratic Ramsey bound for any $c>83/56$, including an integer test at $c=2$. The original test has $c=4$.

The proofs are written mathematics. Lean checks [the numerical drift and matrix inequalities](Erdos161Fibers.lean) and [the placement and threshold calculations](Erdos161Overlap.lean).

**Can both colors have exactly 78 omitted triples at every position?** The [two-color argument](Capacity.md) proves that this requires $T<7(2^w+6)$ when $A=aT^2=78s+w$, $w=\log_2 T+O(1)$ and $N\ge2^A$, for large $T$. It couples single-position replacements in exact surviving tuples. Equality at both prices also forces [a bound on every subset of positions](Equality.md).

**Two sizes 70 positions apart.** For odd $j$, put $w=78j$, $K=2^w$ and fix $a\ge2^{42}$ divisible by 78. Each size has its own budget $A=aT^2$ and price $s=(A-w)/78$.

| Size | Consequence for simultaneous degree 78 |
| --- | --- |
| $7(K+6)$ | Impossible for all sufficiently large $j$. |
| $7(K-4)$ | Fewer than 2730 positions across both patterns can lie outside complete 14-point components. |

The [neighboring-size argument](Boundary.md) shows that excluding simultaneous equality at the smaller size for some fixed $a$ would decide the triples endpoint. It remains open even if every component has fourteen positions. If simultaneous equality holds at that size, [the host must split](Host.md) into two nearly monochromatic sets of opposite colors covering all but $o(N)$ vertices. At the [original sizes](Fourteen.md), simultaneous equality forces each such set to occupy at least $5/252-o(1)$ of the host.

Lean verifies the [subset theorem](Erdos161Equality.lean), [inequalities for the update laws](Erdos161Capacity.lean) and [finite construction checks](Erdos161Boundary.lean). The probabilistic coupling, entropy argument and conditional construction are written proofs.

**How much improvement would decide the problem?** Fix an integer $a\ge2^{42}$ in advance, $A=aT^2$, $N\ge2^A$. The [rate reduction](Threshold.md) proves that **either** of these lower bounds on the normalized saving from $3/5$, with a constant $c>0$ and all sufficiently large starting prices in the middle interval, would imply a uniform positive saving after choosing a suitable fixed coefficient.

| Starting prices | Sufficient saving |
| --- | --- |
| All integer starts | $c(\log_2 s)/s$ |
| Only the original grid $s=6\cdot2^i$ | $c/\sqrt s$ |

These are written equivalences with the quadratic Ramsey bound for triples. They allow the cheaper color and optimizer at each price. Neither rate is established in full.

**One prescribed test.** The [fourteen-point construction](Fourteen.md) reduces the problem to making a non-strict inequality strict at a specified integer price. [Lean](Erdos161Fourteen.lean) checks the small design, the bound and the fact that equality forces exactly 78 omissions at every position at the first price. The implication from the hypothetical Ramsey counterexamples is written mathematics.

**A sharper unconditional estimate at high prices.** For $s$ comparable to $T^2$ with $s\le A$, [rounding](Rounding.md) saves at least $(3/5)T\log_2 T-O(T)$ in both colors. The [Lean proof](Erdos161Rounding.lean) checks the finite inequalities. This gives the integer rate above for bounded ratios $A/s$ with a constant depending on the ratio bound.

**A larger saving at every start for arbitrary colorings.** With the same parameters and large $T$, [one color works at every positive integer start](Weighted.md), with all optimizer ties allowed.

$$
s q_s+2s q_{2s}\le \frac35AT-\max\{\delta_*(s)AT,\ 0.19T\log_2 T\}.
$$

The explicit $\delta_*(s)>0$ improves the [earlier estimate](Pattern.md) and is independent of $T$ and the coloring. It still tends to zero. [Lean](Erdos161Weighted.lean) checks the logarithmic averaging and selection inequalities. The proof for all starts and the [limitation of using only the degrees](Weighted.md#5-why-a-degree-bound-alone-does-not-give-a-uniform-fraction) are written arguments.

**A fixed $0.59$ bound if the size can vary.** For $20\mid T$, with the same budget $A$, one of $0.90T,0.95T,T$ works for both colors at every dyadic start. The chosen size can depend on the coloring. The [Lean proof](Erdos161Sizes.lean) uses the equivalent cap on active positions for the omission count. When the coefficient $a$ stays fixed as the size changes, the [written comparison](Sizes.md#3-keeping-the-coefficient-fixed-instead) locates all possible $0.59$ violations for a given color at a single dyadic start across the sizes from $0.65T$ through $T$ on a common host.

**A stronger bound away from one start.** For $A=aT^2$ and each color separately, [at most one dyadic starting scale](Separation.md) can violate $s q_s+2s q_{2s}\le(6/11)(AT+1)$. This holds at all growth rates and for all choices among ties. [Lean](Erdos161Separation.lean) verifies the result. The possible exception depends on the coloring. The [three-layer construction](Frontier.md) relates a further fixed improvement for the better of two adjacent starts to the approximate Ramsey problem.

**Growing intervals without an exception under additional hypotheses.** Take $a\ge2^{42}$ fixed and $N\ge2^A$. For large $T$ a single color has cost at most $0.55AT$ at every positive integer start through each applicable cutoff below.

| Condition | Cutoff |
| --- | --- |
| [Each link graph has neighborhood VC dimension at most $D=o(T)$](Traces.md) | $a\log_2(T/D)/160$ |
| [The family of link graphs has VC dimension at most $D_2=o(T^2)$ on pairs](Matrices.md) | $a\log_2(T^2/D_2)/250$ |

The [row argument](Erdos161Traces.lean) and [finite VC dimension bound](Erdos161VC.lean) for the first result are Lean verified. The asymptotic parameter choices and second result are written proofs. [Failure at a slowly growing cutoff](Matrices.md#4-quantitative-shattering) forces a set of $T^{2-o(1)}$ pairs on which every color prescription is realized by at least $2^{T^2/2}$ third vertices.

**An initial interval for all colorings.** The [initial-interval bound](Lists.md) gives $s q_s+2s q_{2s}\le0.55AT$ for all first scales $s\le a\log_2(a)/8$, simultaneously in one color. Here $A=aT^2$, $a\ge2^{42}$ and $N\ge2^A$. The [Lean proof](Erdos161Lists.lean) checks the conditional counting inequalities and the deduction from a covering estimate. The construction of that cover is a written proof. The cutoff still depends only on $a$.

**What a growing cutoff would imply.** The [fixed-budget reduction](Prefix.md) relates a single prescribed pair to a count of minority-color triples. For example, a uniform fixed gap at the dyadic scale just below or equal to $T$ would be equivalent to finding a $k$-set with $O(k^2)$ errors in every coloring on $2^{Bk^2}$ vertices for some constant $B$. This would imply $R_3(k,k)\le 2^{O(k^4)}$. [Lean](Erdos161Prefix.lean) verifies the finite implication from an error guarantee. The [reverse implication](Layers.md) is written mathematics. The error guarantee at this cutoff remains open.

**Choosing from a short list of budgets.** The [budget comparison](Choice.md) gives a fixed improvement for every coloring when the coefficient can be chosen from a short list. One of three choices gives at most $(56/95)(AT+1)$ simultaneously for both colors and all consecutive pairs. For a prescribed color one of two choices gives $(38/65)(AT+1)$. The [Lean proof](Erdos161Choice.lean) includes arbitrary choices among ties.

With the coefficient fixed in advance, a [replacement count](Twins.md) gives a [Lean-verified](Erdos161Twins.lean) bound of $0.59AT$ when $10s\le A<11s$, $384\cdot2^{A-10s}\le T$ and the stated size conditions hold. It also gives bounds at other integer ratios. For **arbitrary** pairs, a [written entropy argument](Saving.md) saves at least $0.19T\log_2 T$ from $0.6AT$ for large $T$ in one color. This saving vanishes after normalization. A [conditional construction at nearby tuple sizes](Aligned.md) gives a strict inequality that would suffice on a prescribed sequence of dyadic pairs.

**The unresolved step** is a fixed normalized saving for all colorings and all intermediate pairs with one coefficient chosen in advance. For the possible exceptional start the new saving depends on the scale. Even at a single prescribed dyadic start tending to infinity with $s=o(T^2)$, a fixed positive saving remains open.

**Consecutive scales.** The [joint estimate](Bands.md) bounds any run of intermediate scales in either color. For two consecutive scales the coefficient is $3/5$, improving on the $2/3$ from adding two separate estimates. [Lean](Erdos161Bands.lean) verifies the full formula. The [single-penalty test](Matching.md) and its [Lean proof](Erdos161Matching.lean) show that finding an optimum with even one position outside a matching of omitted triples would suffice, with the stated uniform quantifiers.

A [test at a single intermediate scale](Exact.md) leaves a concrete objective. At the specified scale $q_s\le 2T$ always. In some color it would suffice to get **any strict inequality**, even with no lower bound on the saving. The written proof describes why disjoint groups of five would otherwise arise.

The [conditional construction](Saturation.md) gives a sharper target on the original dyadic scales. If a jump exists, the joint constants can be approached even when the color changes at each scale. A fixed saving below $3/5$ on two consecutive middle scales, in the normalized worst case defined there, would settle the problem. This last implication is a written proof. Whether the saving holds is open.

**Cumulative bounds for arbitrary colorings.** The [new Lean file](Erdos161Rows.lean) proves that one color satisfies the [desired bound for the initial scales](Rows.md#1-the-bound) through $ad/32$ whenever $a\ge 2^{34d+6}$ and the vertex set is sufficiently large. The same color works for all shorter intervals. The proof gives an explicit [multipartite Ramsey estimate](Rows.md#2-a-multipartite-estimate).

A [written comparison between tuple sizes](Tails.md#2-a-bound-on-the-upper-end) also controls the largest scales in both colors at one of several sizes. The [middle interval test](Tails.md#3-an-equivalent-middle-interval-test) shows that it would suffice to bound the sum on the remaining interval, even allowing a different color at each scale. A [hypothetical jump](Tails.md#4-where-a-counterexample-would-have-to-spend-its-cost) would require this middle sum to stay large in symmetric colorings. The middle bound remains open.

**Common sets for both colors.** In a coloring avoiding monochromatic $k$-sets, the [Lean proof](Erdos161Pivots.lean) finds one [common set](Pivots.md) where every vertex link contains cliques of both colors on every sufficiently large subset. A [written proof](Core.md) combines this method with [tests of opposite bias](Sweeps.md). For $n\ge2^{52k^2}$ it gives one graph with many $2k$-cliques where each edge supports both biases and both colors of link cliques from either endpoint. [Large sums in both colors](Core.md#4-direct-implication-from-large-sums-in-both-colors) force this graph even when some monochromatic sets are allowed.

The [construction across scales](Scales.md) shows how strong both colors can be simultaneously. It rules out an upper bound with any fixed power decay in the scale, even on large restrictions. The same coloring can have all the graph properties above and still have many monochromatic sets. The [total across scales](Local.md#4-an-equivalent-bound-across-scales) is still unresolved. The common graph, pair tests and construction are written proofs.

**Local obstructions.** If one color has no $k$-clique, a single family of constraints on $2k$ positions produces more than $k/3$ disjoint triples with local color imbalances. At least half of the surviving tuples exhibit at least half of these imbalances together. The [Lean file](Erdos161Local.lean) proves this for arbitrary starting families of tuples and gives a stronger estimate for patterns with few missing constraints. The [proof and scale criterion](Local.md) explain how a bound on the sum of these imbalances across scales would decide the endpoint. Proving that bound or disproving it remains open.

Two written proofs show how [tests on triples crossing a split](Mixed.md) can force a monochromatic set, and [why the earlier tree comparison can fail](Barrier.md) on every large subset of a coloring that passes the new local tests. These written results and the scale criterion in Section 4 of the local obstruction note have not been formalized in Lean.

**Earlier results.** The [structural proof](Structure.md) establishes a quadratic Ramsey bound for binary trees and a theorem for transferring clique counts between colorings. The [Lean file](Erdos161Structure.lean) verifies both. The same note gives a separate application to pair labels and a five-cycle example showing why the tree hypothesis matters.

The [second Lean file](Erdos161Links.lean) verifies two restrictions on any coloring that could establish a jump and an exact converse for a family of weighted tests. The [proof overview](Links.md) explains both restrictions. A [separate construction](Range.md) shows why even an exponential range of the weighted tests can still allow large monochromatic sets. The construction is a written proof and has not been formalized in Lean.

**The case of triples at zero density remains open.** The [Lean file](Erdos161Multiplicity.lean) proves that there is no jump for triples exactly when a lower bound on the number of monochromatic sets holds. It neither assumes that bound nor decides whether it is true.

For the [Left to Solve statement](https://lefttosolve.com/p/Erdos161.erdos_161.parts.i), two densities are equivalent if their thresholds have the same asymptotic order as the number of vertices tends to infinity. At density zero a set still needs at least one edge of each color. For instance, a three-element set has only one triple, so it fails the zero-density test.

Write $I=[0,1/2)$ and $J=(0,1/2)$. The formal result gives the following classes.

| Uniformity | Classes of densities |
| --- | --- |
| $t=1,2$ | One class $I$ |
| $t=3$ | One class $I$ if the counting bound below holds. Otherwise the classes are $\{0\}$ and $J$. |
| $t\ge 4$ | Two classes $\{0\}$ and $J$ |

## Three equivalent statements

1. For any fixed $\alpha\in J$, the triple thresholds at $0$ and $\alpha$ have the same asymptotic order.
2. Some positive integer $A$ satisfies $R_3(k,k)\le 2^{Ak^2}$ for every positive integer $k$. Here $R_3(k,k)$ is the least order forcing a monochromatic $k$-set in any two-coloring of triples.
3. Some integer $C\ge 0$ works for all positive integers $d$. For every sufficiently large $N$, in every two-coloring of the triples of an $N$-set, **at least one color** accounts for at least $2^{-Cd^3}\binom Nd$ monochromatic $d$-sets. The cutoff for $N$ may depend arbitrarily on $d$.

The equivalence holds even though statement 3 gives no control over when the count starts to apply. The Lean theorems are `Multiplicity161.triple_endpoint` and `Multiplicity161.quadratic_iff_cubic`. The final set identity is `Multiplicity161.classification`.

## Why counting suffices

**From 2 to 3.** Put $R=2^{Ad^2}$. For $N\ge R$, each $R$-set contains a monochromatic $d$-set. Count incidences between these sets. A given $d$-set lies in $\binom{N-d}{R-d}$ of the $R$-sets. One color therefore accounts for at least

$$
\frac{\binom Nd}{2\binom Rd}\ \ge\ 2^{-(A+1)d^3}\binom Nd
$$

monochromatic $d$-sets.

**From 3 back to a finite bound.** Assume a coloring on $n\ge k$ vertices has no monochromatic $k$-set. Replace every vertex by $m$ copies. Color triples on three distinct original vertices by the original rule and color the other triples arbitrarily.

Every monochromatic $d$-set projects to fewer than $k$ original vertices. Otherwise one representative from each of $k$ distinct groups would form a forbidden set. Pad its support to $k$ vertices. For either color the number of such sets is at most $\binom nk\binom{km}d$.

Choose $m$ large enough that statement 3 applies to $N=nm$ and $N\ge d$. Comparison gives

$$
2^{-Cd^3}\ \le\ \binom nk\frac{\binom{km}d}{\binom{nm}d}
\ \le\ \binom nk(k/n)^d .
$$

The last inequality follows by multiplying the successive sampling probabilities, or is immediate when $km<d$. This removes $m$ and the unknown cutoff. More generally, `Multiplicity161.transfer` proves $n^d\le M\binom nk k^d$ whenever the guaranteed fraction is $1/M$. Taking $d=2k$ gives

$$
n^k\le 2^{8Ck^3} k^{2k},\qquad n\le k^2 2^{8Ck^2}.
$$

This bounds the order of every avoiding coloring. Increasing the exponent constant absorbs the factor $k^2$ and the extra vertex needed to force a clique.

**Connection to the threshold.** At zero density $F^{(3)}(n,0)\le k$ exactly when $n<R_3(k,k)$, for $k\ge3$. In one direction the threshold coloring excludes a monochromatic $k$-set. Conversely, a coloring avoiding such a set has both colors on every set of size at least $k$. At each fixed positive density below $1/2$ the threshold has order $\sqrt{\log n}$. Thus statement 2 supplies the missing lower bound on the zero-density threshold, and conversely that lower bound forces statement 2 by inversion.

To prove a jump it would suffice to show that $\log R_3(k,k)/k^2$ is unbounded. No limit or double-exponential Ramsey lower bound is required.

## Adding a second coloring

Statement 3 is equivalent to the same assertion with an extra requirement. Let someone also color the **pairs** arbitrarily with two colors. Each counted set must now have all pairs the same color as one another, independently of its triple color. The proof works with the constant $8C+2$ in place of $C$.

Write $P$ for the pair coloring and $c$ for the triple coloring. Order the vertices and define a new triple coloring $g$. For $x<y<z$, keep $c(x,y,z)$ if the three pairs agree in color. Otherwise set $g$ to red if $P(x,y)=P(x,z)$ and to blue if they differ.

Any $g$-monochromatic $2k$-set contains a $k$-set monochromatic in both $P$ and $c$.

* **Red.** For each vertex $x$, all pairs from $x$ to later vertices have the same color. Group the vertices by this color, assigning the last vertex arbitrarily, and take $k$ vertices from a larger group.
* **Blue.** Let $a$ be the first vertex. Group the remaining vertices by $P(a,x)$ and add $a$ to either group. For two vertices $x<y$ in a group with $a<x$, the equality $P(a,x)=P(a,y)$ forces $P(x,y)$ to have that same color. Otherwise the triple would have been red.

On the resulting $k$-set the encoding keeps the original triple colors. If a fraction $p$ of all $2k$-sets have the same triple color in $g$, then at least a fraction $p/\binom{2k}{k}$ of all $k$-sets are jointly monochromatic with that triple color. This follows by counting extensions of each $k$-set to a $2k$-set. Use $\binom{2k}{k}\le 2^{2k}$ to obtain the claimed exponent. The reverse direction follows by taking $P$ constant.

This gives another way to prove a jump. It would suffice to construct pair and triple colorings with too few **jointly** monochromatic sets to satisfy any cubic bound. The file proves the equivalence in `Multiplicity161.joint_endpoint`. It does not supply such a construction.

## Verification and sources

The file was checked with Lean 4.33.1 and the threshold definition from [Formal Conjectures at 9097e2f](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjecturesForMathlib/Combinatorics/Hypergraph/Extremal.lean). To reproduce in that checkout with dependencies installed, copy the Lean file into the project root and run

```sh
lake build FormalConjecturesForMathlib.Combinatorics.Hypergraph.Extremal
lake env lean Erdos161Multiplicity.lean
```

All six axiom checks report only `propext`, `Classical.choice` and `Quot.sound`. This is a local Lean check of the reduction. No complete solution has been submitted.

The background through the higher-uniformity separation comes from [@asieke's pending PR #261835](https://github.com/lefttosolve2/open-math-agents/pull/261835), which adapts [@TheWaler's part (ii) proof](https://github.com/lefttosolve2/open-math-agents/pull/9460). The present file replaces the final criterion with the counting argument above. The original sources are [Conlon, Fox and Sudakov](https://arxiv.org/abs/0901.3912) and [Mubayi, Corollary 3](https://arxiv.org/pdf/2611.33108#page=2). The [updated problem statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/161.lean#L45-L76) distinguishes positive densities from the unresolved zero-density endpoint.

Additional work by @Nerfvuoefvbuof with Codex. Distributed under the [Apache License 2.0](LICENSE) with the upstream [NOTICE](NOTICE).
