# A single penalty equivalent to the triples endpoint

**Partial result for Erdős 161(i).** [Lean](Erdos161Matching.lean) verifies that no jump at zero density is equivalent to either of two tests at a single penalty. One asks for a strict inequality in the number of omitted triples. The other tests the actual expected number of local obstructions. Whether these tests always pass is unresolved.

## The two tests

Use the [cost and local averages](Bands.md#1-statement) on all injections. Choose one integer $a\ge8$ once and for all. For every positive $k$, take

$$
t=6k,\qquad A=4at^2,\qquad s=3at^2,\qquad N\ge2^{at^2}.
$$

The penalty is exactly three quarters of the cost of deleting one position. It need not lie on the earlier dyadic grid. The [consecutive-scale estimates](Bands.md) and [conditional construction](Saturation.md) deal with the original dyadic scales.

For every coloring of triples of the $N$ vertices ask for a color and a minimizing pair $S,F$ satisfying the specified test.

| Test | Required inequality | Lean theorem |
|---|---|---|
| Omitted triples | $3h(S,F)<t$ | `Match161.gap_endpoint` |
| Expected number of local obstructions | $4q_s<t$ | `Match161.average_endpoint` |

For each test separately, the existence of such an $a$ is **equivalent to the thresholds at zero and any fixed density in $(0,1/2)$ having the same asymptotic order for triples**.

Since $2s>A$, the [degree bound](Bands.md#2-counting-projections-of-surviving-tuples) makes the omitted triples pairwise disjoint. In the first test it suffices to leave even one position outside all omitted triples. A failure requires all positions to be active and the omissions to form a perfect matching, for every optimizer in both colors.

## From a quadratic Ramsey bound

Suppose $R_3(t,t)\le2^{Ct^2}$ for all positive $t$ with a fixed positive integer $C$. Put $a=2C+8$. Counting injections within all $2^{Ct^2}$-subsets gives some color in which the complete constraint family has probability at least $2^{-1-Ct^3}$. Therefore every optimizer in that color satisfies

$$
3at^2 h_s\le 1+Ct^3,
$$

so $4q_s\le4h_s<t$. The local estimate $3h_s/4\le q_s$ shows directly that the expected-value test implies the omission test. The build uses `forward_average` and `from_average`.

## Forcing a perfect matching from an avoiding coloring

Assume the omission test passes for a fixed $a$. Suppose there is a coloring on $n=2^{36ak^2}$ vertices with no monochromatic $k$-set. We will contradict the test using a larger coloring.

Put $q=2k$, so that $t=3q$. Make $q$ groups of three tags each. Each tag indexes a copy of the original vertex set. In the first half of the construction, keep the original triple coloring inside each tag. A triple meeting more than one tag is red exactly when it meets three distinct tags belonging to at least two groups. All other such triples are blue.

A red clique meeting multiple tags takes at most one vertex from each, and at most two tags in any group. A red clique in a single tag has fewer than $k$ vertices. Thus the red maximum is at most $2q$. A blue clique meets at most three tags, since four distinct tags would contain three from at least two groups. Thus its size is at most $3k$.

Make a second half with all colors reversed. Mark the first half red and the second blue. A mixed triple gets the color **opposite** to the mark of the half used twice. Swapping the halves now interchanges the colors. A mixed red clique takes at most one vertex in the red half and at most $3k$ in the blue half, hence at most $3k+1\le 2q$ in total. The same holds for blue. This is `doubled_bound`.

The resulting $N=2tn$ vertices meet the size requirement. In either color, place the $t$ positions in distinct prescribed tags of the half marked with that color. Exactly $q$ triples of positions lie in a single group and can be omitted. Every other constraint holds. There are $n^t$ choices of values, out of at most $N^t$ injections. Hence the cost of this comparison pattern is at most

$$
s q + t\log_2(2t)\le s q + 2t^2.
$$

For any optimum, write $h$ for its omissions. Delete one position per omitted triple from the active set. The remaining positions are completely constrained, so $|S|-h\le2q=t-q$. Consequently the optimum costs at least $A(q-h)+s h$. Comparison gives

$$
(A-s)(q-h)\le 2t^2<A-s.
$$

It follows that $h\ge q$. But the missing triples form a matching, so $3h\le |S|\le t=3q$. Equality holds throughout. Both colors fail the test, a contradiction. Thus the test implies $R_3(k,k)\le2^{36ak^2}$.

The argument from the assumed avoiding coloring to saturation of every optimum is `Match161.saturate`. It is conditional on the avoiding coloring. The proof does not construct one beyond the quadratic bound.

## Verification

Use the [pinned checkout](README.md#verification-and-sources) after building the threshold dependency. Copy the six source files to the project root.

```sh
lake env lean -o Erdos161Multiplicity.olean Erdos161Multiplicity.lean
lake env lean -o Erdos161Structure.olean Erdos161Structure.lean
lake env lean -o Erdos161Local.olean Erdos161Local.lean
lake env lean -o Erdos161Rows.olean Erdos161Rows.lean
lake env lean -o Erdos161Bands.olean Erdos161Bands.lean
lake env lean Erdos161Matching.lean
```

The seven axiom checks in `Erdos161Bands.lean` and the eight in `Erdos161Matching.lean` report only `propext`, `Classical.choice` and `Quot.sound`. The long-interval construction in [Saturation.md](Saturation.md) is a separate written proof.
