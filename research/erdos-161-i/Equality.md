# Restrictions on the omitted triples

These are necessary conditions for equality in the [two-price test](Fourteen.md). The [two-color argument](Capacity.md) uses just the first price. In contrast, the subset restrictions here use equality at the two prices together.

Fix a coloring and **one** target color. Write $A=78s+w$, $2wT+2<s$, $T>0$ and $N\ge 2T^2$. Use the [optimal patterns](Bands.md#1-statement) at prices $s,2s$. Denote their omission counts by $h_1,h_2$. Suppose
$$
h_1=26T,\qquad 5h_2=52T.
$$
These are forced by equality for the two local averages in [the rounded bound](Fourteen.md#1-the-test). The first optimizer uses every position. Its system $H$ of omitted triples is 78-regular by the degree cap and the sum of degrees.

## 1. Every subset gives a test

For every set $U$ of positions write $e(U)$ for the number of triples of $H$ contained in $U$. Then
$$
\boxed{195|U|\le104T+5e(U).} \tag{1}
$$
In particular, a set containing no omitted triple has size at most $8T/15$.

Indeed, let the first pattern have information cost $I_1$. Test the second optimizer at the first price. Its cost there is at least $I_1+s h_1$, so its cost at the second price is at least $I_1+s(h_1+h_2)$. On the other hand, restrict the requirements of the first optimizer to $U$ and use them at the second price. Restriction cannot increase information cost. Thus
$$
s(h_1+h_2)\le A(T-|U|)+2s e(U).
$$
Substitution gives
$$
2s\big(195|U|-104T-5e(U)\big)\le 5w(T-|U|).
$$
Since $5\mid T$, a positive integer in parentheses would be at least five. This is impossible.

## 2. Equality in a subset

If equality holds in (1), every vertex in $H[U]$ has degree at most 39. Otherwise removing that vertex would violate (1). Summing degrees gives $3e(U)\le39|U|$. Consequently $5|U|\le4T$, and if $5|U|=4T$ then **all** degrees in $H[U]$ are 39.

Call $X$ independent in the pair shadow if no omitted triple contains two members of $X$. Then
$$
|X|\le T/5.
$$
Indeed, $e([T]\setminus X)=26T-78|X|$. Apply (1) to the complement. If $|X|=T/5$ the complement is a tight set of size $4T/5$, so it induces a 39-regular system. This argument describes the restriction of the **first** optimizer. The second optimizer need not be that restriction.

For example, if the shadow has a proper coloring with five classes, all classes have size $T/5$. Each position lies in exactly 39 omissions meeting each of the other four classes, by deleting those classes one at a time. Any failure of this balance excludes equality.

## 3. Verification and scope

[Lean](Erdos161Equality.lean) verifies the comparison by using counts of injections and integer powers of two, with no logarithms. It proves (1), the bound for sets with no omitted triples, the tight-set conclusions and the shadow bound. The [earlier Lean proof](Erdos161Fourteen.lean) supplies the necessary counts from equality of the local averages.

After building `Erdos161Fourteen.olean`, run

```sh
lake env lean -o Erdos161Equality.olean Erdos161Equality.lean
```

All eight axiom checks use only `propext`, `Classical.choice` and `Quot.sound`. The restrictions do not exclude a disjoint union of complete triple systems on fourteen positions. That example is central to the [remaining case](Boundary.md).
