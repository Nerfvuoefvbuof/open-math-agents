# A single possible exception among growing scales

Fix the budget $A$ **before** seeing the coloring. Write $U=AT+1$. For each color separately and for any dyadic sequence $u,2u,4u,\ldots$, at most one starting index can violate

$$
s q_s+2s q_{2s}\le\frac6{11}U.
$$

This includes every choice among tied optimizers. For $AT\ge120$ the right-hand side is at most $0.55AT$. The exception can depend on the color and the coloring.

For instance, take the largest grid point $s=6\cdot2^i\le\log_2 T$ and consider the two starts $s,2s$. One of them works in red, and one works in blue. The choices can differ. If either color is allowed, there is at most one starting index where **both** colors fail. All but at most two grid points work in both colors. These statements hold for arbitrary growth rates and require no structure of the coloring.

The [Lean file](Erdos161Separation.lean) proves the tradeoff and exception theorem. The [three-layer construction](Frontier.md) explains why reducing $6/11$ by a fixed amount even for just the better of two adjacent starts would have a strong approximate Ramsey consequence.

## 1. The tradeoff

Take $T\ge1$, $N\ge2T^2$ and positive integers $A,s,v$ with $v\ge2s$. For a fixed color use the [minimum cost](Bands.md#1-statement)

$$
D(w)=\min_{S,F}\{A(T-|S|)+\log_2(1/p(F))+w h(S,F)\}.
$$

Here $p(F)$ is the probability of satisfying the target-color constraints on a uniform injection, and $h$ counts the active triples left unconstrained. At any optimum let $h_w$ count these omissions and $q_w$ be the expected number of [local obstructions](Local.md#1-what-the-tests-measure). Set

$$
P_s=s h_s+2s h_{2s},\qquad Q_s=s q_s+2s q_{2s}.
$$

**Theorem.** With independent choices of optimizers for the two pairs, including at a shared price,

$$
6Q_s+5Q_v\ \le\ 6P_s+5P_v\ \le\ 6U. \tag{1}
$$

**Proof.** We use $q_w\le h_w$, the [projection inequality](Bands.md#2-counting-projections-of-surviving-tuples) $D(w)+2w h_w\le U$, and the fact that testing the optimum at $w$ against any price $t$ gives $D(w)\ge D(t)+(w-t)h_w$.

Put $x=s h_s$, $y=s h_{2s}$, $C=x+y$. Then $D(2s)\ge D(s)+y\ge C$. The projection inequality at $2s$ gives $x+5y\le U$, so

$$
4P_s\le3C+U.
$$

For any $w\ge2s$ the same projection inequality gives

$$
C+(3w-2s)h_w\le U.
$$

Taking $w=v,2v$ separately shows $2v h_v\le U-C$ and $5v h_{2v}\le U-C$. Thus

$$
P_v\le\frac9{10}(U-C)\le\frac65(U-P_s).
$$

This is (1). In particular both pairs cannot have choices violating the $6U/11$ bound. Applying this to every two different dyadic starting indices proves the claim. The Lean names are `Separate161.trade`, `trade_q`, `either_safe` and `one_exception`.

If $Q_s>0.59U$ at one index, (1) bounds every earlier pair by $61U/120$ and every later pair by $123U/250$. Combining with the [initial interval estimate](Lists.md), for $a\ge2^{42}$, $A=aT^2$, $N\ge2^A$, there is a single color where a violation of $0.55AT$ can occur only once on the grid, above $a\log_2(a)/8$.

## 2. Larger gaps between starts

This refinement is a written proof. Let $\rho=2s/v\le1$, $z=v h_v$, $w=2v h_{2v}$. Retaining the intermediate comparison at $v$ gives

$$
(3-\rho)z\le U-C,\qquad
(1-\rho)z+\frac52w\le U-C.
$$

Indeed $D(v)\ge C+(1-\rho)z$ and $D(2v)\ge D(v)+w/2$. Therefore

$$
P_v=z+w\le\frac9{5(3-\rho)}(U-C).
$$

Since the optimal omission counts are nonincreasing in price by the two optimality comparisons, $x\ge y$ and $C\ge 2P_s/3$. Combining this with $C\ge(4P_s-U)/3$ gives

$$
\frac{\min(P_s,P_v)}{U}\le
\min\left\{\frac9{21-5\rho},\,\frac{12}{27-5\rho}\right\}.
$$

For $v\ge4s$ this is at most $18/37$. As $v/s\to\infty$ it is at most $3/7+o(1)$.

## 3. Scope

The exceptional starting index can move as $T$ grows. Even a guarantee for one preassigned slowly growing pair in all colorings would imply the [error bound on vertex sets](Prefix.md#2-a-prescribed-scale-depending-on-the-tuple-size). The [link condition](Traces.md) gives that kind of interval result for a restricted class. The unrestricted problem remains open.

## Reproduction

Use the same Lean project as in [Twins.md](Twins.md). With the imported modules compiled, run

```sh
lake env lean -o Erdos161Separation.olean Erdos161Separation.lean
```

All six axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`.
