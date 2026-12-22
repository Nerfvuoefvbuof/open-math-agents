# A fixed two-scale saving near integer ratios

**Partial result for Erdős 161(i).** For every coloring and **each color separately**, two consecutive scales cost at most $0.59$ of the budget when

$$
10s\le A<11s,\qquad 384\cdot2^{A-10s}\le T,\qquad 20T\le2^s,\qquad N\ge 2T^2.
$$

Both scales can lie in the original middle interval. For example, take $L=2$, $d=1$, $a=60\cdot2^{38}$, $T=2^j$ with $j\ge9$, $A=aT^2$, $s=6\cdot2^{38+2j}$ and $N\ge2^A$. Then $A=10s$ and $ad/128<s<2s<A/4$.

[Lean](Erdos161Twins.lean) verifies the finite inequalities below. The [all-scales saving](Saving.md) and [conditional example](Aligned.md) are written arguments. The saving for arbitrary ratios is still too small to decide the open problem.

## 1. The bound

Use the [cost and average](Bands.md#1-statement) on injections from $T$ positions into $N$ vertices. Fix any color and any optimizers at $s$ and $2s$. At the first scale $h_s$ triples on the active positions are omitted. The average number of local obstructions is $q_s\le h_s$, with analogous notation at $2s$. Put $U=AT$.

For positive integers $g,T$ suppose

$$
N\ge 2T^2,\quad gs\le A<(g+1)s,\quad
2gT\le 2^s,\quad 32(g+2)2^{A-gs}\le T.
$$

Then

$$
s q_s+2s q_{2s}\ \le\ s h_s+2s h_{2s}
\ \le\ \left(\frac35-\frac{3}{20g}\right)U+\frac25. \tag{1}
$$

These are `Twin161.saving` and `Twin161.saving_q`. For $g=10$, `Twin161.fifty_nine` gives the stated $59U/100$, absorbing the additive term.

Even without the last two hypotheses, rounding the [degree bound](Bands.md#2-counting-projections-of-surviving-tuples) down gives $3h_s\le gT$. Together with (3) below this already gives

$$
s h_s+2s h_{2s}\le \left(\frac35-\frac{A-gs}{5A}\right)U+\frac25.
$$

That saving disappears at exact divisibility. The new argument controls how many positions can attain degree $g$ when $A-gs$ is small.

## 2. Counting common replacements

Write $S,F$ for the first optimizer, $H=\binom S3\setminus F$ for its omitted triples, $d_i$ for the degree of $i$ in $H$, and $X$ for the injections satisfying $F$. Call a survivor exact if all triples in $H$ have the opposite color. Write $Y$ for the exact survivors.

Adding any one omitted constraint leaves at most $2^{-s}|X|$ survivors by optimality. Thus $|Y|\ge|X|/2$ when $2h_s\le2^s$, as follows here from $3h_s\le gT$. Fix $x\in X$ and a new vertex $v$. Consider the positions $i$ of degree $g$ at which replacing $x_i$ by $v$ gives an element of $Y$.

If there is any such position $i$, choose an omitted triple $\{i,j,k\}$. Then $\{v,x_j,x_k\}$ has the opposite color. Every other qualifying position $i'$ outside $\{j,k\}$ must also have $\{i',j,k\}\in H$. The pair $\{j,k\}$ belongs to at most $g$ omissions. Including $j,k$ leaves at most $g+2$ choices.

Conversely, fix one degree-$g$ position $i$. Let $\pi_i$ forget that coordinate. In a fiber with $a$ members of $X$ and $b$ members of $Y$, there are $ab\ge b^2$ choices of an original tuple and a replacement giving a member of $Y$. By Cauchy–Schwarz and the [projection inequality](Bands.md#2-counting-projections-of-surviving-tuples), this position accounts for at least

$$
\frac{|Y|^2}{|\pi_i X|}\ \ge\ \frac{(N-T+1)|X|}{4\cdot2^{A-gs}}.
$$

Summing over those positions and comparing with $(g+2)N|X|$ proves

$$
|\{i\in S:d_i=g\}|\le 8(g+2)2^{A-gs}. \tag{2}
$$

This is `Twin161.pack`. Under the width hypothesis at most $T/4$ positions attain the cap. Hence $3h_s\le (g-3/4)T$.

## 3. Paying for the second scale

Write $x=s h_s$ and $y=2s h_{2s}$. The comparison at consecutive prices and the projection bound at the second price give

$$
x+\frac52 y\le U+1. \tag{3}
$$

See `Twin161.pay_two` or the [interval proof](Bands.md#3-optimizing-the-sum). Thus $x+y\le 2(U+1)/5+3x/5$. Substituting $x\le (1-3/(4g))U/3$ proves (1).

**Scope.** The width hypothesis allows an offset of order $\log_2 T$ at fixed $g$. It leaves out offsets much larger than $\log_2 T$ but still $o(A)$, and the coefficient in (1) approaches $3/5$ when $g$ grows. The [conditional construction](Aligned.md) shows why the first omission matters even at a single fixed $g$.

To check the Lean file, follow the [project setup](README.md) and compile the modules `Erdos161Multiplicity`, `Erdos161Structure`, `Erdos161Local`, `Erdos161Rows`, `Erdos161Bands` and `Erdos161Twins` in that order, saving the corresponding `.olean` files in the search path.
