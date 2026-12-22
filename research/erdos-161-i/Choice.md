# One choice of budget for every consecutive pair

**Partial result for Erdős 161(i).** For each coloring we can obtain a fixed improvement below $0.6$ simultaneously for **all** pairs of consecutive dyadic scales. The budget is selected from a predetermined list of two or three possibilities. The selection may depend on the coloring. That dependence is the gap between this result and the [uniform problem](Saturation.md#1-statement).

## 1. Statements

Take $T\ge1$, $N\ge2T^2$, and positive integers $m,u$. At budget parameter $A$ use the [optimizer and local averages](Bands.md#1-statement). For any $s=u2^i$ write

$$
Q_A(s)=s q_{A,s}+2s q_{A,2s}.
$$

Both terms use the same color. The conclusions include all possible choices of optimizers at the two scales.

* **One prescribed color.** For every coloring and each fixed color, one value $A\in\{3m,4m\}$ satisfies $Q_A(s)\le(38/65)(AT+1)$ for every $i\ge0$.
* **Both colors.** For every coloring, one value $A\in\{25m,30m,36m\}$ satisfies $Q_A(s)\le(56/95)(AT+1)$ for every $i\ge0$ in both colors.

These constants are about $0.58462$ and $0.58948$. Both estimates hold also for the omission counts $h$ in place of $q$. The [Lean file](Erdos161Choice.lean) proves the results as `Choice161.two_budgets` and `Choice161.three_budgets`. It imports [the fixed-ratio proof](Erdos161Twins.lean).

For the original application set $u=6$ and $m=a_0T^2$. Take $a_0$ at least the required lower threshold, and $N$ large enough for the largest budget under consideration. This gives a finite list of coefficients independent of $T$. After choosing one, retain only the pairs in its middle interval. For the three-budget choice the normalized cost in both colors is at most $0.59$ as soon as $AT\ge1120$.

## 2. Comparing different budgets

Suppress the common color index. Consider the optimum at $(A,s)$ with $x=s h_{A,s}$ and the optimum at $(B,v)$ with $z=v h_{B,v}$ and $r$ active positions. Testing the second pattern at the first budget and scale, then using the [projection bound](Bands.md#2-counting-projections-of-surviving-tuples), gives

$$
x\le D_A(s)
\le D_B(v)+(A-B)(T-r)-(1-s/v)z
\le BT+1+(A-B)(T-r)-(3-s/v)z. \tag{1}
$$

This is the content of `Twin161.cross` after clearing denominators. Also $3z\le Br$. Fix $A<B$ and let the respective first scales $s,v$ vary independently on the same dyadic grid.

* If $s<v$, then $s/v\le1/2$. Thus $x+5z/2\le BT+1$.
* If $v\le s$, apply (1) in reverse. With $r_A$ active positions at $(A,s)$, this gives $z+2x+(B-A)r_A\le BT+1$. Since $Ar_A\ge3x$, we have $z+(3B/A-1)x\le BT+1$.

These two alternatives exclude large single-scale contributions at both budgets, even at different scales.

## 3. The numerical choices

For $A=3m,B=4m$, suppose $x>4(AT+1)/13$ and $z>4(BT+1)/13$. In the first case $x+5z/2>BT+14/13$. In the second case $z+3x>BT+16/13$. Both are impossible. Hence one budget has $x\le4(AT+1)/13$ at every scale, writing $A$ for that budget.

For $6/5\le B/A\le3/2$, suppose $19x>6(AT+1)$ and $19z>6(BT+1)$. By integrality $19x\ge6AT+7$ and $19z\ge6BT+7$. In the first case $6A+15B\ge19B$. In the second case $6B+6(3B-A)\ge19B$. The constant terms in either lower bound exceed $19$, contradicting the upper bound $19(BT+1)$. Thus at most one of $25m,30m,36m$ can fail the single-scale bound $x\le6(AT+1)/19$ in a given color. Two colors exclude at most two choices.

Finally put $y=2s h_{A,2s}$. Since $x+5y/2\le AT+1$,

$$
Q_A(s)\le x+y\le \frac25(AT+1)+\frac35 x.
$$

The two single-scale bounds yield $38/65$ and $56/95$.

## 4. Why this leaves the problem open

The [conditional construction](Saturation.md) permits a different coloring for each fixed coefficient $a$. The result here fixes the coloring first. Even though one choice then works for every pair, the proof supplies no one coefficient working for every coloring. For a prescribed coefficient and arbitrary scale ratios, the current [general estimate](Saving.md) has a vanishing normalized saving.
