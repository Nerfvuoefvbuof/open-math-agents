# Erdős 687(i) • A finite random-walk comparison

For each integer $x\ge 3$, let $Y(x)$ be the largest $y$ for which one can choose one residue class modulo each prime $p\le x$ and cover every integer from $1$ through $y$. The [Left to Solve target](https://lefttosolve.com/p/Erdos687.erdos_687.parts.i) asks for a function comparable to $Y$ up to constant factors.

**Result.** The finite formula $F$ below satisfies

$$
|F(x)-Y(x)|\le 2\qquad(x\ge3).
$$

In particular, $Y(x)\sim F(x)$, which certifies the $\Theta$ comparison with this particular finite function. Its suitability for the value slot is for the reviewers to decide. The calculation is expensive. It leaves open how fast $Y(x)$ grows in terms of familiar functions such as powers of $x$ and logarithms. The comparison alone does not settle [Erdős’s prize question](https://www.erdosproblems.com/687).

## The formula

Let $k$ be the number of primes up to $x$. Put $B=2^k+3$ and $T=B^3(4x+4)$. For a finite set $S$ of nonnegative integers, write $\nu_p(S)$ for the number of distinct residues of its members modulo $p$. Define

$$
R_0(a,S)=\prod_{p\le x,\ p\ \mathrm{prime}}\bigl(p-\nu_p(S)\bigr).
$$

With $S'=S\cup\{a+t+1\}$, define the next term by

$$
R_{t+1}(a,S)=
\frac{R_t(a,S)+R_t(a+2,S)}2
-\frac{R_t(a,S')+R_t(a+2,S')}4.
$$

The estimate is

$$
F(x)=\frac{\pi}{\arccos\!\left(R_T(0,\varnothing)^{1/T}\right)}-2.
$$

The formula uses only local counts of residues, arithmetic and elementary functions. There is no maximization over residue assignments. The recursive expansion can be much larger than a direct search. Its use here is to connect the covering problem to a decay rate.

For example, at $x=5$ the rough sites in one period begin at $1,7,11,13$. The block $2$ through $6$ has length $5$, and inspection of the full period of length $30$ gives $Y(5)=5$. Evaluating the equivalent walk recursion below for $31{,}944$ steps gives $F(5)\approx 5.17006$.

## Why it works

### 1. Where a walk can stop

Set $P=\prod_{p\le x}p$, with the product over primes. Call $n$ *rough* if $\gcd(n,P)=1$. Write $Y=Y(x)$. The longest consecutive block of integers that contains no rough site has length $Y$. Indeed, for a covering by residues $a_p$, the Chinese remainder theorem gives $b\equiv-a_p\pmod p$ simultaneously. Then $b+1,\ldots,b+y$ are all nonrough. Conversely, such a block gives the classes $-b\bmod p$. Consequently, consecutive rough sites are at most $Y+1$ apart.

A symmetric walk on the integers takes a step of $+1$ or $-1$ with equal probabilities. Before each step at a rough site it stops with probability $1/2$. Let $h_t(n)$ be the probability that the walk starting at $n$ survives $t$ tests. Thus $h_0=1$, and the update at $n$ is the average of the two neighboring values, multiplied by $1/2$ at rough sites.

Write $M_t=\sum_{b=0}^{P-1}h_t(b)$. More generally, $R_t(a,S)$ equals the sum of $h_t(b+a+t)$ over $0\le b<P$ such that $b+j$ is rough for all $j\in S$. At time zero this uses the Chinese remainder theorem, since the number of allowed shifts modulo $p$ is exactly $p-\nu_p(S)$. At the next step, the second pair in the recursion subtracts half the ordinary contribution at precisely the rough starting sites. Induction and periodicity give $R_t(0,\varnothing)=M_t$.

### 2. Two sine bounds at every time

Put $c_d=\cos(\pi/d)$ and $w_d(i)=\sin(\pi i/d)$. The elementary identity

$$
w_d(i-1)+w_d(i+1)=2c_dw_d(i)
$$

provides both estimates.

On a longest nonrough block, label the interior sites $1,\ldots,Y$ and put $d=Y+1$. The quantity $c_d^t w_d(i)$ starts below $1$, vanishes at the two endpoints and obeys the averaging rule in the interior. It stays below $h_t$ by induction. Using site $1$ and $\sin(\pi/d)\ge 1/d$ gives $c_{Y+1}^t\le(Y+1)M_t$.

For the opposite inequality take $d=Y+3$. Between successive rough sites, including the endpoints, let $i,j$ be the distances to the left and right endpoints. Both

$$
c_d^t\frac{w_d(i+1)}{w_d(1)}
\quad\text{and}\quad
c_d^t\frac{w_d(j+1)}{w_d(1)}
$$

bound $h_t$ from above. They start at least at $1$ since $i+j\le d-2$. At interior sites use the sine identity. At a rough site use the bound measured from that site on each of the two neighbors. Each is at most $c_d^t w_d(2)/w_d(1)=2c_d^{t+1}$. The extra factor $1/2$ at the rough site gives the required bound there. Thus

$$
\frac{c_{Y+1}^t}{Y+1}\le M_t\le P(Y+3)c_{Y+3}^t.
$$

### 3. Why the observation time suffices

The elementary bound $Y<2^k$ follows by expanding $\prod_{p\le x}(\zeta_p^n-\zeta_p^{a_p})$ into at most $2^k$ geometric sequences, where $\zeta_p$ is a primitive $p$th root of unity. A sum of $m$ geometric sequences vanishing at $1,\ldots,m$ vanishes at every subsequent integer. To see this, eliminate a base $r$ by replacing $f(n)$ with $f(n+1)-rf(n)$, then use induction. The Chinese remainder theorem supplies an integer outside every chosen class, so the product cannot vanish identically.

For $2\le d< B$, the cosine subtraction identity and $\sin u\ge 2u/\pi$ on $[0,\pi/2]$ give

$$
c_{d+1}-c_d\ge\frac{2}{d^2(d+1)}\ge B^{-3}.
$$

Since $0\le c_d\le1$, Bernoulli’s inequality gives $c_{d+1}^{T}\ge2^{4x+4}c_d^T$. Both $Y+1$ and $P(Y+3)$ are at most $2^{4x+4}$ by $Y<P$ and the elementary primorial estimate $P\le4^x$. The interval $2,\ldots,x$ contains no rough site, so $Y\ge x-1\ge2$. Applying the last comparison at $d=Y$ and $d=Y+3$ absorbs the two factors and yields

$$
c_Y^T\le M_T\le c_{Y+4}^T.
$$

Take the positive $T$th root, apply the decreasing function $\arccos$, and divide $\pi$ by the result. The resulting number lies in $[Y,Y+4]$. Subtracting $2$ proves the estimate. Since $Y\ge x-1$, the relative error tends to zero.

## Lean verification

The standalone file [PrimeWalk687.lean](PrimeWalk687.lean) contains the definitions and proofs. The key theorems are `PrimeWalk.euler_mass`, `PrimeWalk.mass_lower`, `PrimeWalk.mass_upper`, `PrimeWalk.accuracy` and `PrimeWalk.comparison`. A separate greedy sieve in the same file proves $x=o(Y(x))$. The file uses the [pinned definitions](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/687.lean#L164) and records the Lean and Mathlib versions at the top.
