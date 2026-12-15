# A conditional power bound for prime covers from admissible tuples

Let $Y(x)$ be the maximum length of an interval covered by choosing one residue class modulo each prime $p\le x$, as in [Erdős problem 687](https://www.erdosproblems.com/687). A finite set of integers is **admissible** if it misses at least one residue modulo every prime. Define

$$
 \rho^*(M)=\max\{|T|\mid T\subseteq\{1,\ldots,M\},\ T\text{ admissible}\},
 \qquad
 \Lambda=\limsup_{M\to\infty}\frac{\rho^*(M)\log M}{M}.
$$

All logarithms are natural. The classical bounds give $1\le\Lambda\le2$. The diameter conjecture in [Erdős problem 1204](https://www.erdosproblems.com/1204) is equivalent to $\Lambda=1$.

**Theorem.** If $\Lambda<2$, then

$$
 \limsup_{x\to\infty}\frac{\log Y(x)}{\log x}
 \ \le\ 1+\exp\left(-\frac{2\log(2/\Lambda)-2+\Lambda}{\Lambda}\right)<2. \tag{1}
$$

Under the stronger hypothesis $\Lambda=1$, a short argument gives $Y(x)\le x^{5/3+o(1)}$. A refinement gives

$$
 \boxed{\displaystyle
 \limsup_{x\to\infty}\frac{\log Y(x)}{\log x}
 \le 1+e^{-0.4453}<1.641.} \tag{2}
$$

These bounds are conditional. The proof of (1) counts a position at the first prime that hits it. For (2), the saving comes from bounding separately the positions hit by exactly one prime in a specified range.

## Two counting tools

For the lower bound $\Lambda\ge1$, take all primes in $(2M/\log M,M]$. By the prime number theorem this gives $(1+o(1))M/\log M$ elements. They avoid zero at every prime up to the lower cutoff. Larger primes exceed the size of the set, so the set is admissible. The upper bound $\Lambda\le2$ follows from the upper sieve estimate below at parameter 3. If $A(k)$ is the minimum diameter of an admissible set of size $k$, then $\rho^*(M)\ge k$ exactly when $A(k)\le M-1$, by translation. Thus $A(k)\sim k\log k$ is equivalent to $\rho^*(M)\sim M/\log M$ by monotone inversion, or equivalently $\Lambda=1$ in view of the lower bound just proved. For the inversion, bracket $k$ by $(1\pm\varepsilon)M/\log M$ in one direction and $M$ by $(1\pm\varepsilon)k\log k$ in the other, rounding to integers.

### Completing an admissible set

Fix $0<b_0<b_1<1$. Write $L=\log N$, let $p=N^u$ be a prime with $b_0\le u\le b_1$, and consider a single class modulo $p$ in $[1,N]$. Its points are indexed by $M=N/p+O(1)$ consecutive integers. Suppose some subset of these points avoids a prescribed class at each prime $q<N^v$ other than $p$, where $b_0\le v\le b_1$. Denote its size by $R$. Then, uniformly in these parameters,

$$
 R\le(\Lambda+o(1))\frac{N}{pL\min(v,1-u)}. \tag{3}
$$

Indeed, the progression indices also miss a residue at each such $q$, by invertibility of the step $p$. Exclude a least occupied residue modulo $p$, losing at most a fraction $1/p$. For every remaining prime $N^v\le q\le M$ other than $p$, exclude a least occupied residue among the current indices. Each step retains at least a fraction $1-1/q$. The resulting indices form an admissible set, since every $q>M$ automatically has an unoccupied class. They number at least

$$
 R(1-1/p)\prod_{N^v\le q\le M}(1-1/q)
 = R\left(\min\left(1,\frac{vL}{\log M}\right)+o(1)\right).
$$

Including $p$ in the displayed product when it occurs only weakens the lower bound. The empty product is one. The estimate follows from Mertens' product formula, and the factor is bounded away from zero. Applying the definition of $\Lambda$ to the translated indices proves (3).

We use [Rosser and Schoenfeld, Theorems 5 and 7](https://projecteuclid.org/journals/illinois-journal-of-mathematics/volume-6/issue-1/Approximate-formulas-for-some-functions-of-prime-numbers/10.1215/ijm/1255631807.pdf#page=7) for the prime product and reciprocal estimates. In particular, for fixed $0<b_0<b_1<1$ and continuous $g$,

$$
 \sum_{N^{b_0}\le p\le N^{b_1}}\frac{g((\log p)/L)}p
 =\int_{b_0}^{b_1}g(u)\frac{du}{u}+o(1). \tag{4}
$$

This follows first for step functions by the reciprocal estimate and then by uniform approximation. Endpoint primes have negligible weight.

### The linear sieve on the interval and on a progression

For $M$ consecutive integers with one arbitrary class excluded at each prime below $y$, put $s=(\log M)/\log y$. The count of survivors lies between

$$
 (B_-(s)-o(1))\frac M{\log M}
 \quad\text{and}\quad
 (B_+(s)+o(1))\frac M{\log M}. \tag{5}
$$

Here $s$ varies in a fixed compact subinterval of $(1,\infty)$. We use the normalization $B_-(s)=e^{-\gamma}s f(s)$ and $B_+(s)=e^{-\gamma}s F(s)$ of [Tao's linear sieve notes, equations (6)–(13) and Theorem 2](https://terrytao.wordpress.com/2015/01/29/254a-supplement-5-the-linear-sieve-and-chens-theorem-optional/). In particular,

$$
 B_+(s)=2\quad(1<s\le3),\qquad
 B_-(s)=2\log(s-1)\quad(2\le s\le4).
$$

The delay equations are $B_+'(s)=B_-(s-1)/(s-1)$ for $s>3$ and $B_-'(s)=B_+(s-1)/(s-1)$ for $s>2$. The same sieve bounds in a different normalization appear in [Iwaniec, *On the error term in the linear sieve*, pp. 1–2](https://matwbn.icm.edu.pl/ksiazki/aa/aa19/aa1911.pdf).

For clarity, the squarefree divisor counts in the sieve are $M/d+O(1)$ with absolute error at most one by the Chinese remainder theorem. At level $M/\log^4 M$ the summed remainder is $o(M/\log M)$. Mertens' product gives $e^{-\gamma}/\log y$ times $1+o(1)$. The sieve parameter at this level differs from $s$ by $o(1)$ uniformly. To use a statement of the linear sieve for fixed parameters, bracket the actual parameter by two points of a fixed fine mesh. Monotonicity in the cutoff and continuity of the sieve functions give (5) by taking the mesh size to zero. Classes can be extended arbitrarily if needed at extra primes.

## Counting first hits

Assume $1\le\Lambda<2$. Fix $1/2<c<1$ and suppose one can cover $[1,N]$ using the primes up to $N^c$ for arbitrarily large integers $N$. Normalize counts by multiplying by $L/N$. For any fixed $a\in[1/4,1/2)$, the survivors of the primes below $N^a$ have normalized count at least $2\log((1-a)/a)-o(1)$ by (5).

Assign each such survivor to its first hit $p\ge N^a$. Its progression indices avoid a residue at every prime $q<p$. Thus (3), with $v=u=(\log p)/L$, bounds the normalized contribution by $(\Lambda+o(1))/(p\min(u,1-u))$. Take $a=\Lambda/(2+\Lambda)$, which lies in $[1/3,1/2)$. By (4),

$$
 \begin{aligned}
 2\log(2/\Lambda)
 &\le\Lambda\int_a^{1/2}\frac{du}{u^2}
      +\Lambda\int_{1/2}^c\frac{du}{u(1-u)}\\
 &=2-\Lambda+\Lambda\log\frac{c}{1-c}.
 \end{aligned} \tag{6}
$$

Consequently $\log(c/(1-c))\ge h=(2\log(2/\Lambda)-2+\Lambda)/\Lambda>0$. Positivity follows from $-\log t>1-t$ at $t=\Lambda/2$.

Whenever a proof gives this necessary inequality with a positive constant $h$, it yields the exponent bound $1+e^{-h}$. Indeed, a larger limsup would allow a fixed $c$ with $1/2<c<1/(1+e^{-h})$ and $Y(x)\ge x^{1/c}$ for arbitrarily large $x$. With $N=Y(x)$ we have $x\le N^c$, and arbitrary extra classes extend the cover through $N^c$. This contradicts the necessary inequality and proves (1).

## Counting positions hit just once

Now suppose $\Lambda=1$. Keep the same hypothetical covers at a fixed $1/2<c<1$. For constants $a<r\le1/2$ to be specified, let $S$ be the survivors below $N^a$, and take the band $N^a\le p<N^r$. Write $X$ for the number of points in $S$ hit in the band, $C$ for their total number of hits counted with multiplicity, and $P$ for the number hit exactly once there. In this paragraph these are ordinary counts. Then

$$
 2X\le C+P. \tag{7}
$$

Each point hit once contributes two on the right, and each point hit more than once contributes at least two.

The points counted by $P$ at a given $p$ avoid one class for every prime below $N^r$ other than $p$. Possible further hits above the band do not affect this assertion. As $u\le r\le1/2$, (3) with $v=r$ and (4) give

$$
 \frac LN P\le \frac{\log(r/a)}r+o(1). \tag{8}
$$

Each point still uncovered after the band is counted by its first hit above the band. The argument in (6), starting at $r$, gives

$$
 \frac LN(|S|-X)\le\frac1r-2+\log\frac c{1-c}+o(1). \tag{9}
$$

For the raw count $C$, the $p$-progression has $M=N/p+O(1)$ indices, with a forbidden class for every prime below $N^a$. Its sieve parameter is $(1-u)/a+o(1)$ uniformly. Applying (5) and (4) gives

$$
 \frac LN C\le\int_a^r B_+\left(\frac{1-u}{a}\right)\frac{du}{u(1-u)}+o(1).
$$

The lower bound for $|S|$ comes from (5) at $s=1/a$. Inserting all these estimates into (7) and (9), then letting $N$ tend to infinity, yields

$$
 \log\frac c{1-c}\ \ge\
 B_-(1/a)
 -\frac12\int_a^r B_+\left(\frac{1-u}{a}\right)\frac{du}{u(1-u)}
 -\frac{\log(r/a)}{2r}-\frac1r+2. \tag{10}
$$

### The exponent $5/3$

Set $a=1/4$ and $r=1/2$. The lower coefficient is $2\log3$. The upper coefficient is 2 everywhere in the integral, so the integral is $2\log3$. The right side of (10) becomes $\log(3/2)$. The conversion following (6) gives $1+2/3=5/3$.

### A certified exponent below $1.641$

Set $a=53/250$ and $r=237/500$. Put $T=(1-a)/a=197/53$ and define

$$
 W(t)=2\int_1^{t-2}\frac{\log x}{1+x}\,dx\quad(3\le t\le T).
$$

Integrating the two delay equations gives

$$
 B_+(t)=2+W(t)\quad(3\le t\le T),\qquad
 B_-(1/a)=2\log T+\int_3^T W(t)\frac{dt}{t}.
$$

In the upper integral in (10), the change of variables $t=(1-u)/a$ gives $du/(u(1-u))=-dt/(t(1-at))$. Its lower $t$ endpoint $(1-r)/a$ is between 1 and 3. The right side of (10) is therefore

$$
 C_0-\int_3^T K(t)W(t)\,dt,\qquad
 C_0=\log\frac{(1-a)(1-r)}{ar}-\frac{\log(r/a)}{2r}-\frac1r+2,
 \qquad
 K(t)=\frac12\left(\frac{a}{1-at}-\frac1t\right). \tag{11}
$$

Here are details for bounding the short integral. Both $K$ and $W$ are nonnegative, increasing and convex on $[3,T]$. For $K$, use $at>1/2$ and differentiate twice. For $W$, its derivative $g(t)=2\log(t-2)/(t-1)$ is increasing and concave there. Indeed with $x=t-2\in[1,91/53]$ its derivative is $2(1+1/x-\log x)/(1+x)^2$, a positive decreasing function. Thus $KW$ is convex.

Divide $[3,T]$ into six equal intervals of length $h=19/159$ with endpoints $t_j=3+jh$. Concavity of $g$ gives the midpoint upper bound

$$
 W(t_j)\le W_j=h\sum_{i=1}^j g(t_i-h/2).
$$

Convexity of $KW$ gives an upper bound on the integral by the trapezoidal sum with endpoint values $K(t_j)W_j$. The value at $j=0$ is zero. Upper bounds for the other six values are

| $j$ | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|
| $K(t_j)W_j$ | 0.00104 | 0.00458 | 0.01141 | 0.02249 | 0.03910 | 0.06305 |

Multiplying their sum, with half weight on the last, by $19/159$ gives less than $0.01317$. Also $C_0>0.45854$. For reproducibility, all these rounded comparisons and $\log(1000/641)<0.44473$ follow using rational arithmetic from

$$
 0\le\log x-2\sum_{i=0}^{19}\frac{z^{2i+1}}{2i+1}
 \le\frac{2z^{41}}{41(1-z^2)},\qquad z=\frac{x-1}{x+1},\quad x\ge1.
$$

This is the power series for twice the inverse hyperbolic tangent with its tail bounded by a geometric series. The [rational arithmetic certificate](CheckExponent687.py) checks these bounds. Thus (11) exceeds $0.4453$, and the conversion after (6) proves (2).

## What remains open

The implication in (1) runs in both of the following equivalent forms. Any strict improvement on the constant 2 in the upper bound for admissible sets gives a power saving for $Y$. Conversely, a sequence with $Y(x)=x^{2-o(1)}$ would force $\Lambda=2$. The argument gives no strict improvement on the admissible-set constant itself. Even the conditional exponent in (2) leaves a gap to the lower bounds in [Erdős problem 687](https://www.erdosproblems.com/687).

For historical context, [Gordon and Rodemich, *Dense Admissible Sets*, pp. 1–2](https://citeseerx.ist.psu.edu/document?doi=544010145f843904442c585e99f3057c93bee2b3&repid=rep1&type=pdf#page=2) discuss sieves maximizing survivors and sieves covering a whole interval. [Granville, *Sieving intervals and Siegel zeros*, §1.7, Corollary 3](https://dms.umontreal.ca/~andrew/PDF/SievingSiegel.pdf#page=5) proves that infinitely many Siegel zeros in the sense used there would imply $\Lambda=2$. No priority claim is made here. The asymptotic arguments remain paper proofs. [PowerRoute687.lean](PowerRoute687.lean) verifies the finite greedy completion, progression indexing and counting steps, including (7). Its theorem `rule_out_cover` combines these steps into a sufficient numerical condition for an upper bound on $Y$.
