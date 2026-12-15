# Erdős 687(i) · Exact recovery and growth bounds

For a natural number $x$, choose one residue class for each prime $p\le x$. Write $Y(x)$ for the largest $y$ for which these classes can cover $[1,y]$. The [Left to Solve problem](https://lefttosolve.com/p/Erdos687.erdos_687.parts.i) asks for the order of growth up to constant factors.

**What changed.** A modified walk gives an exact formula for $Y(x)$ in place of the previous error bound of two. A separate finite search makes small values practical. A sieve proof gives an unconditional quantitative lower bound. There is still a large gap between known upper and lower bounds as functions of $x$.

## 1. The exact formula

Write $P=\prod_{p\le x}p$ and $k=\pi(x)$, with products over primes. Call $n$ rough if $\gcd(n,P)=1$. The Chinese remainder theorem turns a choice of forbidden classes into a translation of the nonrough integers. Consequently $Y$ is the longest run of nonrough integers. It is less than $P$. For $x\ge2$ the rough integers are odd, so $Y$ is odd.

For $S$ a finite set of nonnegative integers, let $\nu_p(S)$ count its distinct residues modulo $p$. Define a rational-valued recursion with $S'=S\cup\{a+t+1\}$ by

$$
\begin{aligned}
R_0(a,S)&=\prod_{p\le x}(p-\nu_p(S)),\\
R_{t+1}(a,S)&=\tfrac12[R_t(a,S)+R_t(a+2,S)]\\
&\quad-\tfrac38[R_t(a,S')+R_t(a+2,S')],\\
M_t&=R_t(0,\varnothing).
\end{aligned}
$$

For $x\ge3$ take $B=2^k+2$ and $T=B^3(4x+4)$. Then

$$
\boxed{\displaystyle
Y(x)=2\left\lfloor\frac{\pi}{2\arccos(M_T^{1/T})}\right\rfloor-1.}
$$

The $\pi$ inside the box is the circle constant. The inputs of the recursion are independent of $Y$. The unconditional Lean theorem is `PrimeWalk.Exact.exact_formula` in [Exact687.lean](Exact687.lean).

### Why one observation works

Consider a symmetric nearest-neighbor walk on the integers modulo $P$. Before each step, kill it with probability $3/4$ at a rough site and let it survive elsewhere. Start one unit of mass at each site. Then $M_t$ is the sum of the $t$-step survival probabilities. Indeed, the product for $R_0$ counts shifts $b$ for which all $b+s$ with $s\in S$ are rough. For $R_t(a,S)$ sum the survival probabilities starting at $b+a+t$ over the same shifts. The extra condition in $S'$ selects exactly the starts subject to killing. Conditioning on the first step proves the recursion.

Put $c_d=\cos(\pi/d)$ and $d=Y+2$. The key bounds hold at every time $t$ for $x\ge3$.

$$
c_{Y+1}^{\,t}\le M_t\le 2Pd\,c_d^{\,t}.
$$

* On a longest run, the sine profile $\sin(i\pi/(Y+1))$ vanishes at the two ends outside the run and is at most one initially. Each averaging step multiplies the profile by $c_{Y+1}$. At its middle site the initial profile is exactly one by oddness. This gives the lower bound.
* Between consecutive rough sites, use the profile
  $A_i=(\sin(i\pi/d)+\sin((i+1)\pi/d))/\sin(\pi/d)$
  measured from either end. Each applicable value is at least one. Interior averaging multiplies it by $c_d$. At a rough site each neighbor is bounded using $A_1=1+2c_d$, and killing leaves $(1+2c_d)/4\le c_d$ because $d\ge3$. Induction bounds survival by $c_d^t A_i$. The inequality $\sin(\pi/d)\ge 1/d$ gives $A_i\le 2d$.

For any $B\ge d+1$, the cosine difference formula gives $c_{d+1}-c_d\ge B^{-3}$. Bernoulli's inequality yields $c_{d+1}^{B^3}\ge2c_d^{B^3}$. Since $P\le4^x$ and $Y<P$, we have $4Pd\le2^{4x+4}$. At time $T$ this gives

$$
c_{Y+1}^{\,T}\le M_T\le \tfrac12 c_{Y+3}^{\,T}.
$$

Taking the root and applying inverse cosine places $\pi/\arccos(M_T^{1/T})$ in $[Y+1,Y+3)$. Both endpoints are even. This proves the rounding rule. The initial choice of $B$ works because $Y<2^k$. For this last bound, expand a product of one root-of-unity binomial per prime. The product vanishes on the cover, is nonzero somewhere by the Chinese remainder theorem, and is a sum of at most $2^k$ geometric sequences. The resulting linear recurrence rules out $2^k$ consecutive initial zeros.

### A test with a margin

For $x\ge2$ and odd $m\ge3$, set $t=(m+1)^3(4x+4)$ and $D=c_{m+1}^t$. If $m\le Y$, the sine argument on $m$ sites gives $M_t\ge D$. Otherwise $Y+2\le m$, so the upper argument gives $M_t\le D/2$. Thus $M_t/D>3/4$ is an exact test with room for rounding error. Trying $m$ and $m+2$ certifies the proposed odd value $m$.

[ExampleExact687.py](ExampleExact687.py) uses integer arithmetic, outward rounding and rational bounds on cosine. It checks the test at $x=3,5,7$. At $x=7$ the ratio is at least $2^{154}$ for $m=9$ and less than $2^{-52}$ for $m=11$. This is a numerical check of the inequalities. The general proof is in Lean.

## 2. What follows for growth

### An elementary lower bound

[Sieve687.lean](Sieve687.lean) proves, for all sufficiently large $x$,

$$
Y(x)\ge\frac{x\log x}{3{,}000{,}000(\log\log x)^2}.
$$

Here is the choice of parameters before rescaling. For an integer $u$, put $L=\log u$, $\ell=\log L$, $z=\lfloor\exp(L/(200\ell))\rfloor$ and $C=\lfloor L/(10000\ell^2)\rfloor$. The target is $Cu$ positions with primes up to $32u$.

1. Use residue zero for primes $z\le p\le u$. Every remaining number either has all prime factors below $z$, or has the form $jp$ with $j\le C$ and $p>u$.
2. Rankin's trick bounds the first count by $u/L$. The proof bounds the Euler product at exponent $1-1/\log z$ by $(1+\log z)^{45}$, which is absorbed by the factor $(Cu)^{-1/\log z}$. Chebyshev estimates and the harmonic sum bound the second count by $4C(1+\log C)u/L$.
3. For each prime below $z$, remove its most populated residue class. The fraction left is at most $\prod_{p<z}(1-1/p)\le1/\log z$. The parameters leave at most $u/L$ positions. The primes in $(u,32u]$ suffice to cover these individually.
4. Apply monotonicity with $u=\lfloor x/32\rfloor$. The constant includes the loss from rounding.

This strengthens the elementary proof in the earlier package. A stronger lower bound, of order at least $x\log x\log\log\log x/\log\log x$, already follows from [Ford, Green, Konyagin, Maynard and Tao](https://arxiv.org/abs/1412.5029). See also the [formal problem's FGKMT variant](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/%C2%AB687%C2%BB/).

### Transferring the Jacobsthal estimate

The [December 14 Jacobsthal proof](https://github.com/xiao-qiu-qiu/jacobsthal-superlogarithmic-lean/releases/tag/v1.0.0) gives a short interval containing a point coprime to any nonzero modulus with at most $k$ distinct prime factors. Use $P$ as modulus and start at the first point of a longest nonrough run. The offset of the coprime point must be at least $Y$. Thus, for some $c,C>0$ and all sufficiently large $x$,

$$
Y(x)<C\pi(x)^2\exp\!\big[-c(\log\log \pi(x))^2\big].
$$

One may also use the weaker budget $k=x$. It gives $Y(x)(\log x)^A/x^2\to0$ for every fixed real $A$ because $-c(\log\log x)^2+A\log\log x\to-\infty$. Hence $B=x^2$ eventually suffices in the exact formula. Its time becomes $T=4x^7+4x^6$. The proof supplies no numerical starting point for this substitution.

The number of walk steps is only one cost. Evaluating the periodic recursion directly takes $O(PT)$ arithmetic operations and $O(P)$ storage. Its rational entries also grow in bit length. Even with polynomially many steps, this approach is expensive.

**Verification boundary.** I replayed the v1.0.0 proof export in Lean 4.36.0 with `leanchecker --from-export`. The default kernel accepted it. The export contains 66,545 theorem entries and only the three usual axioms. Its SHA-256 digest is `746f3912ae9a12fb509064a4b173df25ce8e02ebaab31a3008161006b27fb490`. In the Lean 4.33.1 file, `IntervalSaving` records the [source theorem's statement](https://github.com/xiao-qiu-qiu/jacobsthal-superlogarithmic-lean/blob/v1.0.0/lean/JacobsthalUnconditional.lean). The results `pi_bound`, `superlog` and `polynomial_steps` take that proposition as a hypothesis. These are two separate kernel checks. The exact formula with $B=2^k+2$, the finite tests and the sieve lower bound have no such dependency.

## 3. A faster way to compute small values

[Search687.lean](Search687.lean) formalizes the following method, adapted from [Ziller and Morack, Proposition 1.5 and Algorithm 2](https://arxiv.org/pdf/1611.03310#page=5).

For $x\ge2$, $[1,y]$ is coverable exactly when the odd primes up to $x$ can cover $[1,\lfloor y/2\rfloor]$. Removing one parity leaves at least that many points in an arithmetic progression of step two. Two is invertible modulo each odd prime. Conversely, cover the odds with the prime two and double the odd-prime residues to cover the evens.

Given the remaining interval, choose a prime order. At each step use the class of the first remaining position and remove every position in that class. If a cover exists, one of its primes covers this first point. Choose that prime now and repeat on the remaining set. This constructs a successful order. Conversely a successful order records a cover. There are at most $(k-1)!$ permutations after removing two, so the algorithm can avoid scanning a full primorial period. The permutation bound still grows factorially.

[Compute687.py](Compute687.py) implements a faster version using integer bit sets. At a state with $u$ positions, let $b_p$ be the largest number any single class of each remaining prime can cover. If $\sum b_p<u$, the branch fails. If each position can have its own prime, it succeeds. The program sometimes enumerates every useful class for the smallest prime instead of branching on the first position. It checks each returned witness against the original interval. The pruning and the Python implementation are outside the Lean proof. See [Hajdu and Saradha, §2.4](https://math.unideb.hu/sites/default/files/inline-files/jacobsrevsaradha.pdf#page=9) for related search bounds.

| $x$ | $Y(x)$ | Check |
|---|---|---|
| 2, 3, 5, 7 | 1, 3, 5, 9 | Lean kernel and Python |
| 11, 13, 17, 19 | 13, 21, 25, 33 | Lean kernel and Python |
| 23, 29, 31, 37 | 39, 45, 57, 65 | Python search |
| 41, 43, 47, 53, 59 | 73, 89, 99, 105, 117 | Python search |

For example, the search at $59$ produced the following covering witness for the integers 1 through 117. The top row gives each prime, the bottom its residue.

```
 2  3  5  7 11 13 17 19 23 29 31 37 41 43 47 53 59
 1  2  1  4  6 12 14  2  1 13 21 10 30 22 34  1 58
```

The search ruled out length 119 after 56,811 uncached calls. Parity rules out 118 as well. In independent checks, the program matched full enumeration of residue assignments in 496 small instances and direct primorial scans at all prime cutoffs through 19.

## Reproducing the work

The [verification logs](verification) and [covering witnesses](Values687.csv) accompany this note. [CheckSearch687.py](CheckSearch687.py) compares the search with enumeration in 496 small cases and with direct primorial scans. Each Lean file contains its own copy of the problem definitions, so check the files individually. Use Lean 4.33.1 with [Mathlib at the pinned revision](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). The Python scripts need only the standard library in Python 3.10 or newer.

```text
lake env lean -s65536 Exact687.lean
lake env lean -s65536 Sieve687.lean
lake env lean -s65536 Search687.lean
python ExampleExact687.py
python Compute687.py 59
```
