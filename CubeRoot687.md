# A cube-root sieve estimate and its effect on Erdős 687(i)

Take $m$ consecutive integers, translated to $[0,m)\cap\mathbb Z$. For each prime $p$ choose one class $r_p\bmod p$. Write $S(m,z)$ for the count avoiding all the classes for $p<z$. All estimates below are uniform over the choices. Write $L=\log m$, $\ell=\log L$.

**Claim and assumptions.** Using the two recent preprint inputs described below, I obtain, for some absolute $c>0$ and all sufficiently large $m$,

$$
 S(m,m^{1/3})\ \le\ \frac mL\left(2-c\frac{\ell^2}{L}\right). \tag{1}
$$

The same upper bound holds for the maximal size of an admissible subset of $m$ consecutive integers, since such a subset omits a class at every prime. This falls short of the conjectured leading constant 1 for [admissible tuples](https://www.erdosproblems.com/1204). Section 5 shows how a larger saving in (1) would improve the upper bound on [Erdős 687](https://www.erdosproblems.com/687).

This is a proposed paper proof. It depends on the return and interpolation arguments of [*A superlogarithmic saving for Jacobsthal's function*, 14 December 2026, fixed revision](https://github.com/xiao-qiu-qiu/jacobsthal-superlogarithmic-lean/blob/48cf4ece9f334a68ddf817efcdada2e2bf14b989/paper/effective_h2_paper.tex), called H2 here, and on [*Uniform exclusion of Landau–Siegel zeros*](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/Uniform-exclusion-of-Landau-Siegel-zeros-October-1-2026/paper.pdf). I use the claimed results of these preprints as inputs. The modifications below and (1) have not been formally checked or independently refereed. No priority claim is made.

The proof works by contradiction. A nearly sharp upper sieve would force almost all the medium-sized forbidden classes to agree with one rational number. For such classes the count can be bounded by enumerating primes and products of two primes. The resulting leading constant is at most $1+\log 2<2$.

## 1. Starting the return argument at an upper sieve

If (1) fails, take a sequence $m\to\infty$ with

$$
 E(m)=K+L\left(2-\frac{L}{m}S(m,m^{1/3})\right)=o(\ell^2).
$$

Here $K$ is H2's fixed additive constant making the upper defect at least 1. This is possible by [H2 (3)](https://github.com/xiao-qiu-qiu/jacobsthal-superlogarithmic-lean/blob/48cf4ece9f334a68ddf817efcdada2e2bf14b989/paper/effective_h2_paper.tex#L161-L305), which also bounds any negative part of the unshifted defect. All limits in Sections 1–4 refer to this sequence.

We need the following output of the [return argument (7)–(8) and the interpolation in H2 §§3–4](https://github.com/xiao-qiu-qiu/jacobsthal-superlogarithmic-lean/blob/48cf4ece9f334a68ddf817efcdada2e2bf14b989/paper/effective_h2_paper.tex#L307-L690). Write $y=\exp(L^{0.1})$. There is a random decreasing sequence of primes with product $d$ and a deterministic list of at most $\exp(L^{0.03})$ reduced rational numbers $B/A$, $0<A\le\exp(L^{0.04})$, $|B|/A\le m\exp(L^{0.04})$. With probability $1-o(1)$ some one list entry satisfies

$$
 A r_p\equiv B\pmod p \qquad (p\mid d,\ p>y). \tag{2}
$$

Call this alignment. We explain the change of starting point, since we use this output outside the covering hypothesis of H2.

H2 uses a first prime to reach an upper state. Here we already have that state. Begin at length $X=m$ and upper parameter 3, with the above defect. Use just the successive full returns of H2 (7). At height $u=\log X$ a return is a decreasing string of primes, terminated at the first positive even step where the remaining logarithmic height divided by the log of the last prime is at most 3. If the string has product $e$ and remaining proportion $r=1-\log(e)/u$, its weight is $1/(er^2)$ and the child length is $\lceil X/e\rceil-1$. Normalize by the total weight. Use the same cutoff $g=c_0(1+\log(u/U_*))^{-0.98}$ with $U_*=L^{0.01}$ until $u\le A_*U_*$, with the constants of H2. Each prime in a string has log at least $gu/3$.

The changes to H2 (8) are as follows.

* The initial height is $L$. At each return $gu/4\le u'\le0.61u$. H2 (7) bounds the normalizing mass by $1+O(g^{1.04})$ and the next expected defect by at most $(1+Cg^{1.04})E(X)$. The sum of $g^{1.04}$ along any path is bounded by geometric height decrease and $0.98\cdot1.04>1$. Iterating from our deterministic initial defect gives terminal expected defect $o(\ell^2)$. Markov's inequality gives defect $o(\ell^2)$ off an event of probability $o(1)$.
* A product determines its path, by decreasing order and the first-return rule. The product of remaining proportions is at least the terminal height divided by $L$. Consequently the probability of any single product $d$ is $O(L^2/d)$. Rounding gives $0\le m/d-X\le2$ for the terminal length by induction, since each new error is at most one plus the previous error divided by the new product. Thus $d\ge m^{0.9}$ eventually. Every factor exceeds the terminal cube root.
* The progression is $b_d+dx$, $0\le x<X$, where $0\le b_d<d$ and $b_d\equiv r_p\bmod p$ for $p\mid d$. This follows by composing the least nonnegative representatives at each stage. A later prime sees exactly the pulled-back class. The terminal height is comparable with $L^{0.01}$.

These are the hypotheses used in H2 §4. In particular the short lists there use the terminal window and its defect. The polynomial and grid counts use the distinct products, their size, and the bound on individual probability. The final reduction from lines uses the congruences for $b_d$. No restriction on a distinguished first prime is needed for those steps. Applying that argument gives (2).

## 2. From a list to one rational number

We show that one entry of the list satisfies

$$
 \sum_{\substack{y<p<m^{1/3}\\ A r_p\not\equiv B\bmod p}}\frac1p=o(1). \tag{3}
$$

This adapts [the synchronization in H2 §5](https://github.com/xiao-qiu-qiu/jacobsthal-superlogarithmic-lean/blob/48cf4ece9f334a68ddf817efcdada2e2bf14b989/paper/effective_h2_paper.tex#L692-L779) to the new start. In what follows, the exponent of a prime is its logarithm divided by $L$, unless another height is specified.

Two different entries aligning the same prime force it to divide a nonzero integer $BA'-B'A$ of size at most $2m\exp(3L^{0.04})$. Consequently the primes above $y$ with multiple aligning entries have reciprocal sum $o(1)$, by bounding the number for each pair by $O(L)$ and summing over the list.

Take the first two exponents in $[0.28,0.29]$ and $[0.23,0.24]$. Every such pair is a first return, since the residual proportion is between $0.47$ and $0.49$ and is less than three times the second exponent. Its probability is bounded below by a fixed positive multiple of $1/(p_1p_2)$. Each band has reciprocal mass bounded away from zero by Mertens' theorem. Under independent draws within the two bands with probabilities proportional to $1/p$, the uniquely aligning entries must therefore be defined and equal with probability $1-o(1)$ by (2). The dot product of the two distributions is bounded by the largest atom of the first. Hence one fixed entry accounts for all but $o(1)$ reciprocal mass in the first band.

Condition the path on these two initial bands. The probability of the conditioning event is bounded below. Each pair also has probability $O(1/(p_1p_2))$, so (2) now holds with this fixed entry with probability $1-o(1)$. Subsequent returns follow the original transition rule. Their initial height is between $0.46L$ and $0.50L$ for large $m$.

For clarity, the small-prime part of the synchronization uses the following facts from H2 §5.

1. At a return start of height $u\ge3L^{0.1}$, a prime with $\log p/u\in[a,0.30]$, $0<a<0.30$ fixed, has conditional probability at least $c_a/p$ of starting the return. This follows by completing with a fixed odd number of decreasing primes in the bands specified in H2. The lower cutoff $g$ tends uniformly to zero at these heights.
2. For $L^{0.1}<x=\log p\le0.13 L$, with probability at least $1/2$ some return starts at height between $x/0.30$ and $x/a$, for $a$ small and fixed. Indeed the initial height is at least $x/0.30$. The probability of jumping from above $x/a$ to below $x/0.30$ is bounded in total by $C(a/0.30)^{1.04}/(1-0.61^{1.04})$ using the return tail in (7), with rounding absorbed in $C$. The terminal height is smaller than $x/0.30$.
3. For a misaligned prime in this range, attempt the draw at the first such height only if no previous return after the initial pair started at a misaligned prime in this range. The probability of attempting is at least $1/2-o(1)$ by (2) under the conditioning. Successful attempts for different primes are disjoint, since they would each be the first mismatch. Their union has probability $o(1)$. The sum of $1/p$ for these primes is therefore $o(1)$.

Finally take any first prime with exponent $t\in[0.13,1/3)$. Put $v=(1-t)/9.5$ and append seven decreasing primes of exponents in $[(1-1/70)v,v]$. These are below $t$ and in $[0.06,0.10]$. After eight steps the remaining proportion lies in $[2.5v,2.6v]$, less than three times the last exponent. After the earlier even steps the remaining proportion is at least $4.5v$. Thus this is a first return. The reciprocal mass of the band for the seven primes is bounded below uniformly. By the previous paragraph we may require them all to align uniquely with the fixed entry, losing $o(1)$ of that mass. The reciprocal product sum over decreasing septuples is still bounded below, by removing repetitions and dividing by $7!$. Each first prime therefore has unconditional probability at least $c/p$ of starting such a return. If it fails to align with the fixed entry, every such path fails (2). Summing over these first primes proves (3).

## 3. An upper count for classes with a common center

Keep the original classes at primes through $y$. At all $y<p<m^{1/3}$ replace the classes by the aligned classes. For an original survivor lost at a changed prime $p$ the progression of indices has length $m/p+O(1)$. It misses one class at every prime $q<(m/p+O(1))^{1/3}$ other than possibly $p$, since the progression step is invertible there. This cube root is below $m^{1/3}$, and we may impose a least occupied missing class at $p$ at a cost of a factor at most $(1-1/p)^{-1}$. The usual upper sieve at the cube root bounds the number lost per prime by $O(m/(pL))$. Equation (3) makes the total loss $o(m/L)$.

Put $H=m\exp(4L^{0.04})$, so $|Ax-B|\le H$ on the interval. Also impose the aligned classes at primes in $[m^{1/3},2H^{1/3}]$. Their reciprocal mass is $o(1)$, and the same progression argument with the updated table costs $o(m/L)$. We bound the final survivor count.

For $Ax-B\ne0$, factor $|Ax-B|=a n$ with $a$ the entire part supported on primes up to $y$. The value zero costs at most one point. As in [the small-prime decomposition of the survivor note](Critical687.md), the allowed prime divisors of $a$ form the set

$$
 \mathcal D=\{p\le y:p\nmid A,\ Ar_p\not\equiv B\pmod p\}.
$$

The residual factor $n$ has at most two prime factors counted with multiplicity since they exceed $2H^{1/3}$. Put $R=\exp(L^{0.2})$. The count with $a>R$ is at most

$$
 2H\sum_{\substack{a>R\\p\mid a\Rightarrow p\le y}}\frac1a
 \le 2H R^{-1/\log y}
       \prod_{p\le y}\left(1-p^{-1+1/\log y}\right)^{-1}
 =o(m/L).
$$

Indeed each positive value of $|Ax-B|$ has at most two preimages, and the product is $O(\log y)$ by Mertens' theorem and $\sum_{p\le y}(\log p)/p\ll\log y$. Here and in such sums over divisors the letter $p$ denotes a prime. We can also remove all cases with $n\le t_0=m\exp(-L^{0.3})$ at cost $O(Rt_0)=o(m/L)$.

The prime case $n=s$ costs $(1+o(1))m/L$ by the calculation of (4) in [Critical687.md](Critical687.md). For completeness we give the additional argument for $n=qs$, $q\le s$ prime. For the smaller prime we need only sum over $2H^{1/3}<q\le\sqrt H$, and we may drop $q\le s$ once this range has been imposed. In particular $s>t_0/q\ge m^{0.4}$ for large $m$.

Fix $a\le R$, $q$ in this range and a sign $\sigma=\pm1$. The real interval $J$ for $s$ defined by $0\le(B+\sigma a q s)/A<m$ and $s>t_0/q$ is contained in $[t_0/q,H/q]$. Its length is at most $\zeta_\sigma mA/(a q)$, where $\zeta_\sigma$ is the proportion of the original real interval on the corresponding side of the center and $\zeta_++\zeta_-=1$. Integrality fixes $s\equiv-\sigma B/(a q)\bmod A$. Since $q>y$, multiplication by $q$ permutes the reduced classes and leaves all the small-prime proportions unchanged. With

$$
 g(a)=\prod_{\substack{p\in\mathcal D\\p\nmid a}}\left(1-\frac1{p-1}\right),
$$

the density after imposing those conditions is $g(a)/A$, and $\sum_a g(a)/a=1$ over integers supported on $\mathcal D$.

Here are the error details for this use of the prime count. In (5) of [Critical687.md](Critical687.md), the same [Thorner–Zaman theorem](https://arxiv.org/pdf/2108.10878v2#page=3) with the stated uniform zero gap gives an error $O((H/q)\exp(-c_1\sqrt L))$ for $J$, with $c_1>0$ absolute. Both endpoints are at least $m^{0.4}$ and the moduli are at most $\exp(L^{0.2})$. If the interval is empty there is no error. The important factor $1/q$ comes from the upper endpoint, including when we apply partial summation. Use the same upper Bonferroni truncation of order $2\lceil L^{0.05}\rceil$ as in that note. Summing the analytic errors over $q$, the two signs, $a\le R$ and intersections gives at most

$$
 H\exp(-c_1\sqrt L+O(L^{0.2}))\sum_q1/q=o(m/L).
$$

The error from completing the scalar product is bounded by a constant times

$$
 \frac mL\,\frac A{\varphi(A)}(1+\log R)
             \exp(-c_2 L^{0.05}\ell)\sum_q1/q=o(m/L).
$$

The reciprocal sum here is $O(1)$. These estimates use the exact same active prime conditions as in the prime case, since $q$ is fixed and is a unit at every active prime.

Uniformly on $J$, $\log s=(1+o(1))\log(m/q)$. After summing over $a,\sigma$, the two-prime count is at most

$$
 (1+o(1))m\sum_{2H^{1/3}<q\le\sqrt H}\frac1{q\log(m/q)}+o(m/L)
 =\frac mL\left(\int_{1/3}^{1/2}\frac{du}{u(1-u)}+o(1)\right)
 =(\log 2+o(1))m/L.
$$

The integral follows by partial summation of the prime reciprocal estimate. The endpoints of the exponent interval differ from $1/3,1/2$ by $o(1)$.

## 4. Contradiction

The original count is at most $(1+\log 2+o(1))m/L$, including every discarded contribution. Our small-defect assumption requires $(2+o(1))m/L$. This contradiction proves (1) subject to the stated inputs. The constants are not evaluated. The proof uses the entire near-equality hypothesis at the scale $\ell^2/L$ during interpolation. Consequently this argument does **not** justify replacing $c\ell^2/L$ in (1) by any fixed positive constant.

## 5. A quantitative route to a power saving for the covering problem

The following implication is independent of the return argument. Suppose that on all sufficiently large intervals of length $M$ the cube-root upper bound is

$$
 S(M,M^{1/3})\le (2-\Delta(M)) M/\log M,\qquad 0\le\Delta(M)\le 2.
$$

For $m$ large set

$$
 \delta_m=\inf_{\sqrt m-1\le M\le m^{3/4}+1,\ M\in\mathbb N}\Delta(M).
$$

Then, for $\sqrt m\le z\le m^{3/5}$, if $U$ points remain after the classes through $z$, one has

$$
 \boxed{\displaystyle
 \delta_m\log 3\ \le\
 2\log\left(\frac{b}{1-b}\right)+\frac{UL}{m}+O(1/L),
 \qquad b=\frac{\log z}{L}.} \tag{4}
$$

To prove this, first remove all points hit by primes below $m^{1/4}$. The remaining set has size at least $(2\log 3-O(1/L))m/L$ by [Iwaniec (1.4)](https://matwbn.icm.edu.pl/ksiazki/aa/aa19/aa1911.pdf#page=2) at parameter 4, or H2 (3). Charge each subsequent removal to the first prime $p$ responsible, in increasing order. For $m^{1/4}\le p\le\sqrt m$, index the progression inside a window of length $M=\lceil m/p\rceil$. We have $M\le p^3$ because $m\le p^4$. Every prime below $M^{1/3}$ is therefore smaller than $p$, so the progression indices of first hits miss a class at each such prime. This gives at most $(2-\delta_m)M/\log M$ first hits at $p$. For $\sqrt m<p\le z$, the usual cube-root upper bound with coefficient $2+O(1/L)$ suffices. Rounding the progression lengths costs $O(m/L^2)$ in total since $M\gg m^{2/5}$, $p\ge m^{1/4}$. By [prime reciprocal summation](https://projecteuclid.org/journals/illinois-journal-of-mathematics/volume-6/issue-1/Approximate-formulas-for-some-functions-of-prime-numbers/10.1215/ijm/1255631807.pdf#page=7) the two normalized upper bounds sum to

$$
 (2-\delta_m)\int_{1/4}^{1/2}\frac{du}{u(1-u)}
 +2\int_{1/2}^b\frac{du}{u(1-u)}+O(1/L).
$$

Comparing with the lower bound proves (4). The finite progression, endpoint and counting steps are in [PowerRoute687.lean](PowerRoute687.lean), in the theorems `reindex`, `fourth_root_width` and `sieve_transfer`.

Consequently (1) gives $\gg m\ell^2/L^2$ survivors through $\sqrt m\exp(c'\ell^2)$ for sufficiently small $c'>0$. This agrees with [the direct lower-state approach](Critical687.md). It recovers the scale of H2's upper bound for $Y$.

If one could prove instead a fixed $\Delta(M)\ge\delta>0$, the improved coefficient would also apply above $\sqrt m$ for every fixed $b<1$, because all the progression lengths still tend to infinity. Repeating the integral with coefficient $2-\delta$ throughout would give, for $0<\delta<2$,

$$
 \limsup_{x\to\infty}\frac{\log Y(x)}{\log x}
 \le 1+3^{-\delta/(2-\delta)}<2. \tag{5}
$$

Indeed a full cover requires $(2-\delta)\log(3b/(1-b))\ge 2\log3-o(1)$. Any exponent strictly above the claimed bound and below 2 would give a contradiction by taking a covered initial subinterval of that power length. This would be a fixed power saving. Even the conjecturally natural cube-root example with aligned zero classes leaves the primes and the products of two primes above the cutoff, with leading coefficient $1+\log 2$. This limits the exponent one can obtain from (5) alone. The [admissible set argument](Admissible687.md) uses additional information from the other primes.

## 6. A weaker sufficient target for a power saving

A fixed pointwise improvement in (1) would be more than is needed. There is a test on many progressions **of the same table** that would also suffice.

Take the band $m^{1/4}\le p\le\sqrt m$, write $\theta_p=\log p/L$, $M_p=\lceil m/p\rceil$, and let $F_p$ count the points whose first hit is at $p$. Define

$$
 d_p=2-\frac{\log M_p}{M_p}F_p,\qquad
 \mathcal D_m=\sum_{m^{1/4}\le p\le\sqrt m}
                      \frac{d_p}{p(1-\theta_p)}.
$$

The same argument as (4), now retaining each actual count, gives

$$
 \mathcal D_m\le 2\log\frac{b}{1-b}+\frac{UL}{m}+O(1/L).
 \tag{6}
$$

This holds uniformly up to any fixed upper limit for $b$ below 1. Indeed $0\le 2-d_p\le2+O(1/L)$ by the cube-root sieve. Replacing $L M_p/(m\log M_p)$ by $1/(p(1-\theta_p))$ costs $O(1/m)$ per term. The constant term integrates to $2\log 3$ and cancels the initial lower estimate. Near the square root (1) guarantees $\mathcal D_m\gg\ell^2/L$.

Suppose there were absolute constants $\alpha,\eta>0$ such that for **every** sufficiently large $m$ and every common table, the primes in this band with $d_p\ge\eta$ had reciprocal sum at least $\alpha$. The other primes have $d_p\ge-O(1/L)$, and $1/(1-\theta_p)\ge4/3$. Then $\mathcal D_m\ge4\alpha\eta/3-o(1)$, and (6) for full covers would imply

$$
 \limsup_{x\to\infty}\frac{\log Y(x)}{\log x}
 \le 1+\exp(-2\alpha\eta/3).
$$

This would allow individual progressions to attain the upper sieve limit and would only require controlling the simultaneous behavior. The fixed constants in this hypothesis have not been proved.

One obstacle to extending the present proof is visible in [H2 §§4.1–4.3](https://github.com/xiao-qiu-qiu/jacobsthal-superlogarithmic-lean/blob/48cf4ece9f334a68ddf817efcdada2e2bf14b989/paper/effective_h2_paper.tex#L460-L653). That argument keeps $h$ sampled prime slots, uses $n_*$ labels per slot and requires $n_*^h\ge F_0^{200}$. With $h=O(\ell)$ and $n_*\le L^{O(1)}$ this forces $\log F_0=O(\ell^2)$, while the gain in the extended sieve square there is of order $\log F_0$. Enlarging constants within those sampling rates cannot reach a fixed normalized saving. This is a limitation of that parameter choice. The test in (6) leaves open an argument using correlations between different first-hit progressions.
