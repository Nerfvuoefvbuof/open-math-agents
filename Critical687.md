# A lower bound for survivors beyond the square root

For an integer $m$ write $I=[0,m)\cap\mathbb Z$, $L=\log m$ and $\ell=\log L$. For a finite set of primes $\mathcal P$ choose one class $r_p\bmod p$ for each $p\in\mathcal P$. Write $U(\mathcal P)$ for the number of points of $I$ avoiding all these classes. All logarithms are natural. The estimates hold for any interval of $m$ consecutive integers by translation.

**Theorem.** There are absolute constants $b,c>0$ such that for all sufficiently large $m$ and every assignment,

$$
 U\big(\{p:p\le\sqrt m\,\exp(c\ell^2)\}\big)
 \ \ge\ b\,\frac{m\ell^2}{L^2}. \tag{1}
$$

The bound persists with a smaller constant under a further sparse set of arbitrary choices. The precise cost of these choices is given in (8) below.

This is a paper argument. It uses an intermediate implication from the [14 December Jacobsthal manuscript, fixed revision](https://github.com/xiao-qiu-qiu/jacobsthal-superlogarithmic-lean/blob/48cf4ece9f334a68ddf817efcdada2e2bf14b989/paper/effective_h2_paper.tex), denoted by H2, and [OpenAI's uniform exclusion of Landau–Siegel zeros, Theorem 1](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/Uniform-exclusion-of-Landau-Siegel-zeros-October-1-2026/paper.pdf). Both are preprint inputs. This use of their results has not been checked in Lean. H2's stated interval bound alone would not give this count. No claim of priority is made.

## 1. The implication needed from H2

Let $T=U(\{p:p<\sqrt m\})$ and put $y=\exp(L^{0.1})$. Consider **any sequence** of such tables with $m\to\infty$ and

$$
 T=o(m\ell^2/L^2). \tag{2}
$$

Then there are coprime integers $A>0,B$ for each table with

$$
 \max\left(A,\frac{|B|}{Am}\right)\le \exp(L^{0.04}),\qquad
 \sum_{\substack{y<p<\sqrt m\\ Ar_p\not\equiv B\pmod p}}\frac1p=o(1).
 \tag{3}
$$

Here is how to restrict the argument in H2 to this hypothesis. Extend the table arbitrarily at larger primes. In H2 §1 the assumed cover and the bound on its number of primes are used to derive H2 (2), namely $L^2T/m=o(\ell^2)$. This is exactly our assumption. The [signed sieve estimates in §2, ending in (5)](https://github.com/xiao-qiu-qiu/jacobsthal-superlogarithmic-lean/blob/48cf4ece9f334a68ddf817efcdada2e2bf14b989/paper/effective_h2_paper.tex#L161-L305) hold for arbitrary forbidden classes. In particular the root estimate there gives

$$
 \sum_{m^{1/4}<q<\sqrt m}\frac{E(Y_q)}q
 \ll 1+L^2 T/m=o(\ell^2)
$$

with $Y_q=\lceil m/q\rceil-1$ and $E$ the upper sieve defect with its fixed additive constant as defined in H2. The [return process and interpolation in §§3–4](https://github.com/xiao-qiu-qiu/jacobsthal-superlogarithmic-lean/blob/48cf4ece9f334a68ddf817efcdada2e2bf14b989/paper/effective_h2_paper.tex#L307-L690) start from this average. The path law uses $m$ and the prime ranges, and the good-path estimate H2 (8) uses this bound on the average defect. The ensuing list of rational numbers comes from the classes on those paths. None of these steps requires the original interval to be covered. The [common-center argument in §5](https://github.com/xiao-qiu-qiu/jacobsthal-superlogarithmic-lean/blob/48cf4ece9f334a68ddf817efcdada2e2bf14b989/paper/effective_h2_paper.tex#L692-L779) gives (3). Its only enlargement involving the original cutoff $Z$ adds the negligible reciprocal mass on $[\sqrt m,Z]$, which we omit. We stop before §6 uses the cover again.

## 2. Counting points for a fixed rational center

Fix **any** $A,B$ satisfying the size and coprimality conditions of (3), and any table through $y$. For $p>y$, call a class aligned when $Ar_p\equiv B\bmod p$. The denominator $A<y$ is invertible at such primes. Put

$$
 R=\exp(L^{0.2}),\qquad t_0=m\exp(-L^{0.3}),\qquad H=m\exp(4L^{0.04}).
$$

Uniformly in these data there is a set $\mathcal B\subseteq I$ with

$$
 |\mathcal B|=(1+o(1))m/L \tag{4}
$$

avoiding the chosen classes through $y$ and the aligned classes at **every** prime $y<p\le t_0$. We prove this by adapting the [prime construction in H2 §6, (15)–(20)](https://github.com/xiao-qiu-qiu/jacobsthal-superlogarithmic-lean/blob/48cf4ece9f334a68ddf817efcdada2e2bf14b989/paper/effective_h2_paper.tex#L782-L912).

### Prime distribution used in the count

For a reduced class $u\bmod D$, uniformly for $1\le D\le\exp(L^{0.2})$ and $t_0\le t\le H$,

$$
 \vartheta(t;D,u)=\frac t{\varphi(D)}\left(1+O(e^{-c_1\sqrt L})\right)
$$

for an absolute $c_1>0$. To see this, use [Thorner and Zaman, Corollary 1.4 and Remark 1.5](https://arxiv.org/pdf/2108.10878v2#page=3). Here $t\ge D^{12}$ for large $m$. Their two error exponents dominate a constant times $\sqrt L$. A possible exceptional real zero $\beta$ comes from a primitive real character of conductor $3\le f\le D$, since the additional Euler factors have no positive real zeros. The [uniform zero gap](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/docs/003.md#L9-L13) gives $(1-\beta)\log f\gg1$. Thus its relative contribution $t^{\beta-1}/\beta$ is $O(\exp(-c_2 L^{0.8}))$, since an exceptional zero in that formula has $\beta>1/2$. For $D=1$ use $D=2$ and account for the prime 2. Partial summation now gives, on every subinterval $J\subseteq[t_0,H]$,

$$
 \#\{s\in J:s\text{ prime},\ s\equiv u\bmod D\}
 =\frac1{\varphi(D)}\int_J\frac{dt}{\log t}
     +O(H\exp(-c_3\sqrt L)). \tag{5}
$$

The absolute error is uniform even for very short intervals, including endpoint changes.

### A decomposition at the small primes

Let $\mathcal D$ consist of the primes $p\le y$ with $p\nmid A$ and $Ar_p\not\equiv B\bmod p$. Sum over positive integers $a$ supported on $\mathcal D$, including 1, and put

$$
 g(a)=\prod_{\substack{p\in\mathcal D\\p\nmid a}}
          \left(1-\frac1{p-1}\right).
$$

The weights $g(a)/a$ form a probability distribution. Each prime $p\in\mathcal D$ gets exponent $j\ge1$ with probability $p^{-j}$ and exponent zero with the remaining probability. In particular

$$
 \mathbb E\log a
 =\sum_{p\in\mathcal D}\frac{p\log p}{(p-1)^2}
 \ll\log y,\qquad
 \sum_{a\le R}g(a)/a=1-o(1)
$$

by the standard prime harmonic estimate and Markov's inequality.

Take $\mathcal B$ to be the integers $x\in I$ avoiding the small chosen classes and satisfying

$$
 Ax-B=\sigma a s,\qquad \sigma\in\{-1,1\},\quad a\le R,
 \quad s>t_0\text{ prime}.
$$

The representation is unique because $a$ is the entire part of $|Ax-B|$ supported on primes through $y$. It gives the required avoidance at every aligned prime through $t_0$ above $y$.

For fixed $\sigma,a$, the real condition $0\le(B+\sigma a s)/A<m$ with $s>t_0$ gives an interval $J_{\sigma,a}\subseteq[t_0,H]$. Its length is $\zeta_\sigma mA/a+O(t_0)$, where $\zeta_\sigma$ is the proportion of the real interval $[0,m)$ on which $\sigma(Ax-B)>0$. We have $\zeta_++\zeta_-=1$. Integrality imposes a reduced class $s\equiv-\sigma B/a\bmod A$ since $(a,A)=1$. Within this class the active restrictions are as follows.

* For $p\mid A$, the condition $x\not\equiv r_p\bmod p$ excludes one of the $p$ reduced lifts modulo $Ap$. The forbidden proportion is $v_p=1/p$.
* For $p\in\mathcal D$ with $p\nmid a$, the same condition excludes one nonzero class modulo $p$, so $v_p=1/(p-1)$.

All other restrictions are automatic. For $p\mid a$ the residue of $Ax-B$ is zero, and for an aligned $p\le y$ outside $A$ the factors $a,s$ are both prime to $p$. If $g(a)=0$, the sole odd class at 2 is excluded and there are no candidates.

For a product $d$ of distinct active primes the intersection of their forbidden conditions is one reduced class modulo $Ad$, with $1/\varphi(Ad)=(\prod_{p\mid d}v_p)/\varphi(A)$. To see this even when $(A,d)>1$, write $s=s_0+Aj$ in its base class and impose a single residue on $j$ at each active prime dividing $d$. Truncate inclusion–exclusion on both sides at orders $2k$ and $2k+1$, where $k=\lceil L^{0.05}\rceil$. Every resulting modulus has $\log(Ad)\le L^{0.04}+(2k+1)L^{0.1}<L^{0.2}$, so (5) applies. The number of summands over the two signs and all $a\le R$ is at most $2R\exp(O(L^{0.15}))$, by counting all positive integers $d$ up to the product bound. Their combined analytic error is $o(m/L)$.

In the main term the product over active primes is

$$
 \prod_p(1-v_p)=\frac{\varphi(A)}A g(a).
$$

Since $\sum_p v_p\ll\ell$ over those primes, the error in completing either scalar truncation to this product is at most
$\sum_{j\ge2k}(C\ell)^j/j!\le\exp(-c_4 L^{0.05}\ell)$.
After summing, its contribution is

$$
 \ll\frac mL\,\frac A{\varphi(A)}(1+\log R)\exp(-c_4 L^{0.05}\ell)=o(m/L),
$$

using $|J_{\sigma,a}|\le mA/a$ and $A/\varphi(A)\ll 1+\log A$. Hence

$$
 |\mathcal B|=\sum_{\sigma=\pm1}\sum_{a\le R}\frac{g(a)}A
       \int_{J_{\sigma,a}}\frac{dt}{\log t}+o(m/L).
$$

Here the sum runs over both signs and the specified integers $a$. Uniformly $\log t=(1+o(1))L$. The cut at $t_0$ costs $O(Rt_0/L)=o(m/L)$. The mass identity for $g(a)/a$ proves (4).

## 3. What larger primes can remove

For a prime $p$ put $X_p=\lceil m/p\rceil$. Choose a fixed $X_0\ge3$ large enough for the exact upper bound at $v=2$ in [H2 §2, first lemma](https://github.com/xiao-qiu-qiu/jacobsthal-superlogarithmic-lean/blob/48cf4ece9f334a68ddf817efcdada2e2bf14b989/paper/effective_h2_paper.tex#L188-L218). Write

$$
 C_m(p)=
 \begin{cases}
  2X_p/\log X_p & X_p\ge X_0,\\
  X_p & X_p<X_0.
 \end{cases}
$$

Indeed the lemma bounds by $2X/\log X$ the size of any subset of $X$ consecutive integers missing at least one residue at each prime $j<\sqrt X$.

**Fixed-center estimate.** For any coprime $A>0,B$ satisfying the size conditions in (3), add any finite set $\mathcal Q$ of primes $p>y$ to the table through $y$. Put

$$
 \mathcal Q'=\{p\in\mathcal Q:p>t_0\text{ or }Ar_p\not\equiv B\pmod p\}.
$$

Then

$$
 U(\{p:p\le y\}\cup\mathcal Q)
 \ge (1-o(1))m/L-\sum_{p\in\mathcal Q'}\frac{C_m(p)}{1-1/p}. \tag{6}
$$

In fact the points of $\mathcal B$ in a prescribed class modulo $p$ have indices in at most $X_p$ consecutive integers. Embed these indices in an interval of length $X_p$. At each prime $j<\sqrt{X_p}$ other than $p$, the step $p$ is invertible. Use the original forbidden class for $j\le y$ and the aligned class above $y$, possible since $\sqrt{X_p}<t_0$. If $p<\sqrt{X_p}$, discard the least occupied residue of the indices modulo $p$, retaining at least a fraction $1-1/p$. The lemma or the trivial bound for small $X_p$ now applies. For $p\ge\sqrt{X_p}$ the factor $(1-1/p)^{-1}$ can be omitted. Taking the union bound and using (4) proves (6). For example, if $\mathcal Q$ lies below $m^{1-\delta}$ for fixed $\delta\in(0,1)$, the loss in (6) is at most
$(2/\delta+o(1))(m/L)\sum_{p\in\mathcal Q'}1/p$.

Apply (6) to a sequence satisfying (2), using its centers from (3) and $\mathcal Q=\{p:y<p<\sqrt m\}$. With $\delta=1/2$ the loss is $o(m/L)$. Thus $T\ge(1-o(1))m/L$, contradicting (2). By taking a sequence with normalized counts tending to zero if the uniform assertion failed, we have proved that some absolute $\kappa>0$ satisfies

$$
 T\ge\kappa\,m\ell^2/L^2 \qquad(m\text{ sufficiently large}). \tag{7}
$$

**Arbitrary additional primes.** For every finite set $\mathcal R$ of primes $p\ge\sqrt m$ and every table, we have

$$
 U(\{p:p<\sqrt m\}\cup\mathcal R)
 \ge\kappa\,m\ell^2/L^2-\sum_{p\in\mathcal R}C_m(p). \tag{8}
$$

This time apply the same progression argument to the $T$ survivors themselves. Every prime $j<\sqrt{X_p}$ already has a forbidden class since $\sqrt{X_p}<\sqrt m\le p$. No center or discarded residue is needed.

To get (1), put $Z=\sqrt m\exp(c\ell^2)$. Uniformly on $\sqrt m\le p\le Z$ one has $C_m(p)\le(4+o(1))m/(pL)$. By [Rosser and Schoenfeld, Theorem 5](https://projecteuclid.org/journals/illinois-journal-of-mathematics/volume-6/issue-1/Approximate-formulas-for-some-functions-of-prime-numbers/10.1215/ijm/1255631807.pdf#page=7),

$$
 \sum_{\sqrt m\le p\le Z}\frac1p
 =\log\left(1+\frac{2c\ell^2}L\right)+O(1/L)
 =(2c+o(1))\ell^2/L.
$$

It follows that these primes cost at most $(8c+o(1))m\ell^2/L^2$. Taking $c=\kappa/32$ proves (1) with $b=\kappa/2$. For any further primes above $Z$ with total $C_m$ cost at most $\kappa m\ell^2/(4L^2)$, we retain at least $\kappa m\ell^2/(4L^2)$ survivors. In particular this holds for primes $Z<p\le m^{1-\delta}$ with reciprocal sum at most $\delta\kappa\ell^2/(16L)$ for fixed $0<\delta<1/2$. For arbitrary large primes a pure reciprocal sum cannot suffice. Distinct primes larger than any prescribed threshold can cover one point each at arbitrarily small total reciprocal cost.

The result counts survivors in the range of the superlogarithmic Jacobsthal saving. It does not improve that saving to a fixed power of $m$ or determine the order of growth in [Erdős 687(i)](https://www.erdosproblems.com/687).
