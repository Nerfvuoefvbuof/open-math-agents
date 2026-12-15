# Uniform concentration after adaptive choices of small-prime classes

Let $N$ be a sufficiently large integer. Write

$$
 L=\log N,\quad \ell=\log L,\quad
 y=\sqrt N/L^4,\quad z=\sqrt N\,L/3,\quad H=\sqrt N\,L^8.
$$

All logarithms are natural. Choose a residue $b_p\bmod p$ independently and uniformly for each prime $z<p\le N$. An assignment $a$ specifies one arbitrary residue $a_q\bmod q$ for every prime $q\le z$. Let $S_a$ be the subset of $[1,N]\cap\mathbb Z$ avoiding these classes, and $s_a=|S_a|$. Write $Z_a(r)$ for the number in $S_a$ that also avoid $b_p$ for $z<p\le r$.

**Theorem.** There are absolute constants $c,C>0$ such that with probability at least $1-\exp(-cy)$,

$$
 \left|Z_a(r)-s_a\frac{\log z}{\log r}\right|
 \le \frac{C s_a}{L\ell}
 \qquad\text{for every assignment }a\text{ and every real }z\le r\le N. \tag{1}
$$

In particular, $a$ may depend on the entire random outcome. At $r=N$ the conclusion becomes

$$
 \frac{Z_a(N)}{s_a}=\frac12+\frac{\ell-\log 3}{L}+O\left(\frac1{L\ell}\right).
$$

This resolves the first correction to $1/2$ uniformly in the initial assignment. The smaller error here comes with a weaker exceptional probability than the coarser bound in [the random-tail note](RandomTail687.md).

The proof builds on the random-sieve argument of [Banks, Ford and Tao, Lemmas 5.2–5.3](https://ford126.web.illinois.edu/wwwpapers/gaps-model.pdf#page=26). [Davis and Codex](https://itsdavis.com/solved-conjectures/docs/research-results/erdos-ruzsa-prime-covers/random-residues/) consider simultaneous choices under a bounded reciprocal budget. We use a weighted form of the large-sieve variance estimate and group the choices between $y$ and $z$ by size. No claim of priority is made.

## 1. Deterministic estimates

Throughout, implied constants are absolute. For a given assignment put $S=S_a$, $s=s_a$ and let $S_0$ consist of the survivors of just the classes $q\le y$. Write $s_0=|S_0|$. We use

$$
 s\gg N\ell/L^2,\qquad s\le s_0\ll s,\qquad s_0\ll N/L. \tag{2}
$$

The first estimate follows from [OpenAI's quantitative survivor theorem, Theorem 1.2](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/build/sections/introduction.tex#L131-L159). With this $z$, its interval length $M=\lfloor z^2/\log^2 z\rfloor$ is asymptotic to $4N/9$. Its bound on that prefix is $\gg M\log w/\log^2 z$ with $w=(\log z)/(\log\log z)^2$, so $\log w\sim\ell$.

In any interval of $m$ consecutive integers, avoiding one class for each prime below $m^{1/3}$ leaves $O(m/\log m)$ integers. This follows by translating the classes to zero using the Chinese remainder theorem and applying [Iwaniec, (1.3), with parameter 3](https://matwbn.icm.edu.pl/ksiazki/aa/aa19/aa1911.pdf#page=2) and Mertens' product estimate. The translated count of multiples of each $d$ differs from $m/d$ by at most one. This proves the last estimate of (2), since $y\ge N^{1/3}$. For every prime $y<q\le H$ and every residue $i$,

$$
 |S_0\cap(i\bmod q)|\ll \frac{N}{qL}. \tag{3}
$$

Indeed the progression has $m=N/q+O(1)$ consecutive indices with $\log m\asymp L$. Each prime through $y$ excludes one class of indices, and $m^{1/3}\le y$.

By [Rosser and Schoenfeld, Theorems 5 and 7](https://projecteuclid.org/journals/illinois-journal-of-mathematics/volume-6/issue-1/Approximate-formulas-for-some-functions-of-prime-numbers/10.1215/ijm/1255631807.pdf#page=7), we have

$$
 \sum_{y<q\le H}\frac1q\ll\frac{\ell}{L},\quad
 \sum_{R<q\le 2R}\frac1q\ll\frac1L\quad(y\le R\le z),\quad
 \prod_{v<p\le r}(1-1/p)=\frac{\log v}{\log r}+O(L^{-2})
 \quad(z\le v\le r\le N). \tag{4}
$$

Letters $p,q$ in sums and products denote primes. Summing (3) over $y<q\le z$ gives $s_0-s\ll N\ell/L^2$, completing (2). There are at most $\exp(O(t))$ assignments through any cutoff $t\ge2$, since their number is $\prod_{q\le t}q$ and Chebyshev's estimate bounds its logarithm.

## 2. Two estimates for weighted counts

For a fixed nonnegative weight $g$ on $[1,N]\cap\mathbb Z$ write

$$
 M(g)=\sum_n g(n),\quad Q(g)=\sum_n g(n)^2,\quad
 X_p(g)=\sum_{n\equiv b_p\bmod p}g(n).
$$

For a deterministic subset $J$ of the primes in $(z,H]$ let

$$
 R_J(g)=\sum_{p\in J}\big(X_p(g)-M(g)/p\big).
$$

We use the same symbols for a set and its indicator. The terms are independent and centered. For $F(\alpha)=\sum_n g(n)e^{2\pi i n\alpha}$, finite Fourier orthogonality yields

$$
 \operatorname{Var}X_p(g)=\frac1{p^2}\sum_{j=1}^{p-1}|F(j/p)|^2 .
$$

In any dyadic interval $(P,2P]$ with $P\ge z$ the frequencies have spacing at least $1/(4P^2)$ modulo one. [Montgomery and Vaughan, Theorem 1](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=1) bounds the sum of variances on that interval by $(N+4P^2)Q(g)/P^2$. There are $O(\ell)$ intervals, so

$$
 \sum_{p\in J}\operatorname{Var}X_p(g)\ll\ell Q(g). \tag{5}
$$

For independent centered real variables $W_j$ bounded **above** by $B>0$, let $V=\sum_j\mathbb E W_j^2$. Taylor's formula with integral remainder gives $e^v\le 1+v+v^2e^{tB}$ for every $v\le tB$ and $t>0$. Multiplying exponential moments and applying Markov's inequality gives

$$
 \Pr\left(\sum_j W_j\ge d\right)\le\exp(t^2e^{tB}V-td).
$$

In particular with $t=L/(4B)$, whenever $N^{1/4}LV/(Bd)=o(1)$ uniformly, the upper bound is

$$
 \exp(-Ld/(8B)) \tag{6}
$$

for all sufficiently large $N$. The one-sided hypothesis lets us use $B=M(g)/z$ or a larger positive bound to estimate $-R_J(g)$ even for weights with large individual values.

## 3. Counting hits with multiplicity

Write $d_0=N/L^3$. We show that with failure probability at most $\exp(-c y)$,

$$
 |R_J(S_a)|\ll d_0 \tag{7}
$$

simultaneously for all $a$ and all prefixes $J=\{p:z<p\le r\}$ with $z\le r\le H$. Every union over prefixes costs at most $N+1$ choices.

First, for a fixed $S_0$ and **any fixed** $J\subseteq(z,H]$, (3) bounds the centered variables in absolute value by $B_0=C_0N/(zL)$ for an absolute $C_0$. By (5), $V\ll N\ell/L$. The ratio in (6) for $d=d_0$ is $O(N^{-1/4}L^5\ell)=o(1)$. Hence

$$
 \Pr(|R_J(S_0)|>d_0)\le 2\exp(-c z/L). \tag{8}
$$

This estimate also holds for any fixed subset of $S_0$ in place of $S_0$. For $S_0$ itself the union over prefixes and the $\exp(O(y))$ choices through $y$ is affordable since $z/L\gg\sqrt N$.

Partition $(y,z]$ into bands $(R,\min(2R,z)]$ with $R=2^j y<z$, $j\ge0$. For each such band, let $D_R$ be the subset of $S_0$ first hit by an assigned prime in this band, in increasing order. For each prime $q$ in it put $T_{q,i}=S_0\cap(i\bmod q)$ and define a nonnegative weight

$$
 W_R=\sum_{q\text{ in band}}\mathbf 1_{T_{q,a_q}}-\mathbf 1_{D_R}.
$$

Then $S_0$ is the disjoint union of $S$ and the $D_R$. We have

$$
 M(D_R),M(W_R)\ll N/L^2,\qquad Q(D_R),Q(W_R)\ll N. \tag{9}
$$

The mass bounds follow from (3) and (4). For $Q(W_R)$ square the sum of indicators dominating it. The diagonal costs $O(N/L^2)$. Each pair of distinct classes intersects in at most $1+N/(qq')$ positions by the Chinese remainder theorem. The prime count in the band is $O(R/L)$ by (4), so the off-diagonal costs $O(R^2/L^2+N/L^2)=O(N)$.

For each $g=D_R,W_R$ control **only** $-R_J(g)$. Take

$$
 B_1=C_1N/(zL^2),\qquad d_R=A\,NR/(z L^3)
$$

with $C_1$ as permitted by (9) and $A\ge1$ a fixed constant. By (5) and (9), $V\ll N\ell$, so the ratio in (6) is $O(N^{1/4}L^8\ell/R)=o(1)$ even at $R=y$. The probability of $-R_J(g)>d_R$ is at most $\exp(-A R/(8C_1))$. Each weight is determined by the choices through $2R$. Choose $A$ large enough to absorb $\exp(O(R))$ such choices. Summing over the two weights, prefixes and bands gives failure at most $\exp(-c y)$.

For the other direction on $D_R$, fix $S_0,q,i$ and take $g=T_{q,i}$. Each $X_p(g)$ is bounded by $B_q=1+N/(qz)$ since $p>z\ge q$. Nonnegativity, (3) and (4) give

$$
 V\le B_q\sum_{p\in J}\mathbb E X_p(g)\ll B_qN\ell/(qL^2).
$$

Use the exponential estimate before (6) with $t=1/(B_q\ell^3)$ and $d_q=N/(qL^2\ell)$. Then $t e^{tB_q}V/d_q\ll1/\ell=o(1)$ and

$$
 td_q=\frac{N}{(q+N/z)L^2\ell^4}\gg\frac{\sqrt N}{L^3\ell^4}.
$$

This exceeds any fixed multiple of $y$ for sufficiently large $N$ because $L/\ell^4\to\infty$. Thus $R_J(T_{q,i})\le d_q$ uniformly except with probability $\exp(-c\sqrt N/(L^3\ell^4))$ after taking the union over $\exp(O(y))$ initial assignments and polynomially many $q,i,J$.

By linearity,

$$
 -d_R\le R_J(D_R)
 =\sum_{q\text{ in band}}R_J(T_{q,a_q})-R_J(W_R)
 \le\sum_{q\text{ in band}}d_q+d_R .
$$

Now $\sum_R R<2z$ and $\sum_{y<q\le z}d_q\ll N/L^3$ by (4). Subtracting the band contributions from $R_J(S_0)$ proves (7).

## 4. Removing multiple counts

For a set $A\subseteq S_0$ let $m(n)$ count the random hits on $n$ in the whole block $(z,H]$. The excess count

$$
 E(A)=\sum_{n\in A}(m(n)-1)_+
$$

bounds the excess in every prefix. It is at most $E(S_0)$. We prove that except with probability $\exp(-cy)$, simultaneously for all $S_0$,

$$
 E(S_0)\ll d_0+s_0\ell^2/L^2. \tag{10}
$$

Fix $S_0$. Independently of the random classes, color the primes of this block red or blue by independent fair coins. Let $m_1(n),m_2(n)$ be the red and blue hit counts and put

$$
 C_*=\sum_{n\in S_0}m_2(n)\mathbf 1_{m_1(n)>0}.
$$

For fixed random classes, $0\le C_*\le E(S_0)$. A point hit $m\ge1$ times contributes $m(1/2-2^{-m})\ge(m-1)/4$ in expectation over colors. Thus when $E(S_0)>0$, at least $1/8$ of the colorings have $C_*>E(S_0)/8$, by comparing the mean to the upper bound.

Conversely fix **any** coloring. Expose the red classes. By (8) applied just to the red primes and by (4), their hit set $T\subseteq S_0$ has size at most $O(s_0\ell/L)+d_0$ except with probability $2\exp(-cz/L)$. Conditional on the red choices, $C_*$ counts blue hits with multiplicity on $T$. Its mean is at most $O(s_0\ell^2/L^2+d_0\ell/L)$ on the indicated event. The blue primes are independent of $T$, so (8) for this fixed subset bounds the conditional probability of exceeding its mean by $d_0$ by $2\exp(-cz/L)$. This gives the claimed scale for $C_*$ uniformly in the coloring. Averaging over colors, the probability that $E(S_0)$ exceeds eight times this bound is at most eight times the failure probability for $C_*$. A union over the $\exp(O(y))$ choices of $S_0$ proves (10).

For $z\le r\le H$ put $\lambda_r=\sum_{z<p\le r}1/p$. From (7), (10) and (2),

$$
 Z_a(r)=s(1-\lambda_r)+O(d_0+s\ell^2/L^2).
$$

The difference between $1-\lambda_r$ and $\prod_{z<p\le r}(1-1/p)$ is at most $\lambda_r^2/2$ by the first two union bounds with inclusion–exclusion. By (4), $\lambda_r\ll\ell/L$. We have therefore proved uniformly

$$
 Z_a(r)=s\frac{\log z}{\log r}+O(d_0+s\ell^2/L^2). \tag{11}
$$

## 5. From $H$ to $N$

Condition on every choice in the first random block. For $H<r\le N$ the conditional mean is

$$
 Z_a(H)\prod_{H<p\le r}(1-1/p)
 =Z_a(H)\left(\frac{\log H}{\log r}+O(L^{-2})\right).
$$

For fixed $a,r$, changing one random class at $p>H$ changes the count by at most $2N/p$. The squared bounds sum to $O(N^2/H)$ by comparison with the sum over all integers greater than $H$. [McDiarmid's bounded differences inequality](https://www.cs.columbia.edu/~djhsu/coms4773-s24/lectures/mcdiarmid.pdf#page=1), applied in both directions, gives probability at most $2\exp(-c d_0^2 H/N^2)=2\exp(-c\sqrt N L^2)$ for a deviation exceeding $d_0$. This absorbs the full $\exp(O(z))$ assignments and at most $N+1$ prime prefixes. Between successive primes the count and product are constant, and (4) holds for every real endpoint. All conditional bounds are uniform, so substituting (11) at $H$ proves (11) through $N$.

Finally $d_0/s\ll1/(L\ell)$ by (2), and $\ell^2/L^2=o(1/(L\ell))$. Combining the exceptional probabilities and decreasing $c$ gives (1).

This paper argument bounds the fraction of random tails admitting exceptional behavior. It does not rule out a specifically constructed cover and does not determine the order of $Y(x)$ in [Erdős problem 687](https://www.erdosproblems.com/687). The companion [Lean file](TailAndLists687.lean) proves finite versions of the weighted large sieve, the one-sided exponential tail bound and a union bound over initial choices. The full asymptotic argument, including the analytic survivor input, the coloring step and the bound for the last block, is a paper proof.
