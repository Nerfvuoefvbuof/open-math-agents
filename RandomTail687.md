# Can arbitrary small primes repair random choices at larger primes?

**Answer.** For a long interval, with high probability they cannot. Even if the small-prime classes are chosen after all the random ones are known, the effect of the larger primes is close to multiplying every possible initial survivor count by the same factor. The argument below also gives a lower bound on how many random classes would need to be changed to obtain a cover.

This is a result about random assignments with an adversarial initial segment. The [Erdős 687(i) question](https://lefttosolve.com/p/Erdos687.erdos_687.parts.i) concerns the best possible assignment. An exceptionally rare assignment can still exist.

## Statement

Let $N$ be a sufficiently large integer. Set

$$
L=\log N,\qquad \ell=\log L,\qquad z=\sqrt N\,L/3.
$$

For every prime $z<p\le N$, choose a class $b_p\bmod p$ independently and uniformly. For any assignment $a$ at the primes up to $z$, let $S_a$ be the subset of $[1,N]$ it misses and let $s_a=|S_a|$. For $z\le r\le N$, let $Z_a(r)$ count the members of $S_a$ that also avoid the random classes for $z<p\le r$.

**Simultaneous concentration.** There are absolute constants $c,C>0$ such that, for $C/\ell\le u\le 1/4$, with probability at least $1-\exp(-cu z\ell)$,

$$
\boxed{\displaystyle
\left|Z_a(r)-s_a\frac{\log z}{\log r}\right|\le u s_a
\quad\text{for every }a\text{ and every }r\in[z,N].}
\tag{1}
$$

At $r=N$, the fraction is $1/2+O(\ell/L)$. In particular, it is possible to take $u=C/\ell$ and get a simultaneous relative error tending to zero. With $u=1/4$, the exceptional probability is at most $\exp(-c'\sqrt N\log N\log\log N)$.

The proof adapts the ideas of [Banks, Ford and Tao, Lemmas 5.2–5.3](https://ford126.web.illinois.edu/wwwpapers/gaps-model.pdf#page=26). [Davis’s related random-residue result](https://itsdavis.com/solved-conjectures/docs/research-results/erdos-ruzsa-prime-covers/random-residues/) treats bounded reciprocal cost for small primes. Here the initial assignment may use every prime through $z$. No claim of priority is intended.

## Proof

### 1. Uniform inputs

For every assignment we have

$$
s_a\ge c_0 N\ell/L^2. \tag{2}
$$

This uses the [quantitative survivor theorem in OpenAI’s Jacobsthal paper](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/build/sections/introduction.tex#L131-L159). Its interval length $M=\lfloor z^2/(\log z)^2\rfloor$ is asymptotic to $4N/9$. Apply it to the prefix $[1,M]$. Its lower bound is of order $M\log w/(\log z)^2$, where $w=\log z/(\log\log z)^2$. Since $\log w\sim \ell$, we obtain (2). This imported estimate is essential to the simultaneous conclusion at this cutoff.

Write $H=\sqrt N\,L^6$. For any $p>z$ and any class $i\bmod p$, we have

$$
C_p(i)=|\{n\in S_a:n\equiv i\bmod p\}|\le B,
\qquad B=C_0 N/(zL). \tag{3}
$$

For $p\le H$, the class in $[1,N]$ has $m=N/p+O(1)$ consecutive indices. Since $p>z$, each prime $q\le z$ excludes one index class. In particular $m^{1/3}\le z$. [Iwaniec’s upper linear sieve, (1.3) at parameter 3](https://matwbn.icm.edu.pl/ksiazki/aa/aa19/aa1911.pdf#page=2), gives $O(m/\log m)=O(N/(pL))$ because $\log m\asymp L$. A weaker bound of this order also follows from the elementary squarefree argument in the companion Lean file. For $p>H$, even $N/p+1$ is smaller than $B$ for large $N$.

### 2. Controlling the first random block

Fix $a$ for now, and write $S=S_a$, $s=s_a$. For $z<p\le H$ put $X_p=C_p(b_p)$. The $X_p$ are independent. Write $V=\sum_p\operatorname{Var}(X_p)$ over this block. The [prime reciprocal estimate, Rosser and Schoenfeld, Theorem 5](https://projecteuclid.org/journals/illinois-journal-of-mathematics/volume-6/issue-1/Approximate-formulas-for-some-functions-of-prime-numbers/10.1215/ijm/1255631807.pdf#page=7) gives

$$
\sum_p\mathbb E X_p=s\sum_{z<p\le H}\frac1p=O(s\ell/L).
$$

To estimate the variance, put $F(\alpha)=\sum_{n\in S}e^{2\pi i n\alpha}$. Finite Fourier orthogonality gives

$$
\operatorname{Var}(X_p)
=\frac1p\sum_{i\bmod p}(C_p(i)-s/p)^2
=\frac1{p^2}\sum_{j=1}^{p-1}|F(j/p)|^2.
$$

For $P<p\le2P$, all the reduced fractions here are separated modulo one by at least $1/(4P^2)$. The [Montgomery–Vaughan large sieve, Theorem 1](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=1) bounds the variance sum on that block by $(N+4P^2)s/P^2=O(s)$ for $P\ge z$. There are $O(\ell)$ such dyadic blocks. Thus $V\ll s\ell$.

For a centered variable $W$ with $|W|\le B$, $t\ge0$, the elementary inequality $e^v\le 1+v+v^2e^{|v|}$ yields

$$
\mathbb E e^{tW}\le\exp(t^2 e^{tB}\mathbb E W^2).
$$

Apply this to $W=X_p-\mathbb E X_p$ and multiply. By the exponential Markov inequality,

$$
\Pr\left(\sum_p W_p\ge d\right)\le
\exp\left(t^2 e^{tB}V-td\right).
$$

Here $W_p=X_p-\mathbb E X_p$. Take $t=L/(4B)$ and $d=us/8$. The positive term divided by $td$ is $O(LN^{1/4}\ell/(Bu))=o(1)$ uniformly in the stated range of $u$. The expectation sum is at most $us/8$ for large $N$. Therefore

$$
\Pr\left(\sum_{z<p\le H} X_p>us/4\right)
\le \exp(-c_1us L/B)
\le \exp(-c_2u z\ell), \tag{4}
$$

by (2)–(3). Counting all hits overcounts the number removed whenever several primes hit a position. Outside the exceptional event in (4), every prefix of this block leaves at least $(1-u/4)s$ survivors.

### 3. The remaining primes

Condition on the first random block and put $T=Z_a(H)$. For $H<r\le N$,

$$
\mathbb E[Z_a(r)\mid\text{first block}]
=T\prod_{H<p\le r}(1-1/p)
=T\left(\frac{\log H}{\log r}+O(1/L)\right)
$$

by [Mertens’ product estimate, Rosser and Schoenfeld, Theorem 7](https://projecteuclid.org/journals/illinois-journal-of-mathematics/volume-6/issue-1/Approximate-formulas-for-some-functions-of-prime-numbers/10.1215/ijm/1255631807.pdf#page=7).

Changing one class $b_p$ changes the count by at most $\lceil N/p\rceil\le2N/p$. The sum of squared bounds is $O(N^2/H)$. The [bounded differences inequality](https://www.cs.columbia.edu/~djhsu/coms4773-s24/lectures/mcdiarmid.pdf#page=1) bounds the conditional probability of a deviation exceeding $us/4$ by

$$
2\exp(-c_3u^2s^2H/N^2)\le
2\exp(-c_4u^2\ell^2\sqrt N\,L^2).
$$

Take the union bound over the deterministic list of prime endpoints in $(H,N]$ and the empty prefix. There are at most $N+1$ of them. Between successive endpoints the product and the count are constant, and the uniform Mertens estimate holds throughout. The displayed estimate is uniform in the first block. Since $u\ell\ge C$, the exponent dominates $u z\ell$ as $N\to\infty$. Replacing $T$ by $s$ costs at most $us/4$ outside (4). Replacing $\log H$ by $\log z$ costs $O(s\ell/L)=o(us)$. For $r\le H$, use the prefix bounds from step 2 and $1-\log z/\log r=O(\ell/L)$.

Finally there are $\prod_{p\le z}p\le 4^{\lfloor z\rfloor}$ possible choices of $a$. Taking $C$ sufficiently large in $u\ge C/\ell$ lets the remaining exponential decay absorb this last union bound. This proves (1).

## Consequences for complete covers

With $u=1/4$, at least $c_5 N\ell/L^2$ positions remain for every small-prime assignment on the event in (1). Each alteration to a larger prime's class can remove at most $B$ of these positions by (3). Thus, with the same probability, **any full cover requires changing at least $c_6\sqrt N\log\log N$ of the random larger-prime choices**, even allowing all the smaller primes to be reassigned for free.

For a cutoff $z\le x\le N$, the fraction of assignments on $z<p\le x$ that can be completed by any assignment below or at $z$ is at most $\exp(-c_7 z\ell)$. This follows by projecting the random experiment to that prefix. In particular, a single successful assignment requires $\prod_{z<p\le x}p\ge\exp(c_7z\ell)$, and the product is at most $4^{\lfloor x\rfloor}$, so $x\gg z\ell$. When $x<z$, (2) already rules out a cover. For $N=Y(x)\ge x$, this recovers the upper scale

$$
Y(x)\ll x^2/((\log x)^2(\log\log x)^2).
$$

The case $Y(x)<x$ is immediate. This last estimate is weaker than the [later superlogarithmic upper bound](https://github.com/xiao-qiu-qiu/jacobsthal-superlogarithmic-lean). The additional information here concerns the rarity and stability of successful assignments.

## Verification boundary

This is a paper proof. The companion [Lean file](Survivors687.lean) proves the finite exponential-moment inequality, the bound for one survivor set and its union over a family, using exact counts over a Chinese-remainder period. The analytic large sieve, imported quantitative survivor estimate, asymptotic parameter choices and bounded-differences argument in this note have not been combined in Lean.
