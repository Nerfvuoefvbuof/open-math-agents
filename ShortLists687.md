# Short lists of residue classes in interval covers

Fix a sufficiently large integer $N$ and a real cutoff $\sqrt N\le z\le N^{3/5}$. All logarithms are natural. Write

$$
 L=\log N,\qquad w=N^{1/3},\qquad D=1+\log(z/\sqrt N).
$$

Choose one residue $a_q\bmod q$ for each prime $q<w$. Let $S$ consist of the integers in $[1,N]$ avoiding all these classes. For every prime $w\le p\le z$ put

$$
 C_p(r)=\#\{n\in S\mid n\equiv r\bmod p\},\qquad
 \mathcal L_p=\{r\bmod p\mid C_p(r)\ge 5N/(2pL)\}.
$$

The lists depend only on the choices below $w$.

**Proposition.** The lists satisfy

$$
 \sum_{w\le p\le\sqrt N}
 \left(1+\log\frac{\sqrt N}{p}\right)\frac{|\mathcal L_p|}{p}\ll L. \tag{1}
$$

For any extension of the assignment to primes through $z$, let $U$ count the uncovered positions. Let $t_p$ count the positions hit by $p$ and by no other chosen prime. Then

$$
 \sum_{\substack{w\le p\le z\\t_p<5N/(2pL)}}\frac1p
 \ll \frac{D}{L}+\frac{UL}{N}. \tag{2}
$$

All implicit constants are absolute. In particular, (2) bounds the reciprocal sum over primes with $a_p\notin\mathcal L_p$.

For $0<\delta<1/6$ and an integer $B\ge1$, discard every list longer than $B$. In the band $w\le p\le N^{1/2-\delta}$ the primes with a discarded list or an unlisted choice have total reciprocal sum

$$
 \ll \frac1{\delta B}+\frac{D}{L}+\frac{UL}{N}. \tag{3}
$$

Indeed the weight in (1) is at least $\delta L$ there. The remaining band $N^{1/2-\delta}<p\le z$ has reciprocal sum $O(\delta+D/L)$ by the prime reciprocal estimate used below. Taking $\delta=1/(7\sqrt B)$ gives

$$
 \sum_{\substack{w\le p\le z\\ |\mathcal L_p|>B\ \mathrm{or}\ a_p\notin\mathcal L_p}}\frac1p
 \ll B^{-1/2}+\frac{D}{L}+\frac{UL}{N}.
$$

In a complete cover through $z=N^{1/2+o(1)}$, any fixed positive tolerance for this exceptional sum can therefore be met with a list length bound independent of $N$. The exception concerns the sum of reciprocals and can include many primes.

## The initial sieve and private positions

For an interval of $M$ consecutive integers, let $R(M)$ be the number left by any one class per prime below $M^{1/3}$. Uniformly in the choices,

$$
 (2\log 2)\frac M{\log M}-O\left(\frac M{\log^2 M}\right)
 \le R(M)\le
 2\frac M{\log M}+O\left(\frac M{\log^2 M}\right). \tag{4}
$$

To see this, translate by the Chinese remainder theorem so the classes become zero and the interval is positive. The count of multiples of each integer $d\ge1$ differs from $M/d$ by at most one. Apply [Iwaniec, *On the error term in the linear sieve*, pp. 1–2, (1.3)–(1.4)](https://matwbn.icm.edu.pl/ksiazki/aa/aa19/aa1911.pdf) with $k=1$, $y=M$ and $s=3$. His lower and upper factors are $2e^\gamma\log 2/3$ and $2e^\gamma/3$, each with an additive $O(1/\log M)$ error. The product over primes below $M^{1/3}$ is $3e^{-\gamma}/\log M+O(1/\log^2 M)$ by [Rosser and Schoenfeld, Theorem 7](https://projecteuclid.org/journals/illinois-journal-of-mathematics/volume-6/issue-1/Approximate-formulas-for-some-functions-of-prime-numbers/10.1215/ijm/1255631807.pdf#page=7). Excluding a possible prime at the endpoint changes the product by a relative $O(M^{-1/3})$. This gives (4), including the lower error at the scale needed below.

For any $w\le p\le z$ and any $r$, the progression $n\equiv r\bmod p$ has $M=N/p+O(1)$ terms in $[1,N]$. On its consecutive indices each prime $q<w$ excludes one class since $q\ne p$. As $M^{1/3}\le w$, the upper estimate in (4) applies after ignoring the extra exclusions. Uniformly, $N/p\ge N^{2/5}$, so rounding $M$ changes the main term by $O(1/L)$. With $\theta_p=(\log p)/L$ this proves

$$
 C_p(r)\le H_p=\frac{N}{pL}\left(\frac{2}{1-\theta_p}+\frac{c_0}{L}\right) \tag{5}
$$

for an absolute $c_0>0$.

By [Rosser and Schoenfeld, Theorem 5](https://projecteuclid.org/journals/illinois-journal-of-mathematics/volume-6/issue-1/Approximate-formulas-for-some-functions-of-prime-numbers/10.1215/ijm/1255631807.pdf#page=7), uniformly for $1/3\le u\le3/5$,

$$
 \sum_{w\le p\le N^u}\frac1p=\log(3u)+O(1/L).
$$

The possible left endpoint contributes at most $1/w$. Partial summation against $2/(1-u)$, which has bounded derivative here, gives

$$
 \sum_{w\le p\le z}H_p
 =\frac NL\left(\int_{1/3}^{(\log z)/L}\frac{2\,du}{u(1-u)}+O(1/L)\right)
 =(2\log 2)\frac NL+O(DN/L^2).
$$

The integral through $1/2$ equals $2\log 2$, and the remaining integration interval has length $(D-1)/L$.

Write $m(n)$ for the number of assigned primes in $[w,z]$ hitting $n\in S$. Summing (5) and using (4) at $M=N$ yields

$$
 \sum_{w\le p\le z}(H_p-C_p(a_p))
 +\sum_{n\in S}(m(n)-1)_+
 =\sum_{w\le p\le z}H_p-|S|+U
 \le U+O(DN/L^2). \tag{6}
$$

Both sums on the left are nonnegative. A point hit $m\ge2$ times contributes $m\le2(m-1)$ incidences to the difference between raw and private counts. Thus

$$
 \sum_{w\le p\le z}(H_p-t_p)\le 2U+O(DN/L^2).
$$

Since $H_p\ge3N/(pL)$, each prime in (2) contributes at least $N/(2pL)$ to the left side. This proves (2).

## A finite large sieve inequality for the lists

Here only $N\ge2$ and the definition of $S$ are needed. Put $s=|S|$ and

$$
 G(y)=\sum_{\substack{d\le y\\ d\ {\rm squarefree}}}\frac1{\varphi(d)}.
$$

For any real $T>s$,

$$
 \sum_{w\le p\le\sqrt N}
 \frac{G(\sqrt N/p)}p\,\#\{r\bmod p\mid C_p(r)\ge T/p\}
 \le \frac{2Ns}{(T-s)^2}. \tag{7}
$$

Write $e(t)=\exp(2\pi i t)$ and $F(t)=\sum_{n\in S}e(nt)$. For each prime $w\le p\le\sqrt N$ and squarefree $d\le\sqrt N/p$, every prime dividing $d$ is at most $N^{1/6}<w$. Take $r_d$ lifting the small assigned classes at these primes. Then $(n-r_d,d)=1$ for every $n\in S$. For $1\le a<p$,

$$
 \sum_{b\bmod d}^{*} e(-br_d/d)F(a/p+b/d)=\mu(d)F(a/p),
$$

where the star restricts to units. Indeed, after interchanging sums the inner sum over $b$ factors by the Chinese remainder theorem into one sum of $-1$ at each prime divisor of $d$. For $d=1$ take the single term $b=0$. By Cauchy–Schwarz the sum over these $b$ of $|F(a/p+b/d)|^2$ is at least $|F(a/p)|^2/\varphi(d)$.

The fractions used are distinct modulo one. Each has reduced denominator $pd$ with $p$ its unique prime factor at least $w$, and its numerator modulo $p$ and modulo $d$ recovers $a$ and $b$. The denominators are at most $\sqrt N$, so the spacing modulo one is at least $1/N$. [Montgomery and Vaughan, *The large sieve*, Theorem 1, (1.4)](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=1), applied to the indicator of $S$ on $[1,N]$, therefore gives

$$
 \sum_{w\le p\le\sqrt N}G(\sqrt N/p)
 \sum_{a=1}^{p-1}|F(a/p)|^2\le 2Ns.
$$

Fourier orthogonality makes the inner sum $p\sum_{r\bmod p}(C_p(r)-s/p)^2$. Each class counted in (7) contributes at least $(T-s)^2/p$ before the factor $G$. This proves (7).

For squarefree $d$, the sum of $1/n$ over all positive integers whose distinct prime factors multiply to $d$ is $1/\varphi(d)$ by geometric series. Hence $G(y)\ge\sum_{n\le y}1/n\ge (1+\log y)/2$ for $y\ge1$. Take $T=5N/(2L)$. By (4), $s\le (2+O(1/L))N/L$, so $T-s\gg N/L$ for sufficiently large $N$. Inserting this in (7) proves (1).

## Scope

This note is a paper proof. It has not been verified in Lean. The proposition gives necessary conditions on assignments that cover all or almost all of an interval. It leaves open whether assignments meeting those conditions exist at a given scale and does not determine the order of $Y(x)$ in [Erdős problem 687](https://www.erdosproblems.com/687). The argument uses classical sieve inequalities. Related work includes [the missing-prime estimate of Cinna Davis and Codex](https://itsdavis.com/solved-conjectures/results/erdos-ruzsa-prime-covers/missing-primes/) and [the short-list construction in the December Jacobsthal manuscript, section 4](https://github.com/xiao-qiu-qiu/jacobsthal-superlogarithmic-lean/blob/48cf4ece9f334a68ddf817efcdada2e2bf14b989/paper/effective_h2_paper.tex#L353-L514). No priority claim is made.
