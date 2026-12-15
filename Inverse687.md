# How far can two near-covers disagree?

Let $N$ be a sufficiently large integer, $\sqrt N\le z\le N^{3/5}$ real, $L=\log N$, $\beta=8/25$, $w=N^\beta$ and $D=1+\log(z/\sqrt N)$. We use this initial cutoff through (12) and switch to $N^{1/4}$ in (17). All logarithms are natural and the letters $p,q$ in sums denote primes. An assignment $A$ chooses one residue $A_p\bmod p$ at every prime $p\le z$. Let $F_A$ be the set of integers in $[1,N]$ avoiding every chosen class, and $U_A=|F_A|$. For two assignments define

$$
 \rho(A,B)=\sum_{\substack{p\le z\\A_p\ne B_p}}\frac1p,\qquad
 \rho_{<t}(A,B)=\sum_{\substack{p<t\\A_p\ne B_p}}\frac1p
 \quad(t\le z).
$$

**Theorem.** For each fixed $1/e<\alpha<1/2$, uniformly in $A,B$,

$$
 \rho(A,B)\ll_\alpha
 \rho_{<N^\alpha}(A,B)+\frac DL+\frac{(U_A+U_B)L}{N}. \tag{1}
$$

In particular, if the choices below $N^\alpha$ agree and both assignments cover all but $O(DN/L^2)$ positions, the reciprocal sum over their disagreements is $O_\alpha(D/L)$, with the constant also depending on the implied constant in the hypothesis.

The gap in (9) and the count in (17) below give further information even when the initial agreement extends only to $N^{1/4}$.

## Private positions

Let $P_p(A)$ be the integers in $[1,N]$ hit by $A_p$ and by no other class of $A$, and set $t_p=|P_p(A)|$. For $w\le p\le z$ put

$$
 \theta_p=\frac{\log p}{L},\qquad
 H_p=\frac{N}{pL}\left(\frac{2}{1-\theta_p}+\frac{c_0}{L}\right).
$$

For a sufficiently large absolute $c_0$ we have

$$
 0\le t_p\le H_p,\qquad
 \sum_{w\le p\le z}(H_p-t_p)\ll U_A+\frac{DN}{L^2}. \tag{2}
$$

This adapts [the short-list argument](ShortLists687.md) by moving the first cutoff to $N^{8/25}$. The two sieve parameters below are different, and the leading constants matter.

Set $\sigma_* = 2\log((1-\beta)/\beta)$. For arbitrary forbidden classes at all primes below the indicated cutoff, the linear sieve yields the following two bounds.

$$
 \begin{aligned}
 \#\{\text{survivors in }[1,N]\text{ below }N^\beta\}
 &\ge \sigma_*\frac N L-O(N/L^2),\\
 \#\{\text{survivors in an interval of length }M\text{ below }M^{1/3}\}
 &\le 2\frac M{\log M}+O(M/\log^2 M).
 \end{aligned} \tag{3}
$$

In both lines, “below” refers to the prime cutoff. Translate all forbidden classes to zero by the Chinese remainder theorem and use a positive translate. Every divisor count has error at most one. For the first line apply [Iwaniec, (1.4), p. 2](https://matwbn.icm.edu.pl/ksiazki/aa/aa19/aa1911.pdf#page=2) with $k=1$, $s=1/\beta=25/8$. The lower factor for $2\le s\le4$ is $2e^\gamma\log(s-1)/s$ up to an additive $O(1/L)$. For the second line use (1.3) at $s=3$, with upper factor $2e^\gamma/3+O(1/\log M)$. Multiplying by the corresponding prime products using [Rosser and Schoenfeld, Theorem 7](https://projecteuclid.org/journals/illinois-journal-of-mathematics/volume-6/issue-1/Approximate-formulas-for-some-functions-of-prime-numbers/10.1215/ijm/1255631807.pdf#page=7) gives (3).

Let $S$ be the survivors of $A$ below $w$. Let $C_p$ count the points of $S$ hit by $A_p$. The progression has $M=N/p+O(1)$ consecutive indices. Each prime below $w$ excludes one class of indices and $M^{1/3}\le w$ because $M\le N^{1-\beta}+1$ and $(1-\beta)/3<\beta$. Hence (3) gives $C_p\le H_p$ since $N/p\ge N^{2/5}$. By [Rosser and Schoenfeld, Theorem 5](https://projecteuclid.org/journals/illinois-journal-of-mathematics/volume-6/issue-1/Approximate-formulas-for-some-functions-of-prime-numbers/10.1215/ijm/1255631807.pdf#page=7),

$$
 \sum_{N^v<q\le N^u}\frac1q=\log(u/v)+O(1/L)
 \qquad(\beta\le v\le u\le3/5). \tag{4}
$$

Including the lower endpoint changes this by at most $1/w$. Put $c=(\log z)/L=1/2+(D-1)/L$. By partial summation against $2/(1-u)$, whose derivative is bounded on this interval,

$$
 \sum_{w\le p\le z}H_p
 =\frac NL\left(\int_\beta^c\frac{2\,du}{u(1-u)}+O(1/L)\right)
 =\sigma_*\frac NL+O(DN/L^2).
$$

For $n\in S$ let $m(n)$ count its hits under $A$ in $[w,z]$. The two sums on the left below are nonnegative and (3) bounds $|S|$ from below, so

$$
 \sum_{w\le p\le z}(H_p-C_p)+\sum_{n\in S}(m(n)-1)_+
 =\sum_{w\le p\le z}H_p-|S|+U_A
 \le U_A+O(DN/L^2).
$$

For $m\ge2$ we have $m\le2(m-1)$. Thus $\sum_p(C_p-t_p)$ over this band is at most twice the second sum, proving (2).

## The first disagreement with many private positions

Write

$$
 r=\rho_{<N^\alpha}(A,B),\qquad
 \Delta=D+\frac{(U_A+U_B)L^2}{N}+Lr,\qquad
 \eta=1-\log(1/\alpha)>0,\qquad \varepsilon=\eta/8.
$$

Call a prime $p\in[w,z]$ bad if

$$
 t_p<(1-\varepsilon)H_p
 \quad\text{or}\quad |P_p(A)\cap F_B|>\varepsilon H_p.
$$

The sets $P_p(A)$ are pairwise disjoint, so the second type uses at most $U_B$ positions in total. Since $H_p\ge2.9N/(pL)$, (2) gives

$$
 \sum_{p\ \mathrm{bad}}\frac1p\ll \frac{\Delta}{\varepsilon L}. \tag{5}
$$

Let $K\ge2$ be a sufficiently large constant depending only on $\alpha$, to be fixed below. If $K\Delta/L\ge1/2-\alpha$, the entire band $[N^\alpha,z]$ has reciprocal sum $O(1)=O_\alpha(\Delta/L)$ by (4), and $r\le\Delta/L$ handles the rest. Otherwise set

$$
 T=\sqrt N\,e^{-K\Delta}>N^\alpha.
$$

By (4) the reciprocal sum on $(T,z]$ is $O(K\Delta/L)$, since $(\log T)/L\ge\alpha$ and $D\le\Delta$.

Suppose some prime in $[N^\alpha,T]$ is not bad and has $A_p\ne B_p$. Take the least such $p$ and write $b=(\log p)/L$. At least $(1-2\varepsilon)H_p$ points of $P_p(A)$ are covered by $B$. None can be hit by $B_p$ or by a class unchanged between the assignments. Thus, with $I_{pq}=|P_p(A)\cap(B_q\bmod q)|$,

$$
 (1-2\varepsilon)H_p\le
 \sum_{\substack{q\le z,\ q\ne p\\ A_q\ne B_q}}I_{pq}. \tag{6}
$$

Overlaps on the right can only increase the bound.

For each such $q$ the two residues $A_p,B_q$ specify one progression modulo $pq$. It has $M=M_0+O(1)$ indices where

$$
 M_0=\frac{N}{pq}\ge \exp(K\Delta-(D-1))\ge \exp((K-1)\Delta).
$$

The indices counted by $I_{pq}$ avoid one class at every prime below $M^{1/3}\le w$ except possibly $q$, because the points are private for $A$ and the step $pq$ is invertible at all those other primes. If $q<M^{1/3}$, exclude a least occupied residue modulo $q$ among these indices. This retains at least $(1-1/q)I_{pq}\ge I_{pq}/2$ indices to which (3) applies. When $q\ge w$ no loss is needed. Consequently, with $h_q=2$ for $q<w$ and $h_q=1$ otherwise,

$$
 I_{pq}\le h_q\frac{2M_0}{\log M_0}\left(1+\frac{C}{\log M_0}\right)
$$

for an absolute $C$ and all sufficiently large $K$. The rounding error is absorbed here since $M_0\ge e^{K-1}$ and $|M-M_0|\le1$. Using $H_p\ge 2N/(pL(1-b))$ gives

$$
 \frac{I_{pq}}{H_p}
 \le (1+O(1/K))\,\frac{h_q}{q}\, f_b(\theta_q),
 \qquad f_b(u)=\frac{1-b}{1-b-u},\quad \theta_q=\frac{\log q}{L}. \tag{7}
$$

All changed $q<p$ either lie below $N^\alpha$ or are bad by minimality of $p$. For these $q$ the denominator in $f_b$ is at least $1-2b\ge2K\Delta/L$. By (5) and (7) their total contribution to (6), divided by $H_p$, is

$$
 \ll \frac{L}{K\Delta}\left(r+\frac{\Delta}{\varepsilon L}\right)
 \ll\frac1{K\varepsilon}. \tag{8}
$$

For $q>p$ enlarge the sum to all $p<q\le z$, where $h_q=1$. Throughout $b\le u\le c$,

$$
 1-b-u\ge 1-b-c\ge (K-1)\Delta/L>0.
$$

Apply (4) with lower exponent $b$. The function $f_b$ is positive and increasing, so partial summation gives

$$
 \sum_{p<q\le z}\frac{f_b(\theta_q)}q
 =\int_b^c \frac{1-b}{u(1-b-u)}\,du
   +O\left(\frac{f_b(c)+\int_b^c f_b'(u)\,du}{L}\right).
$$

The error is $O(1/(K\Delta))$. The integral through $1/2$ is exactly

$$
 \left[\log\frac{u}{1-b-u}\right]_{b}^{1/2}
 =\log(1/b).
$$

The extra interval $[1/2,c]$ has length at most $\Delta/L$ and integrand at most $2L/((K-1)\Delta)$. Its contribution is $O(1/K)$, including when $z>\sqrt N$. Hence by (7) the larger primes cost at most $\log(1/\alpha)+O(1/K)$ after division by $H_p$.

Combining this with (6) and (8) would imply

$$
 1-2\varepsilon\le \log(1/\alpha)+O(1/(K\varepsilon)).
$$

All constants in this last error are absolute. Take $K$ large enough that the error is at most $\eta/2$. This contradicts $2\varepsilon=\eta/4$. Thus every changed prime in $[N^\alpha,T]$ is bad. Adding (5), the band above $T$ and the initial contribution $r$ proves (1).

## A gap in the possible distances

There are absolute constants $\delta_0,C_*,C_g>0$ with the following property. Put

$$
 \delta=\rho_{<w}(A,B)+\frac DL+\frac{(U_A+U_B)L}{N}.
$$

If $\delta\le\delta_0$, then

$$
 \rho(A,B)\le C_*\delta
 \quad\text{or}\quad
 \rho(A,B)\ge\log(e/2)-C_g\sqrt\delta. \tag{9}
$$

The constants in this statement and in the remainder of the proof are independent of $N,z,A,B$.

Put $a_0=1/e$, $a_1=(a_0+1/2)/2$, $F=2/(1/2-a_1)$ and $\tau=1/(4F)$. Let $C_I\ge1$ be the constant in (1) for $\alpha=a_1$. Call a prime changed if $A_p\ne B_p$. Write $\mu$ for the reciprocal sum of changed primes in $[w,N^{a_1})$. Then

$$
 \rho(A,B)\le C_I(\delta+\mu). \tag{10}
$$

Define bad primes as above for any $0<\varepsilon\le1/8$. The proof of (5) gives a bound $C_B\delta/\varepsilon$ on their reciprocal sum, with $C_B\ge1$ absolute.

Assume first $\delta\le1/F$. For any changed prime $w\le p<N^{a_1}$ that is not bad, (6) holds without any minimality condition. Here $b=\theta_p\le a_1$ and $c\le1/2+\delta$, so $1-b-c\ge1/F$. For every $q\le z$ we have $N/(pq)\ge N^{1/F}$. The argument for (7) therefore gives a factor $1+O(1/L)$ multiplying $h_q f_b(\theta_q)/q$, with $f_b\le F$. The terms with $q<w$ cost $O(\delta)$ even with $h_q=2$. The reciprocal sum in $[w,z]$ is $O(1)$ by (4) and $1/L\le\delta$. Thus for an absolute $C_2\ge1$,

$$
 1-2\varepsilon\le
 \sum_{\substack{w\le q\le z,\ q\ne p\\q\ \mathrm{changed}}}
       \frac{f_b(\theta_q)}q+C_2\delta. \tag{11}
$$

Take $\delta_0$ at most

$$
 \min\left\{\frac1F,\frac1{64},\frac1{4C_2},
 \frac{\tau}{2C_I},\left(\frac{\tau}{4C_I C_B}\right)^2\right\}.
$$

If $\rho(A,B)\le\tau$, any such $p$ with $\varepsilon=1/8$ would give $3/4\le F\tau+C_2\delta\le1/2$. Hence every changed prime in $[w,N^{a_1})$ is bad at this tolerance, and (10) yields the first alternative with $C_*=C_I(1+8C_B)$.

Otherwise (10) gives $\mu\ge\tau/(2C_I)$. At tolerance $\varepsilon=\sqrt\delta$ the bad primes have reciprocal sum at most $\tau/(4C_I)$. Take the least changed prime $p$ in $[w,N^{a_1})$ that is not bad at this tolerance. The smaller primes in (11) cost at most $F C_B\sqrt\delta$. For the larger primes, summing over all $p<q\le z$ gives at most $\log(1/b)+O(\delta)$ by the same integral as above. Indeed the partial summation error is $O(F/L)$ and the segment from $1/2$ to $c$ costs at most $2F\delta$. Consequently $1-O(\sqrt\delta)\le\log(1/b)$, so $b\le a_0+O(\sqrt\delta)$.

For $u\in[\beta,c]$, the function $f_b(u)$ increases with $b$ and its derivative in $b$ is $u/(1-b-u)^2\le F^2$ for $b\le a_1$. Thus $f_b(u)\le f_{a_0}(u)+O(\sqrt\delta)$. Let $E$ be the changed primes in $[w,z]$ and $J$ all primes in $(N^{a_0},z]$. By (11),

$$
 1-O(\sqrt\delta)\le\sum_{q\in E}\frac{f_{a_0}(\theta_q)}q.
$$

Since $f_{a_0}$ increases in its argument, subtracting $f_{a_0}(a_0)$ makes the summands nonpositive off $J$ and nonnegative on $J$. Hence the last sum is at most

$$
 \sum_{q\in J}\frac{f_{a_0}(\theta_q)}q+
 f_{a_0}(a_0)\left(\rho(A,B)-\sum_{q\in J}\frac1q\right).
$$

By (4) the reciprocal sum of $J$ is $\log(e/2)+O(\delta)$. The weighted sum of $J$ is $\log(1/a_0)+O(\delta)=1+O(\delta)$ by the same partial summation. This proves the second alternative of (9) for an absolute $C_g$.

## Counting separated near-covers

Put $d=D/L+2UL/N$ where each assignment is allowed at most $U$ uncovered positions. For an absolute $d_0>0$, if $d\le d_0$ and $N$ is sufficiently large, then every family with $\rho(A,B)>C_*d$ for all distinct $A,B$ satisfies

$$
 \boxed{\displaystyle |\mathcal A|\le 10^4\prod_{p<N^{8/25}}p
          =\exp(O(N^{8/25})).} \tag{12}
$$

Only members sufficiently far apart are counted. We will show that fewer than $10^4$ such assignments can share any fixed initial assignment below $w=N^{8/25}$. The product estimate follows from Chebyshev's theorem.

### Agreement forced by a common initial assignment

Take a group of $m\ge1$ family members with identical choices below $w$. Their survivor set $S$ after these choices is common. Write $\sigma=|S|L/N$ and $C_p(i)=|\{n\in S:n\equiv i\bmod p\}|$. From (3), $|S|\le U_A+\sum H_p$, and the nonnegative capacity deficits in the proof of (2), we have uniformly

$$
 \sigma=\sigma_*+O(d),\qquad
 \sum_{w\le p\le z}\frac1p
 \left(\frac2{1-\theta_p}-\frac{pL C_p(A_p)}N\right)_+
 \ll d. \tag{13}
$$

Let $f=f_{a_0}$, where $a_0=1/e$. For distinct members, $\delta\le d$ and the distance exceeds $C_*\delta$. The proof of (9), before the last rearrangement, gives

$$
 \sum_{\substack{w\le p\le z\\ A_p\ne B_p}} \frac{f(\theta_p)}p
 \ge 1-O(\sqrt d).
$$

Partial summation using (4) gives total weight

$$
 \sum_{w\le p\le z}\frac{f(\theta_p)}p
 = \int_\beta^{1/2}\frac{f(u)}u\,du+O(d)
 = \log\left(\frac{1-a_0-\beta}{2\beta(1/2-a_0)}\right)+O(d).
$$

The function and its derivative are bounded on this interval and up to $3/5$. The displayed logarithm is less than $1.3061$.

Let $\pi_{p,i}$ denote the fraction of the group with residue $i$ at $p$. The weighted agreement of two independent uniform members, allowing equal members, is therefore

$$
 \mathcal P=\sum_{w\le p\le z}\frac{f(\theta_p)}p
                  \sum_{i\bmod p}\pi_{p,i}^2
 \le 0.3061+O(\sqrt d)+\frac2m. \tag{14}
$$

The diagonal term uses the bound 2 on the total weight when $d$ is small.

### Reserving Fourier frequencies for the common choices

Set $Q=\sqrt N/L$. For $w\le p\le Q$ put

$$
 \lambda_p=\log(Q/p)/L,\qquad V_{p,i}=\frac{pL C_p(i)}N-\sigma.
$$

We claim that

$$
 \sum_{w\le p\le Q}\frac{\lambda_p}p\sum_{i\bmod p} V_{p,i}^2
 \le (1+L^{-2})\sigma - (G_\beta-o(1))\sigma^2,\quad
 G_\beta=\frac12-\int_\beta^{1/2}\frac{1/2-u}{u}\,du
          =1-\beta-\tfrac12\log(1/(2\beta)). \tag{15}
$$

The negative term accounts for frequencies due to the small primes alone. Dropping it would weaken the count in (12).

Write $e(t)=\exp(2\pi i t)$ and $F_S(t)=\sum_{n\in S}e(nt)$. For every squarefree $k\le Q$ whose prime factors are below $w$, let $r_k$ be a simultaneous lift of their chosen residues. For every real $t$,

$$
 \sum_{b\bmod k}^{*} e(-br_k/k)F_S(t+b/k)=\mu_{\rm M}(k)F_S(t),
$$

where the star indicates units and $\mu_{\rm M}$ is the Möbius function. After interchanging sums, the inner sum for $n\in S$ factors by the Chinese remainder theorem into one factor $-1$ per prime divisor, since $n-r_k$ is coprime to $k$. For $k=1$ take $b=0$. Cauchy–Schwarz bounds the sum of the squared absolute values of these Fourier coefficients from below by $|F_S(t)|^2/\varphi(k)$.

Use two disjoint families of frequencies.

1. At $t=0$ use all such $k\le Q$. Their total contribution is at least $G_0 |S|^2$, where $G_0$ sums $1/\varphi(k)$ over these $k$.
2. For $w\le p\le Q$, take $t=a/p$, $1\le a<p$, and all squarefree $k\le Q/p$. Their prime factors are below $w$ since $Q/p\le N^{1/2-\beta}<w$. The reduced denominator $pk$ has exactly one prime factor at least $w$. It determines $p,k$, and the numerator modulo $p$ and $k$ determines $a,b$. These frequencies are distinct modulo one and disjoint from family 1.

All denominators are at most $Q$, so the spacing modulo one is at least $1/Q^2$. Let $G(v)=\sum_{k\le v,\ k\ {\rm squarefree}}1/\varphi(k)$. The [Montgomery–Vaughan large sieve, Theorem 1](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=1) gives

$$
 G_0 |S|^2+
 \sum_{w\le p\le Q}G(Q/p)\sum_{a=1}^{p-1}|F_S(a/p)|^2
 \le (N+Q^2)|S|. \tag{16}
$$

The sum of reciprocals of positive integers whose distinct prime factors have product $k$ is $1/\varphi(k)$, by geometric series. Grouping integers by this product gives $G(v)\ge\sum_{n\le v}1/n\ge\log v$. It also gives

$$
 \begin{aligned}
 G_0 &\ge \sum_{\substack{n\le Q\\p\mid n\Rightarrow p<w}}\frac1n\\
 &\ge \log Q-\sum_{w\le p\le Q}\frac{1+\log(Q/p)}p
 \ge (G_\beta-o(1))L .
 \end{aligned}
$$

Indeed we subtracted all multiples of the larger primes, and (4) with partial summation yields the integral in (15). Orthogonality gives $\sum_{a=1}^{p-1}|F_S(a/p)|^2=N^2\sum_i V_{p,i}^2/(pL^2)$. Substituting into (16) and multiplying by $L/N^2$ proves (15).

### Numerical separation

Since $1.5075<\sigma_*=2\log(17/8)<1.5076$ and $G_\beta>0.4568$, take $d_0$ small and $N$ large enough that $1.507\le\sigma\le1.508$ and (15) is at most $0.47$. This follows from the decreasing function $v-0.4568v^2$ on this interval and its value $<0.4696$ at $1.507$.

Cauchy–Schwarz with (14) and (15), followed by (13) averaged over the group, gives

$$
 \begin{aligned}
 \sqrt{0.47\mathcal P}
 &\ge \sum_{w\le p\le Q}\frac{\sqrt{f(\theta_p)\lambda_p}}p
                 \sum_i\pi_{p,i} V_{p,i}\\
 &\ge \sum_{w\le p\le Q}\frac{\sqrt{f(\theta_p)\lambda_p}}p
             \left(\frac2{1-\theta_p}-1.508\right)-O(d).
 \end{aligned}
$$

The last prime sum tends to

$$
 I=\int_{\beta}^{1/2}\sqrt{1/2-u}\,J(u)\,du,\qquad
 J(u)=\sqrt{f(u)}\left(\frac{0.492}{u}+\frac2{1-u}\right).
$$

Indeed, up to $\sqrt N$, replacing $\sqrt{\lambda_p}$ extended by zero by $\sqrt{1/2-\theta_p}$ costs $O(\sqrt{\log L/L})$ by (4). The resulting weight has bounded variation, so partial summation gives the integral.

Here is a lower bound without numerical quadrature. Each positive term of $J$ is log-convex by differentiating its logarithm twice. Thus $J$ is convex. Apply Jensen's inequality with weight $\sqrt{1/2-u}$ on each of $[0.32,0.41]$ and $[0.41,0.5]$. On $[a,b]$ the mass is $2((1/2-a)^{3/2}-(1/2-b)^{3/2})/3$ and the centroid is

$$
 \frac12-\frac35
 \frac{(1/2-a)^{5/2}-(1/2-b)^{5/2}}
      {(1/2-a)^{3/2}-(1/2-b)^{3/2}}.
$$

The first mass exceeds $0.0329$ with centroid between $0.36246$ and $0.36247$. The second mass is $0.018$ with centroid $0.446$. Using $a_0>0.36787$, the values of $J$ at these centroids exceed $6.88$ and $8.68$ respectively. Therefore

$$
 I>0.0329\cdot6.88+0.018\cdot8.68=0.382592.
$$

All decimal inequalities here can be checked using [the rational arithmetic certificate](CheckPacking687.py).

Decrease $d_0$ and increase the lower threshold on $N$ if needed. The lower bound for $\sqrt{0.47\mathcal P}$ then exceeds $0.381$, giving $\mathcal P>0.3088$. At the same time (14) is at most $0.307+2/m$. Thus $m<10^4$, as claimed.


## Lowering the cutoff to $N^{1/4}$

A refinement of (12) gives absolute constants $K,C',d'_0>0$ with the following property. For sufficiently large $N$, suppose every assignment has at most $U$ holes, $d=D/L+2UL/N\le d'_0$, and distinct members of the family have $\rho(A,B)>C'd$. Then

$$
 \boxed{\displaystyle
 |\mathcal A|\le K\prod_{p<N^{1/4}}p=\exp(O(N^{1/4})).} \tag{17}
$$

The argument does not give a practical value of $K$. Its additional ingredient is a constraint on several assignments at once. If many of them choose the same residue at one prime, then a different choice there forces the use of residues absent from the entire group at other primes.

### Estimates at the new cutoff

In this section repeat the previous setup with $\beta=1/4$, $w=N^\beta$. Equations (1)–(11) still hold with adjusted absolute constants. In (3) the lower sieve parameter is now 4. For a progression modulo $p\ge w$ we have $M\le N^{3/4}+1$, so $M^{1/3}$ may just exceed $w$. If there is a prime in $[w,M^{1/3})$, there is at most one. Imposing a least occupied forbidden class on the progression indices at that prime retains a fraction at least $1-1/w$. This costs a factor $1+O(1/w)$ in the upper bound, absorbed by $c_0/L$. For progressions modulo $pq$ used in (7) the extra factor $q\ge2$ gives $M^{1/3}<w$. Use $H_p\ge 2.6N/(pL)$ in (5). Take $C'$ to be the resulting $C_*$ in (9).

Equations (13), (15) and (16) remain valid for a group with common initial choices below $w$, with $\sigma_*=2\log 3$ and $G_\beta=3/4-\frac12\log 2$. Indeed $Q/p\le N^{1/4}/L<w$ still ensures disjointness of the frequency families. We have

$$
 2.197<\sigma_*<2.198,\qquad G_\beta>0.4034,\qquad
 2.197-0.4034(2.197)^2<0.250.
$$

As in (15), for sufficiently large $N$ and small $d$ this gives

$$
 \sigma\le 2.198,\qquad
 \mathcal E=\sum_{w\le p\le Q}\frac{\lambda_p}p\sum_{i\bmod p}V_{p,i}^2
 \le 0.250. \tag{18}
$$

### A growing family and its first disagreements

Suppose there is no uniform bound on the size of such a group with identical choices below $w$, even after restricting to sufficiently small $d$ and large $N$. We can take a sequence with $N\to\infty$, $d\to0$ and group size tending to infinity. Pass to subsets of sizes $m\to\infty$ with $m\le d^{-1/8}$. The errors $o(1)$ below are along this sequence and uniform over the selected members.

Set $\varepsilon=\sqrt d$. Discard every prime in $[w,z]$ that is bad at tolerance $\varepsilon$ for any ordered pair of these $m$ members, including identical pairs. By (2) and the argument of (5), the reciprocal sum discarded is $O(m^2 d/\varepsilon)=o(1)$. In particular, for each prime left, every used residue satisfies

$$
 V_{p,A_p}\ge \frac{2}{1-\theta_p}-2.198-O(\varepsilon).
 \tag{19}
$$

Here $C_p(A_p)\ge t_p(A)$ since the initial survivors $S$ are common. In $[w,N^{a_1})$ the lower bound in (19) is at least $0.4$ for large $N$, and $\lambda_p$ is bounded below by a positive constant.

Let $M=\lfloor(\log m)^{1/3}\rfloor$. Within $[w,N^{a_1})$ discard also every remaining prime where these members collectively use more than $M$ distinct residues. Its contribution to (18) is at least a fixed positive multiple of $M/p$. The additional discarded reciprocal sum is $O(1/M)=o(1)$.

For each distinct pair, take the least remaining prime $p$ where they differ in $[w,N^{a_1})$. Such a prime exists. Indeed $\rho>C'd$ implies $\rho>\tau$ by the small-distance case of (9), and (10) gives a fixed positive lower bound on the reciprocal sum of changes in this band. For $b=\theta_p$, (11) applies. Changes below $p$ are all discarded and cost $o(1)$ there because $f_b$ is bounded. Thus

$$
 \sum_{\substack{p<q\le z\\ A_q\ne B_q}}\frac{f_b(\theta_q)}q
 \ge 1-o(1),\qquad
 \sum_{p<q\le z}\frac{f_b(\theta_q)}q=\log(1/b)+o(1). \tag{20}
$$

The second equality follows by the integral following (8). Hence $1/4\le b\le1/e+o(1)<0.368$.

Color each pair by the unique integer $250\le j\le367$ with

$$
 l=j/1000\le b<v=(j+1)/1000.
$$

There is a subfamily of $M^2$ members with every pair of the same color. To see this, select a vertex, record the most frequent color of its edges to the others, and retain only its neighbors of that color. From at least $118^r$ vertices this retains at least $118^{r-1}$ by rounding up. We can do this $118M^2$ times since $118^{118M^2}\le m$ eventually. At least $M^2$ selected vertices have the same recorded color and all their mutual edges have that color. Pass to a subsequence with this color fixed.

In this subfamily, take the **least remaining prime $p$ where any members differ**. It is the first such disagreement for some pair, so $b=\theta_p\in[l,v)$. At most $M$ residues are used there. At least $M$ members, forming a group $\mathcal G$, share a residue $i$ there. Choose a member $B$ of the subfamily using a different residue. Every earlier disagreement between these members is at a discarded prime.

### Residues absent from the group

For each prime $q$ put $R_q=\{A_q:A\in\mathcal G\}$. The common set $S\cap(i\bmod p)$ has size at most $H_p$, and each $A\in\mathcal G$ has at least $(1-\varepsilon)H_p$ private positions there. At least $(1-(|\mathcal G|+1)\varepsilon)H_p=(1-o(1))H_p$ positions are private for **every** member of $\mathcal G$ and covered by $B$. Here the loss from $F_B$ on even one member's private set is at most $\varepsilon H_p$.

None of these positions is hit by $B_p$. If $q\ne p$ and $B_q\in R_q$, the position is private at $p$ for a member choosing that very class at $q$, so the class cannot hit it. Therefore only $q$ with $B_q\notin R_q$ can contribute. For $q<p$ such primes are discarded or below $w$, with no differences below $w$. Using (7) for any one member of $\mathcal G$ gives

$$
 \sum_{\substack{p<q\le z\\ B_q\notin R_q}}\frac{f_b(\theta_q)}q
 \ge 1-o(1).
$$

Subtract this on the full band in (20) before restricting to $\theta_q\in[v,1/2]$. Write $f=f_{1/4}$ in this section and $D_j=\log(1/l)-1>0$. Since $f\le f_b$ on this interval,

$$
 \sum_{\substack{v\le\theta_q\le1/2\\B_q\in R_q}}\frac{f(\theta_q)}q
 \le D_j+o(1). \tag{21}
$$

Let $\pi_{q,i}$ be the empirical residue fractions over $\mathcal G$. Equation (20) for distinct pairs in $\mathcal G$ bounds their agreement on this same interval by $D_j+o(1)$, as in (21). Averaging over two independent uniform members, with a diagonal contribution $O(1/M)$, gives

$$
 \mathcal P_v=\sum_{v\le\theta_q\le1/2}\frac{f(\theta_q)}q
                    \sum_i\pi_{q,i}^2
 \le D_j+o(1). \tag{22}
$$

### Two disjoint contributions to the energy

For $v\le\theta_q$ and $q\le Q$, split off two parts of $\mathcal E$ in (18). The first, $\mathcal E_{\mathcal G}$, uses residues in $R_q$. The second, $\mathcal E_B$, uses $B_q$ when $B_q\notin R_q$. Both parts omit discarded primes. They have disjoint indices, so $\mathcal E\ge\mathcal E_{\mathcal G}+\mathcal E_B$. Set

$$
 H(u)=\frac{2}{1-u}-2.198,\qquad e_0(u)=(1/2-u)H(u)^2,\qquad
 J_v=\int_v^{1/2}\sqrt{f(u)e_0(u)}\,\frac{du}{u},\quad
 T_v=\int_v^{1/2}e_0(u)\,\frac{du}{u}.
$$

By Cauchy–Schwarz as in (12), now summing over the restricted primes and using (19),

$$
 \sqrt{\mathcal E_{\mathcal G}\mathcal P_v}
 \ge \sum_q\frac{\sqrt{\lambda_q f(\theta_q)}}q
                  \sum_{i\in R_q}\pi_{q,i}V_{q,i}
 \ge J_v-o(1).
$$

Indeed the discarded primes cost $o(1)$ in the lower bound by their reciprocal sum, and partial summation gives the integral as before. Hence $\mathcal E_{\mathcal G}\ge J_v^2/D_j-o(1)$.

For the second part, (19) gives at least $e_0(\theta_q)/q$ per prime with $B_q\notin R_q$, up to a total $o(1)$ since $\lambda_q=1/2-\theta_q-(\log L)/L$. The sum of $e_0(\theta_q)/q$ on the restricted primes is $T_v+o(1)$ by (4). We have $e_0(u)/f(u)<0.065$ on $[1/4,1/2]$. Thus (21) bounds the loss from primes with $B_q\in R_q$, giving

$$
 \mathcal E\ge\frac{J_v^2}{D_j}+T_v-0.065D_j-o(1). \tag{23}
$$

For every one of the 118 possible colors, the expression before the error exceeds $0.260$. This contradicts (18). We conclude that there is an absolute bound on the size of the group for sufficiently small $d$ and large $N$. Multiplication by the number of initial assignments proves (17).

### Checking the numerical margin

The independent [rational arithmetic certificate](CheckPacking687.py) verifies the last inequalities in the function `check_bins`. For each consecutive grid interval $[a,b]$ of width $10^{-4}$ in $[1/4,1/2]$ it checks

$$
 (1/2-a)H(b)^2/f(a)<0.065.
$$

This bounds $e_0(u)/f(u)$ on the entire interval. For the integrands of $J_v,T_v$ it uses the lower bounds

$$
 \sqrt{(1/2-b)f(a)}\,H(a)/b,\qquad (1/2-b)H(a)^2/b,
$$

respectively. These follow by bounding each positive factor separately. Every $v$ is a grid point. The script rounds square roots and summands down using integer arithmetic. It bounds $\log x$ for $x\ge1$ from above by the first 60 terms of $2\sum_{r\ge0}z^{2r+1}/(2r+1)$ for $z=(x-1)/(x+1)$, plus the geometric remainder bound $2z^{121}/(121(1-z^2))$. An upper bound on $D_j$ lowers both terms involving it in (23). The comparisons use rational numbers throughout.

### A list of whole assignments

For each fixed assignment below $N^{1/4}$ take a maximal family of extensions with at most $U$ holes and pairwise distances greater than $C'd$. There are at most $K$ by the proof of (17), and every other such extension lies within distance $C'd$ of a member by maximality. For the cutoff $N^{8/25}$ the same conclusion holds with $10^4$ and $C_*d$ from (12). These are existence statements. Finding the representatives efficiently, and controlling the number of assignments within one such neighborhood, remain open in this approach.

## Scope

The comparison in (1), the gap in (9), and the packing bounds (12) and (17) are paper arguments. The companion [Lean file](TailAndLists687.lean) verifies finite incidence inequalities including the private-point comparison in (6) and the group comparison behind (21) (theorem `Rarity.group_disagreement_bound`), as well as a version of the amplified large sieve with a weaker constant. Inequality (16) here uses the sharp classical large sieve, including the extra family of frequencies. The asymptotic implications and packing bounds are not kernel-verified.

The estimate applies only to assignments separated in reciprocal distance. It does not count arbitrarily small modifications of one assignment. These are necessary conditions on near-covers. They leave open their existence at a given scale and do not settle [Erdős problem 687](https://www.erdosproblems.com/687). Related work includes [the missing-prime estimate of Davis and Codex](https://itsdavis.com/solved-conjectures/results/erdos-ruzsa-prime-covers/missing-primes/) and [the short-list construction in the December Jacobsthal manuscript, §4](https://github.com/xiao-qiu-qiu/jacobsthal-superlogarithmic-lean/blob/48cf4ece9f334a68ddf817efcdada2e2bf14b989/paper/effective_h2_paper.tex#L353-L514). No claim of priority is intended.
