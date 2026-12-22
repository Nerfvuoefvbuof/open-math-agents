# Growth between failed orders

## An upper bound on the next increment

Use $b=0.34657359$ and $B=1.1336452002$. For $a_n=\log R_n$ we have $bn\le a_n\le Bn+O(1)$ eventually. Use the 253 distinct pairs $(A,E)$ extracted by the checker from the finite family in the supplied Lean files. They give
$$
  R(i,\ell)-1\le \exp(Ai+E\ell+O(1))
$$
for either assignment of the colors. The source is **iter_closed** applied to **ClosedFamily.uniform** and the two orientations in **Fits**. Each integer coordinate of a line is divided by $10^{11}$. The diagonal coefficient $B$ comes separately from **IterRamsey.uniform**.

The next argument refines the one-step estimate used to compare successive orders. Take an $n$-critical coloring on $P=R_n-1$ vertices. Put $r=R_{n-1}$. Write $J$ for the largest degree in either color, say the blue degree of $x$, and $Y$ for this blue neighborhood. Each vertex has fewer than $r$ red neighbors in $Y$, since a monochromatic $(n-1)$-clique among them extends by that vertex or by $x$. Counting red incidences at $Y$ gives
$$
 J\ge(P-1)/2,\qquad J(P-1-J)\le Pr.
$$
Take a maximum blue clique $X\subseteq Y$, $h=|X|<n$. Let $d_y$ count red neighbors of $y\in Y\setminus X$ in $X$. Then $\sum d_y\le hr$. Retain members of $X$ independently with probability $z\in(0,1)$ to form $T$. The vertices of $Y\setminus X$ all of whose red neighbors in $X$ belong to $T$ have no blue clique of size $|T|+1$, since it could replace $T$ in $X$. Taking expectations and using convexity gives
$$
 (J-h)z^{hr/(J-h)}\le\sum_{y\in Y\setminus X}z^{d_y}
 \le \exp(An+O(1))(1+(e^E-1)z)^h .
$$

Pass to any subsequence where $a_n/n\to s$, $J/P\to p$ and $r/J\to v$. These ratios are bounded. Taking logs and using $h\le n$ gives
$$
 s\le A+\log(1+(e^E-1)z)-v\log z.
$$
If $0<u<\min(1/2,1-e^{-E})$ and $v\le u$, take $z=u/((1-u)(e^E-1))$ to get
$$
 s\le F_{A,E}(u):=A-u\log u-(1-u)\log(1-u)+u\log(e^E-1).
$$
Consequently, when $F_{A,E}(u)<s$, we have $v>u$ and
$$
 \lim r/P=pv\ge\max\{p(1-p),pu\}\ge u(1-u),
$$
by splitting at $p=1-u$. This bounds the limiting increment $a_n-a_{n-1}$ by $-\log(u(1-u))$.

## A monotone function of the current rate

Use 2,048 equal subdivisions $b=x_0<\cdots<x_{2048}=B$. At every left endpoint the certificate supplies a pair and $u_i$ as above with $F_{A,E}(u_i)<x_i$. It supplies nonincreasing upper bounds $\lambda_i\ge-\log(u_i(1-u_i))$ with $\lambda_i>B$. Let $a(x)$ interpolate $a_n$ linearly, and write $s(x)=a(x)/x$. Wherever $x_i\le s(x)\le x_{i+1}$ on a linear segment, eventually
$$
 a'(x)\le\lambda_i+o(1)
$$
uniformly. Indeed $a_{n-1}/a_n$ need not be used to compare the rates. For $n-1<x<n$, monotonicity gives $s(x)\le a_n/(n-1)=a_n/n+O(1/n)$. The preceding subsequence argument now applies at the right endpoint. The grid is finite. Use the last interval if the rate exceeds $B$ by $O(1/x)$. In particular the increments are eventually bounded.

Define $g(b)=1$, with the following linear rule in a grid interval, extending the last line just past $B$.
$$
 g(s)=g(x_i)\frac{\lambda_i-s}{\lambda_i-x_i}.
$$
This positive decreasing function is concave. At a shared endpoint the right derivative is at most the left derivative since the $\lambda_i$ decrease. For $\tau(x)=xg(s(x))$ we have almost everywhere
$$
 \tau'(x)=\frac{g(x_i)}{\lambda_i-x_i}\big(\lambda_i-a'(x)\big)\ge-o(1).
$$
On any interval where the rate stays at a grid point the derivative is positive as well. Thus on intervals in $[1,K]$ the sum of all decreases of $\tau$ is $o(K)$. Since $\tau(x)$ is comparable with $x$ for large $x$, the corresponding sum for $\log\tau$ is $o(\log K)$. These statements follow by integrating the negative parts of the derivatives beyond a fixed large cutoff, then letting the cutoff increase.

## Counting the intervals forced by failures

Take $1/3\le\alpha\le1/2$. Count orders $k$ that fail for some allowed $j\le\alpha k+1$. Each such order supplies the interval $[\alpha(k-1),k]$. By (I), monotonicity and the elementary bound on one-step increments, the increase of $a$ on this interval is $O(\log k)$. This reasoning works for any fixed polynomial replacing the one in (I).

For all failures up to $K$ beyond a fixed initial cutoff, form the union of the intervals and consider any component $[u,v]$. In logarithmic coordinates each constituent has length at least $\log 2$. An inclusion-minimal finite subcover of this component has multiplicity at most two. Among any three intervals containing a common point, those reaching furthest left and right cover the third. Thus at most $2\log(v/u)/\log 2$ intervals suffice. The increase across the component is first $O((\log v)^2)$, giving $bv\le Bu+O((\log v)^2)$. Consequently $v/u\le B/b+o(1)$, and the increase is actually $O(\log v)$. Since every component has $v/u\ge2$, there are $O(\log K)$ components and the sum of their right endpoints is $O(K)$.

Put $p=s(u)$, $y=s(v)$ and $h=u/v$. In any subsequential limit of these triples as $v\to\infty$, we have $y=hp$, $b\le y,p\le B$ and $b/B\le h\le\alpha$. The following comparisons made at these limiting triples therefore have uniform $o(1)$ errors in normalized quantities, by compactness and continuity.

The unit cells $(k-1,k]$ in this component are disjoint and contained in $[u/\alpha,v]$. Their total length is at most $v(1-h/\alpha)$. For fixed $h$, concavity gives that $g(y)-h g(y/h)$ is nondecreasing in $y$, by subtracting its one-sided derivatives on each piece. Consequently
$$
 \tau(v)-\tau(u)\ge v\big(1-hg(b/h)-o(1)\big).
$$
With $P=b/h$, it suffices to verify
$$
 (P-b/\alpha)_+\le C(P-bg(P))\quad(2b\le P\le B).
$$
The left side is convex, the right side affine on each grid segment. Grid endpoints suffice, since for $b\le P\le2b$ the left side is zero. The checker uses upper bounds on $g$. Summing all charges, the negative variation estimate and $\tau(K)\le K$ give an upper ordinary density at most $C$.

For logarithmic density, $\log(k/(k-1))\ge1/k$, so the harmonic sum of these cells is at most $\log(\alpha/h)$. The ratio $g(y)/g(y/h)$ is nondecreasing in $y$ since $g$ is positive, decreasing and concave. This follows by differentiating its logarithm on the linear pieces. Hence
$$
 \log\tau(v)-\log\tau(u)\ge \log(P/b)-\log g(P)-o(1).
$$
For $X=\log(P/b)$ bound the ratio $(X-\log(1/\alpha))_+/(X-\log g(P))$ by using the right endpoint for $X$ and the left endpoint for $g$ on each grid piece. This is valid by monotonicity in both arguments. The negative variation estimate for $\log\tau$ gives the asserted bound after summing. In both calculations, the sum of the errors is negligible by the component bounds above, treating any bounded initial segment separately.

## Exact scalar checks

These are strict upper bounds on the two upper densities of failures. The checker verifies strict inequalities for finitely many constants, so there is a fixed positive margin before summing.

| $\alpha$ | Ordinary | Logarithmic |
|---:|---:|---:|
| $1/3$ | 0.09688 | 0.04479 |
| 0.40 | 0.27561 | 0.13919 |
| 0.45 | 0.37491 | 0.20018 |
| 0.49 | 0.43975 | 0.24517 |
| 0.50 | 0.45434 | 0.25614 |

Floating-point bisection suggests witnesses only. Acceptance uses rational arithmetic. After range reduction to $1\le x\le2$, the log bounds use $z=(x-1)/(x+1)$ through degree 37 with tail at most $2z^{39}/(39(1-z^2))$. The exponential estimates use the positive Taylor series through degree 32 and a geometric tail. The update for $g$ rounds in both directions. Interpolation at $B/2$ and $2b$ bounds the forbidden ratio from below. These checks concern scalar inequalities. The graph and asymptotic arguments in this appendix are paper proofs.
