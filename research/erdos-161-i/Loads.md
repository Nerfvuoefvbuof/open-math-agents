# Why red load alone cannot settle the local tests

The [assignment criterion](Doubles.md#2-a-sufficient-condition-that-forces-a-blue-t-clique) is sufficient for a blue $t$-clique. **The fourteen local counts do not imply it.** This holds even if each red triple may be assigned to any of its three pairs, and even for the optimized integral cost. Section 2 gives the simplest obstruction. Sections 3–5 show how close one must get to a blue clique before passing to an induced subset can help in another example.

Both examples have blue $t$-cliques. Neither contradicts the [local Ramsey assertion](Cover.md#1-statements-and-quantifiers). A [different sufficient condition](Spread.md) uses overlap of the lists.

## 1. A lower bound independent of the assignment

In a set of $N$ vertices write $s=N/(t-1)\ge2$. The criterion asks for total cost strictly less than $N(s-1)/2$. Both costs in [Doubles](Doubles.md#3-deciding-when-a-second-endpoint-can-stay) satisfy
$$
B_s(w)\ge \min(1,w/s),\qquad C_s(w,\tau)\ge\min(1,w/s)
\quad(0\le\tau\le1).
\tag{1}
$$

For $B_s$ use $z^3/6\le z$ for $0\le z\le1$ in its first term. The second term is at least $w/s$.

For the integral cost, reversing the order of integration for the completion term as in [the cost proof](Doubles.md#4-bounding-the-costs) gives the exact identity
$$
1-C_s(w,\tau)=s^2\int_0^\tau (1-x)^{s-1}
\left(\log(1+x(1-x)^{w-1})-\frac ws \frac{x}{1+x}\right)dx .
$$
When $w\ge s$, the logarithm is at most $x(1-x)^{w-1}\le x/(1+x)$, proving the result. For fixed $\tau$ extend the cost to real $w\ge0$. It is concave in $w$ since the logarithm of $1-x+x(1-x)^w$ is convex in $w$ and the completion cost is linear. Indeed that logarithm is the logarithm of a sum of two exponentials of affine functions, with nonnegative second derivative. The cost at $w=0$ is nonnegative. Interpolating between $0$ and $s$ proves (1) throughout. Endpoints in the integrals can be ignored.

**Fractional packing.** Give each red triple a weight in $[0,1/s]$ so that the sum of the weights on triples incident to any one pair is at most one. For any assignment a pair receiving $w$ triples then receives weight at most $\min(1,w/s)$. Adding (1) over pairs shows that the total weight is a lower bound on either cost. In particular the constant weight $1/N$ works, so a set passing the test has fewer than $N^2(s-1)/2$ red triples.

## 2. Almost all vertices can complete every covering edge in red

Fix $K>1$ and take $t$ large. Set $b=\lceil t/K\rceil$ and take $b$ equal classes of size $m$ with $n=bm\ge 2^{t^2}$. The graph $G$ of within-class pairs has density $(m-1)/(n-1)<1/b\le K/t$. Make a triple red exactly when it meets **exactly two** classes. All other triples are blue.

For any $v$-set with class sizes $a_i$, its number of red triples is
$$
\sum_i\binom{a_i}2(v-a_i)
\le \frac v2\left\lfloor\frac{(v-1)^2}{4}\right\rfloor .
$$
This leaves at least $L(v)=\max(0,39v-582,78v-1456)$ blue triples for $15\le v\le28$ except possibly $v=27$. There the product $(a_i-1)(27-a_i)$ is at most $168$ for positive $a_i\ne14$ and is $169$ at $14$. At most one class has size $14$, so the red count is at most $(14\cdot169+13\cdot168)/2=2275$, leaving the required $650$. The numerical comparisons are also checked in Lean.

Every graph edge has exactly $D=n-m$ assigned red completions. It is the only graph pair of each of these triples. A cross-class pair has red degree $2(m-1)\le D$, and $D\ge n/(t-1)$ for large $t$. Giving every red triple weight $1/D$ proves that even with unrestricted choice of pairs the least total cost on the whole host is exactly
$$
b\binom m2=\frac{n(m-1)}2 .
$$
For attainment use the graph assignment and take $\tau=0$ on its used pairs and $\tau=1$ on unused pairs. The ratio to the budget tends to $K$. This is asymptotically the largest possible ratio under the graph bound, since an assignment to graph pairs always costs at most $|E(G)|$ with these threshold choices.

One can also take $b=t-1$ to attain the budget exactly, still failing the strict test. Each individual class is an enormous blue clique. The failure persists for the actual priority rule on the whole host. If a red triple has its first point earlier than the other two, those last two cannot both survive. If assigned to the last two, the later endpoint fails. If assigned to the first and last, the middle point prevents passage. If assigned to the first and middle, passage of the middle point vetoes the last. Thus a class can retain at most one vertex after the earliest outsider. The expected number before the earliest outsider is $m/(n-m+1)$ per class by symmetry. The expected retained size is at most $b+bm/(n-m+1)<t-1$ for the choice $b=\lceil t/K\rceil$ and large $t$.

## 3. A sharp cutoff for passing to a subset

Still with fixed $K>1$, now choose the least odd $b\ge t/K$ and again $n=bm\ge2^{t^2}$. Write $d=(b-1)/2$ and $\ell=\log_2 n$. There are colorings satisfying the same graph and local hypotheses for which the **largest** induced set passing the assignment criterion has size
$$
\left(\frac{2}{1-1/\sqrt{2K}}+o(1)\right)\log_2 n .
\tag{2}
$$
This formula holds for each cost separately, with the best assignment on the chosen set and with the budget recomputed there. The asymptotic is for $t\to\infty$. The parameter $t$ is unchanged on restrictions.

Orient the $b$ classes by the cyclic tournament, each class sending arrows to the next $d$ classes. Give blue to all triples on three classes. A pair in class $i$ with a singleton in $j\ne i$ gives blue exactly when $i\to j$. Inside each class take a tournament and give red to its cyclic triangles and blue to the others. This last rule uses the classical Erdős–Hajnal construction described by [Conlon, Fox and Sudakov, p. 3](https://www.its.caltech.edu/~dconlon/offdiagonal-hypergraph.pdf#page=3). The tournaments inside classes will be chosen in Section 5. The cover is again the union of the complete graphs on the classes.

**Checking all local counts.** Every six-set has at least five blue triples. For a set of at most six points, remove a largest class of size $a$ and let $v-a$ be the number of remaining points. At least $a\binom{v-a}2$ mixed triples using the removed class are blue. Indeed for another class of size $y\le a$ the two-class contribution is at least $a\binom y2$, and all three-class triples are blue. Inside the removed class at least half the triples are blue if $a\ge4$. In a tournament on four points at least two triples are transitive, as is seen by summing the numbers of pairs of out-neighbors at each vertex. Then average over four-sets.

Writing $H(a)=\binom a3$, put $f(0)=\cdots=f(4)=0$, $f(5)=4$, $f(6)=10$. Direct substitution for $1\le a\le v\le6$ gives
$$
f(v)\le \mathbf 1_{a\ge4}H(a)+2a\binom{v-a}2+f(v-a).
$$
Induction shows that $f(v)$ bounds twice the blue count from below. Averaging over six-sets now gives at least $H(v)/4\ge L(v)$ blue triples at each of the fourteen orders.

On the full host each internal pair has $dm$ forced mixed red completions. Give each mixed red triple weight $1/(dm)$ and give internal red triples zero weight. Each cross pair lies in only $m-1$ of the weighted triples. As in Section 2, the minimum cost is exactly $b\binom m2$.

## 4. What passing forces in a restriction

Suppose a set of size $N$ passes. Write $q_i$ for its class sizes, $q=\max_i q_i$ and $a_i=\sum_{j\to i}q_j$. Call $i$ good when $a_i\ge\max(q_i-1,s)$, with $s=N/(t-1)$. Give each mixed red triple with repeated good class $i$ weight $1/a_i$, and all other triples zero. A cross pair in classes $i,j$ with $j\to i$ occurs in at most $q_i-1$ weighted triples, all from this one direction. Hence the packing is legal and pays $\binom{q_i}2$ on each good class.

Let $e$ be the mass in classes that are not good. Counting arrows among those classes gives
$$
(e^2-qe)/2\le\sum_{i\ \mathrm{bad}} q_i a_i\le(q+s)e.
$$
Thus $e\le3q+2s$. Cauchy–Schwarz on the good classes and the strict budget give
$$
(N-e)^2/b-N\le2\sum_{i\ \mathrm{good}}\binom{q_i}2<N(s-1).
$$
Consequently $e>N(1-\sqrt{b/(t-1)})$. Since $K>1$ is fixed, $q\ge c_K N$ for some $c_K>0$.

**A sharper estimate.** Take a class of size $q$, let $a$ be the mass on its in-neighbors and write $R=N-q-a$. Its $\binom q2 a$ mixed red triples show $a=O_K(N/t)$ by Section 1. Thus $q-1\ge\max(a,s)$ for large $t$. Use two disjoint sets of pairs in a new packing.

* Give weight $1/q$ to each red triple with its singleton in the largest class and its repeated class an out-neighbor. The within-class load on each out-neighbor pair is one. The cross-pair load is at most $(q-1)/q$.
* Give weight $1/(q-1)$ to each red triple with its repeated pair in the largest class and singleton in an in-neighbor. Each cross pair between the largest class and an in-neighbor has load one. The within-class load is $a/(q-1)\le1$.

If the cost is $T$, Cauchy–Schwarz on the $d$ out-neighbors now gives
$$
2T\ge R^2/d-R+qa.
$$
For large $t$, $dq\ge2N$. Hence $qa$ more than pays for changing $R$ to $R+a$ in the quadratic bound, since $2Ra+a^2\le2Na$. Using $2T<N(s-1)$ we obtain
$$
(N-q)^2+dq<dNs,\qquad
q>N\left(1-\sqrt{\frac d{t-1}}\right).
\tag{3}
$$
The largest class must therefore occupy a fixed positive fraction of the passing set.

## 5. Choosing the tournaments

Plant a transitive subtournament of size $p=\lfloor2\ell\rfloor$ in one class. Independently orient every unplanted internal pair by a fair coin. A pair is planted only if both vertices belong to the prescribed subtournament.

A passing set has fewer than $N^2(s-1)/2$ red triples, so its largest class has at most $O_K(q^3/t)$ cyclic triangles. A tournament with $z$ cyclic triangles has an ordering with at most $\sqrt{2qz}$ backward arrows. Indeed repeatedly remove a maximum-outdegree vertex, placing it first among the remaining points. If at a step it has $u$ in-neighbors and $v$ out-neighbors and belongs to $c$ cyclic triangles, the sum of the outdegrees of its in-neighbors is
$$
u+\binom u2+uv-c\le uv.
$$
Thus $u(u+1)\le2c$. Every cyclic triangle is counted exactly once, and Cauchy–Schwarz bounds the sum of the $u$'s. It follows that the $q$ points have an ordering with at most $C_K q^2/\sqrt t$ backward arrows.

For fixed $\epsilon>0$ consider $q\ge(2+\epsilon)\ell$ and ordered tuples of $q$ points of a single class containing $j$ planted points. There are at most $2^q p^j n^{q-j}$ choices, and $\binom q2-\binom j2$ arrows are random. For a given order the probability of so few backward arrows is at most
$$
2^{-\binom q2+\binom j2+o(q^2)}.
$$
Indeed sum the binomial coefficients up to $C_Kq^2/\sqrt t$ in a row of length $\binom q2$. The elementary bound $\binom{M}{k}\le(\mathrm e M/k)^k$ gives logarithm $O_K(q^2\log(t)/\sqrt t+\log q)=o(q^2)$ uniformly in this range. Since $j\le2\ell$,
$$
\binom q2-\binom j2-(q-j)\ell
=(q-j)((q+j-1)/2-\ell)=\Omega_\epsilon(q^2).
$$
The factor $2^q p^j$ costs only $2^{o(q^2)}$. Summing over $j,q$ gives failure probability tending to zero. Hence we can choose tournaments for which any passing set has $q\le(2+o(1))\ell$, by taking $\epsilon$ to zero sufficiently slowly. This and (3) prove the upper bound in (2).

For the reverse inequality use the planted $p$ points and add points divided as evenly as possible among the $d$ out-neighbor classes. Choose the total size
$$
N=\left\lfloor\frac{p}{1-(1-t^{-1/3})\sqrt{d/(t-1)}}\right\rfloor .
$$
No red triple uses a pair of planted points. Every red triple present has a pair in an out-neighbor class, so the cost with an assignment to these pairs is at most
$$
\sum_{i\ \mathrm{out}}\binom{q_i}2
\le\frac12\left(\frac{(N-p)^2}{d}-(N-p)+d\right).
$$
Use $\tau=0$ on used pairs and $\tau=1$ elsewhere for the integral cost. The saving $[1-(1-t^{-1/3})^2]N^2/(t-1)$ exceeds $p+d$ for large $t$ because $N\asymp_K\ell$ and $\ell\ge t^2$. Thus the strict budget holds, giving (2). The planted points themselves are blue, so a blue $t$-clique is present throughout.

## 6. Verification

[Lean](Erdos161Loads.lean) checks the elementary cost bound for $B_s$, the fractional packing inequality for arbitrary incidence and assignment data, the local arithmetic in both constructions, the inequalities for the mass in bad classes and for (3), the triangle and backward-arrow estimates, and the simultaneous selection step of the [overlap theorem](Spread.md#2-choosing-several-vertices-per-group). The combinatorial constructions, integral bound, probabilistic arguments and asymptotics are written proofs.

After building Erdos161Doubles.olean, run

~~~sh
lake env lean -o Erdos161Loads.olean Erdos161Loads.lean
~~~

These are partial results for Erdős 161(i). They exclude one possible route to the desired clique and give another sufficient condition. They do not resolve the unrestricted question.
