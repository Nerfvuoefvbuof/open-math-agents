# A constant-term improvement to the diagonal Ramsey lower bound

**Research draft · December 15, 2026.** Lean 4.33.1 checks the bound below in `Erdos77Bounds.verified_lower` without additional hypotheses. The formal proof uses a finite version of the experiment. This exposition uses continuous weights for convenience and has not been peer reviewed. No priority claim is made.

## Statement and scope

Let $R(k)=R(k,k)$, and let all logarithms be natural. The bound for all sufficiently large $k$ is

$$
 R(k)>\frac{\sqrt2}{e}\,2^{k/2}
 \left(k+\frac12\log k+\frac12\log(2\pi)-2.967\right).
$$

[Qiyuan (Alex) Gu, version 5, Section 4](https://doi.org/10.5281/zenodo.25218092) gives the same expression with $-3-\varepsilon$ in place of $-2.967$, for every fixed $\varepsilon>0$. See also [Gu's revised preprint](https://doi.org/10.5281/zenodo.25225793). The gain is $0.033$ inside the parentheses relative to the limiting constant in that result. Both the coefficient $\sqrt2/e$ of $k2^{k/2}$ and the exponential base $\sqrt2$ are unchanged. The argument leaves [Erdős problem 77](https://www.erdosproblems.com/77) open.

The starting point is Gu's use of the Kozik–Shabanov recolouring method and the estimates for cliques with large intersections. We use finite certificates to decide all flips simultaneously. For a given certificate, there can be several choices of the last clique on a branch. A priority rule counts only a choice for which no earlier compatible replacement exists. A resampling estimate is needed because the variables outside a certificate are conditioned on avoiding other forbidden events.

## Parameters and finite certificates

Write $c=0.967$ and $N$ for the floor of the stated lower bound. Take $V=E(K_N)$. A clique $F$ denotes the full set of edges on $k$ graph vertices. We use the parameters

$$
 m=\binom k2,\quad d=\binom{N-2}{k-2},\quad
 \nu=d2^{-m},\quad
 g(a)=\int_0^1\int_0^1 e^{-art}\,dt\,dr .
$$

Fix a constant $b$ just above $e^{-c}$, with $b<0.4$, so that

$$
 2\nu<b,\qquad r=\frac{b(e^c-1+g(b))}{c}<1 .
$$

Here and below the degree condition is for all sufficiently large $k$. To see it, set $j=k-2$, $B=\frac12\log(2\pi k)-c$. Using $N\le(\sqrt2)^{k+1}(j+B)/e$, $j!\ge\sqrt{2\pi j}(j/e)^j$, and $(1+B/j)^j\le e^B$, we have

$$
 2\nu \le \frac{N^j}{j! 2^{m-1}}\le \frac{e^B}{\sqrt{2\pi j}}
 = e^{-c}\sqrt{\frac{k}{k-2}} .
$$

For the strict inequality on $r$, Taylor's upper bound yields
$g(a)\le P(a)=1-a/4+a^2/18-a^3/96+a^4/600$ for $a\ge0$. At $a=e^{-c}$ we have $0.38<a<0.4$ and $1-a(1-P(a))<c$. For instance $a/4-a^2/18>0.0869$ on this interval and $a^3/96-a^4/600\ge0$. Continuity of the polynomial bound gives the required fixed $b$. We count choices against the common real cap $d_*=b2^{m-1}$.

Each variable independently has a fair Boolean colour and an independent uniform weight in $[0,1]$. Set

$$
 p=\frac{10\log m}{m},\quad D_0=\lceil300\log m\rceil,\quad
 h=\min\{s\ge1:r^s\le m^{-5}\},\quad H=1+D_0h .
$$

Then $h=O(\log m)$ and $H=O(\log^2m)\le m$ eventually. A variable of weight at most $p$ is free. A clique is dangerous when all its non-free variables have one common colour, allowing the empty non-free set. Almost surely all weights are distinct. Only the free bits and the order among free weights are used by the certificates. Consequently the experiment for forbidden events can equally be sampled using independent Bernoulli bits and a uniform random permutation, as in the Lean file Experiment.lean. The continuous model is convenient for conditioning on individual weights.

**Flip certificate.** A node consists of a clique $F$ and a colour $a$. For every variable of $F$ initially different from $a$, attach one child certifying a flip of that variable. A node can certify a flip of $x\in F$ if $x$ is initially of colour $a$, is free and is of least weight among the initially $a$-coloured variables in $F$. Size counts all nodes with multiplicity. A flip is small if some certificate for it has fewer than $h$ nodes.

For each $S\subseteq V$, restrict every clique under consideration to those contained in $S$. Forbid the following configurations.

* **E1** is a dangerous clique with at least $D_0$ free variables.
* **E2** is a pair of distinct dangerous cliques with at least two variables in common.
* **E3** is a cycle of 3 through $H$ distinct dangerous cliques. Cyclic neighbours meet in a single variable, these variables are distinct, and non-neighbours are disjoint.
* **E4** is a root with one small child certificate for each initially opposite variable, of total size at least $h$ including the root. There is no minimum requirement at the root.
* **E5** is a root with small children as above and all initially agreeing variables non-free. The case of size at least $h$ is already covered by E4.

If neither E4 nor E5 occurs on $V$, flip exactly the variables having a small certificate. In a putative final monochromatic clique of colour $a$, every initially opposite variable would have such a certificate. By absence of E5 there is an initially agreeing free variable. The lightest initially agreeing variable then has a certificate, and this certificate is small by absence of E4. It too would have flipped, a contradiction.

**Local supports.** Every clique in a certificate is dangerous. The labels at a node are distinct because the parent label initially agrees and the child labels initially disagree with the colour of that node. Adjacent colours alternate. In the absence of E1 the number of children is less than $D_0$. Thus E4 and E5 can be restricted to trees of size at most $H$ with this child bound. Under absence of E2 adjacent cliques meet only in their common label.

If two nonadjacent nodes in a trace intersect, take a shortest such path. It has at most $2h-1$ nodes since each child tree at the root has size $<h$. Equal endpoints for a three-node path would force two incident labels equal. For longer paths equal endpoints give a shorter nonadjacent intersection with the penultimate node. Thus the endpoints are distinct and meet in just one variable. All other nonconsecutive pairs on the path are disjoint by minimality. Coincident cycle labels would give either three cliques through one variable in a triangle, violating distinct incident labels, or a chord of a longer cycle. This gives E3.

We may therefore take E4 and E5 to use only **linear** trees, meaning all cliques distinct, adjacent intersections singletons and nonadjacent intersections empty. These restricted events use the child bound and require free connecting labels. They make no additional demand on the total number of free variables. This last distinction is important for leaf replacements. The restricted and original families have exactly the same avoidance event on every $S$. Every support now has at most $L=mH$ coordinates for sufficiently large $k$.

Write $H_U$ for avoidance on $U$, $Q(U)=\Pr(H_U)$ and $z=\exp(1/m^2)$. We induct on $|S|$ to prove $Q(S)>0$ and $Q(S\setminus\{v\})\le zQ(S)$ for every $v\in S$. The empty case is immediate. During a step, for any proper subset $U\subsetneq S$ we may iterate the induction hypothesis to obtain (1) below.

## 1. A resampling estimate for independent coordinates

Let $Y=(Y_x)_{x\in V}$ have independent coordinates on a finite index set $V$. Suppose each of finitely many events has a specified support of size at most $L$, meaning that its indicator is a function of the coordinates in the support. Write $H_U$ for avoidance of all events with support contained in $U\subseteq V$, and $Q(U)=\Pr(H_U)$. Fix $U$ with $Q(U)>0$. Assume

$$
 Q(U\setminus A)\le z^{|A|}Q(U)\qquad(A\subseteq U),\qquad z\ge1. \tag{1}
$$

For $x\in U$, let $b_x(Y)$ be the probability that independently redrawing $Y_x$ from its original law produces a forbidden event supported in $U$ whose support contains $x$. The probability defining $b_x$ averages only the new draw. Set $b_x=0$ for $x\notin U$. Let $\pi$ be a probability distribution on $V$ with largest atom at most $\eta$. Let $J$ be any event with $\Pr(J\mid H_U)\ge e^{-D}$, possibly involving extra independent random marks. For every positive integer $t$ and $a\ge0$,

$$
 \mathbb E\!\left[\sum_x\pi(x)b_x(Y)\mid H_U,J\right]
 \le \frac at+e^{D-a}z^t+tL\eta+\binom t2\eta. \tag{2}
$$

**Proof.** Draw $x_1,\dots,x_t$ independently from $\pi$, independently of all data and marks. Put $A=U\cap\{x_1,\dots,x_t\}$, $B=U\setminus A$. Define $p_i$ like $b_{x_i}$, counting only supports contained in $B\cup\{x_i\}$. Take $p_i=0$ for draws outside $U$. For fixed distinct draws, each $p_i$ depends only on $Y_B$. Given $Y_B$, the probability of surviving all these individual tests is $\prod_i(1-p_i)$ by independence. Since $H_U$ requires these successes and $H_B$, for fixed distinct draws

$$
 \Pr\left(H_U,\ \sum_i p_i\ge a\right)
 \le e^{-a}Q(B)\le e^{-a} z^t Q(U).
$$

Dividing by $\Pr(H_U,J)$ bounds the conditional probability of that tail by $e^{D-a}z^t$. The average of the $p_i$ is always at most 1. The probability of repeated draws is at most $\binom t2\eta$.

To compare $p_i$ with $b_{x_i}$, fix all data, the draw $x_i$, and a replacement value that triggers an event counted by $b_{x_i}$. Choose one such support using a fixed ordering independent of the other draws. It survives the restriction to $B\cup\{x_i\}$ unless some other draw hits it. The latter probability is at most $tL\eta$. Integrating over the replacement, the other draws and the data conditioned on $H_U,J$ proves (2). $\square$

Another consequence of (1) will be useful. If $E$ depends on a set $W$ of coordinates and possibly independent extra marks, then

$$
 \Pr(E\mid H_U,J)\le e^D z^{|W\cap U|}\Pr(E). \tag{3}
$$

Indeed $E$ is independent of $H_{U\setminus W}$. Discard $J$ in the numerator and use (1).

## 2. Ramsey setting and the events covered

Let $k\to\infty$, $N=\Theta(k2^{k/2})$, $V=E(K_N)$, and let a clique $F$ mean the set of all edges on a $k$-set. Put

$$
 m=\binom{k}{2},\quad d=\binom{N-2}{k-2},\quad
 \nu=d\,2^{-m}=O(1),\quad
 \lambda=\frac{k-2}{N-2},\quad p=\frac{10\log m}{m}.
$$

Each coordinate consists of an independent fair colour and an independent uniform weight in $[0,1]$. A variable is free when its weight is at most $p$. A clique is dangerous if its non-free variables have a common initial colour. Each variable lies in $d$ cliques and two distinct variables lie together in at most $\lambda d$ cliques. We use the overlap estimate from Gu

$$
 S_{\rm ov}=\sum_{j=3}^{k-1}\binom kj\binom{N-k}{k-j}2^{\binom j2-m}
 =2^{-\Omega(k)}. \tag{4}
$$

For completeness, when $3\le j\le k/2$, the summand is at most
$2\nu k^2(k^2 2^{(j+1)/2}/N)^{j-2}$, by comparison to $\binom{N-2}{k-2}$. For $j>k/2$ it is at most $(kN2^{-(k+j-1)/2})^{k-j}$. Both ranges give exponentially small geometric tails.

Suppose each forbidden event has as support the union of at most $r_0=O(\log^2m)$ cliques and implies that all these cliques are dangerous. The supporting cliques are connected by nonempty intersections. They either intersect pairwise in at most one variable, or consist of a single pair of distinct cliques sharing several variables.

These requirements hold with $r_0=H$ for the restricted configurations above. A fixed clique satisfies E1 with probability at most $2q^m\Pr(\operatorname{Bin}(m,p/q)\ge D_0)$, where $q=(1+p)/2$. For each proposed colour, condition on every variable being free or initially of that colour. The free indicators then remain independent with probability $p/q$. The binomial tail is at most $(20e\log m/D_0)^{D_0}$. Even after multiplying by $d$, this costs $o(m^{-4})$.

It follows that $L\le mr_0$. Assume (1) for these events with $z=\exp(1/m^2)$.

## 3. A uniform estimate for many alternative leaves

Fix a set $P\subseteq V$ of size polynomial in $m$, and $s=O(\log^2m)$ distinct labels $u_i\in P$, with $P\cap U=\emptyset$. For each $i$, prescribe a colour $c_i$, a threshold $0\le w_i\le p$, and a thinning probability $0\le\theta_i\le1$. The full candidate set for $i$ consists of cliques $F$ with $F\cap P=\{u_i\}$. Write $R=F\setminus\{u_i\}$. The candidate test $C_{i,F}$ requires every coordinate of $R$ to have colour $c_i$ and weight greater than $w_i$. Its probability is

$$
 a_i=2^{1-m}(1-w_i)^{m-1}.
$$

Independently mark each candidate with probability $\theta_i$. Uniformly over all the displayed choices,

$$
 \Pr(\text{no marked candidate passes}\mid H_U)
 \le \exp\left\{-\sum_{i=1}^{s}\theta_i\,2\nu(1-w_i)^{m-1}+o(1)\right\}. \tag{5}
$$

The same assertion holds with a prescribed subfamily of $d_i$ candidates per label whenever $d_i\ge c\,d$ for a fixed $c>0$, replacing $2\nu$ by $d_i2^{1-m}$. For the full families $d_i/d=1+O(|P|\lambda)$ by the two-variable count.

### 3.1. Planting a candidate

For $0\le \tau<1$, use marks with probabilities $\tau\theta_i$ and write $J_\tau$ for absence of successful marked tests. For now suppose $\Pr(J_\tau\mid H_U)\ge e^{-D}$ with $D=\lceil\log^3m\rceil$. Start with data conditioned on $H_U,J_\tau$. For fixed $i$, choose a candidate uniformly among its $d_i$ choices. Replace the data on $R$ independently by their law conditional on passing $C_{i,F}$, leaving other data and all marks unchanged. Each new coordinate has density at most $2/(1-w_i)\le3$ relative to its independent original law.

We claim that, averaged over the candidate, except with probability $O(1/m)$ the new data satisfy $H_U$ and no *other* marked test succeeds.

**Events meeting $R$ once.** If a forbidden support hits $R$ only in $x$, whether it occurs depends on the replacement at $x$ and on untouched data. Its union with all such failures has conditional probability at most $3b_x(Y)$. Under a uniform candidate and a uniform coordinate $x\in R$, the largest atom is at most $\lambda d/((m-1)d_i)$. Take $t=m^5$, $a=2t\log z+2D+10\log m$ in (2). The expected single-coordinate risk is $O(m^{-2})$. Summing over the $m-1$ replaced coordinates costs $O(1/m)$.

**Events meeting $R$ more than once.** We give bounds for each fixed candidate. For a configuration of $\ell$ dangerous cliques with union $W$, ignore all conditions on planted coordinates. From (3) the probability is at most

$$
 e^D z^{|W|}\, 2^\ell q^{|W\setminus R|}. \tag{6}
$$

Here we assign one main colour to each clique. Each untouched variable must be free or have the specified colour, with probability at most $q$, even when several demands apply. Notice that $F$ itself cannot be a supporting clique because $u_i\notin U$.

First, a dangerous supporting clique meeting $R$ in at least two variables shares $j\ge3$ vertices with $F$. Summing (6) with $\ell=1$ costs at most $2e^D z^m m^{10} S_{\rm ov}$, using $(1+p)^m\le m^{10}$. We may henceforth assume that each supporting clique meets $R$ in at most one variable.

For a forbidden pair sharing several variables, choose its first clique through a planted variable in at most $md$ ways. If the pair shares $j\ge3$ vertices then at least $2m-\binom j2-2$ variables are untouched. Summing (6) over both cliques costs at most $16e^D z^{2m}m^{21}\nu S_{\rm ov}$.

For the other events choose a shortest path $G_1,\dots,G_\ell$ in the intersection graph of their supporting cliques between two cliques meeting distinct members of $R$. Then $2\le\ell\le r_0$. No two nonconsecutive path cliques intersect, and consecutive ones intersect in exactly one variable. The internal cliques miss $R$ by minimality. Only the two endpoint variables in $R$ occur, and the last connecting variable is different from the last planted variable. Thus the path has $\ell(m-1)-1$ untouched variables. The number of paths is at most

$$
 md\,(md)^{\ell-2}\,m^2\lambda d .
$$

The first choice uses a planted variable. At the last step choose both a connecting variable and a planted variable and use the two-variable count. Summing (6) over these paths gives at most

$$
 2m\lambda e^D\sum_{\ell=2}^{r_0}
 \bigl(4\nu m^{11}z^m\bigr)^\ell=2^{-\Omega(k)}.
$$

The same exponential estimate holds for the preceding two bounds since $\log^3m=o(k)$.

**Other candidate tests.** Only tests whose coordinates overlap $R$ can become newly successful. A different candidate $F'$ cannot equal $F$ because distinct labels lie in $P$. If they share at least three vertices, summing (3) while dropping the planted coordinates costs at most $2s e^D z^m S_{\rm ov}$. If they share exactly two vertices and a tested coordinate changes, then $F'$ contains that coordinate and its own distinct label. There are at most $sm\lambda d$ possibilities and $m-2$ untouched tested variables. The cost is at most $4sm\lambda\nu e^D z^m$. These estimates ignore the marks and are exponentially small. This proves the claim.

### 3.2. Thinning and integration

Let $f(\tau)=\Pr(H_U,J_\tau)$, a finite polynomial. Differentiating the independent mark probabilities gives

$$
 -f'(\tau)=\sum_{i,F}\theta_i
 \Pr(H_U,C_{i,F},\ \text{no other marked test passes}).
$$

For a candidate $C=C_{i,F}$, let $\epsilon_C$ be the failure probability of the planting operation above. Starting from **unconditioned** data and resampling on $R$ with the planted law produces exactly the law conditional on $C$. Restricting the starting data to $H_U,J_\tau$ thus gives the lower bound

$$
 \Pr(H_U,C,\ \text{no other marked test passes})
 \ge a_i f(\tau)(1-\epsilon_C).
$$

The tested candidate's own mark is irrelevant to the output event. Since the average of $\epsilon_C$ at each label is $O(1/m)$,

$$
 -(\log f)'(\tau)\ge (1-O(1/m))\sum_i \theta_i d_i a_i .
$$

If $f(\tau)/Q(U)$ ever falls below $e^{-D}$, monotonicity already gives the desired bound at 1 because the total intensity is $O(\log^2m)=o(D)$. Otherwise integrate from 0 to 1 and use $f(0)=Q(U)$. The error in the exponent is $O(s/m)=o(1)$. This proves (5).

## 4. Applying the estimate to leaf choices

Consider adding a variable $v$ to a set of available coordinates, and a tree event whose support $P$ contains $v$. Distinguish a single node containing $v$, freeze it if it is a leaf, and leave the root unchanged. In a linear tree at most two nodes contain $v$. For every non-root leaf other than the distinguished node, its connecting variable $u_i$ is the unique variable shared with its parent. A replacement clique meeting $P$ exactly in $u_i$, whose other variables have the leaf's initial colour and weights greater than $w_i=w(u_i)$, is a valid leaf replacement. It preserves the support condition at $v$, the parent labels, the tree shape, and the required minimum weight at every node. The replacement must also be available in the set being tested.

**Availability caveat.** Formula (5) applies directly when all candidate replacements are allowed. In an induction restricted to events with support inside a smaller set $S_0$, only candidates contained in $S_0$ may be counted. For a label with at least $c\,d$ available replacements use the subfamily version. At labels with fewer choices a tree enumeration must use the smaller number of possible original leaves instead. The probability estimate alone does not guarantee availability.

For each pair of a label and a clique assign an independent uniform priority. In the restricted family on $S$, keep only the earliest monochromatic leaf at each selected free minimum. A leaf flip can use any such earliest clique with the same label, so the sizes of the available abstract flip certificates are unchanged. To see this, induct on the certificate. If there are children, the clique has both colours and is retained. Otherwise replace the clique at the leaf and keep its variable. A trace root with children has both colours because the exclusion of E1 supplies a non-free variable. A root without children is terminal when $h>1$ and has no free variable, so it too is retained. These replacements may initially interact. The short-cycle and pair exclusions applied after replacement imply the resulting tree is linear. It must still contain $v$ because the data survive on $S\setminus\{v\}$. Thus an eligible realization exists for every priority order. The construction is insensitive to the magnitudes of the priorities, so a uniform random permutation of all label-clique pairs gives the same law.

For each chosen leaf there can be no earlier eligible competitor. Given the original priorities $\theta_i$ at the specified pairs of a fixed candidate witness, the external priorities give the independent marks in (5). In making this calculation we sum over fixed witnesses and impose the necessary absence of earlier alternatives. We do not condition on a particular witness having been chosen by the minimization. The background event $H_U$ uses $U\cap P=\emptyset$, so the original data on $P$ are independent of it.

For a leaf of a fixed witness, the weight of its designated minimum conditional on that designation has density $m(1-w)^{m-1}$ on $[0,1]$. These minima are independent across non-root leaves because their cliques are disjoint. Retain $w\le p$ when invoking (5), then extend the integral to 1 for an upper bound. For $a=d_i2^{1-m}$ the factor after averaging its uniform priority and its weight is bounded above by

$$
 \int_0^1\!\!\int_0^1 m(1-w)^{m-1}
        e^{-\theta a(1-w)^{m-1}}\,dw\,d\theta
 \ \le\ g(a):=\int_0^1\!\!\int_0^1 e^{-\theta a y}\,dy\,d\theta.
$$

Indeed $y=(1-w)^m$ is uniform and $(1-w)^{m-1}\ge y$. For $a>0$,

$$
 a g(a)=\int_0^a \frac{1-e^{-t}}t\,dt .
$$

This function is increasing. The error caused by omitting competitors intersecting the witness will be bounded in the next section.

## 5. Counting the witnesses through a given variable

For $v\in S$ we estimate the mass surviving on $S\setminus\{v\}$ and failing on $S$, divided by $Q(S\setminus\{v\})$. For any fixed support $P\subseteq S$ containing $v$, put $U=S\setminus P$. We may keep just $H_U$ in the numerator. The ratio $Q(U)/Q(S\setminus\{v\})\le z^{|P|-1}=1+o(1)$ by the induction hypothesis. All errors below are uniform for $|P|\le mH$.

For E1 the bound in Section 2 applies to the $d$ cliques containing $v$. For E2, choose the first clique to contain $v$, and sum over its intersections with the second. The cost is at most $(1+o(1))4\nu m^{20}S_{\rm ov}$, where $S_{\rm ov}$ denotes the overlap sum in (4). For a cycle on $s$ nodes, there are at most $s d(md)^{s-2}m^2\lambda d$ placements. The last clique must contain two distinct connectors, and the union has $s(m-1)$ variables. The total cost is at most

$$
 (1+o(1))\lambda \sum_{s=3}^{H}s(4\nu m^{11})^s .
$$

Thus the contribution of E1–E3 together is at most $m^{-4}$ eventually.

For E4 or E5 of size $s$ distinguish a node containing $v$. For each node $x$, write $a_x$ for its number of children and $B_x$ for its clique minus the labels of its children. These sets are disjoint, of sizes $m-a_x$, and together cover the support. The initial colours must be constant on each $B_x$, alternating with depth. This has probability exactly $2^{-(m-1)s}$ because $\sum a_x=s-1$. At each non-root node its label to its parent is the minimum of its block. Omitting the free condition for now, the product of these probabilities is at most

$$
 \prod_{x\ne\mathrm{root}}(m-a_x)^{-1}
 \le m^{1-s}\exp(2s/m).
$$

Indeed $a_x<D_0<m/2$ and $-\log(1-u)\le2u$ for $0\le u\le1/2$. For $s<h$ the root requirement contributes at most $(1-p)^{m-D_0}\le m^{-5}$. Let $w_s=m^{-5}$ for $s<h$ and $w_s=1$ otherwise. When averaging alternative leaves, retain the free condition for each tested label until after applying (5). The other block estimates are unaffected by this integration.

**Leaf count at restricted degree.** Let $\rho=g(b)\ge1-b/4>0.9$. For every non-root leaf except possibly the distinguished node, count the cliques through its label that are contained in $S$ *before* excluding intersections with the rest of the tree. Denote this number by $x d_*$, where $0\le x\le1$. No suppression is needed if $x<1/2$. Otherwise at least $d/3$ competing cliques remain after excluding extra intersections with $P$, since at most $|P|\lambda d$ are lost. Write the remaining count as $y d_*$. Then $0\le x-y\le |P|\lambda$. By Section 4, the mean factor for this leaf is bounded by $g(by)$ with a common multiplicative $1+o(1)$ for all tested leaves together. We have

$$
 xg(by)\le xg(bx)+\frac{b(x-y)}4
          \le g(b)+\frac{b|P|\lambda}{4}.
$$

The first inequality follows from $|g'|\le1/4$ on the nonnegative axis. The second uses monotonicity of $a g(a)$. Thus across at most $H$ leaves the relative error from replacing every such count by $d_*\rho$ is $1+o(1)$. This reasoning is uniform even though $P$ varies with the choices. The number $x d_*$ is fixed by the label and $S$, and the error uses only the upper bound $mH$ on $|P|$.

**Embedding and labelling.** For a fixed rooted, labelled tree with $\ell$ leaves and a distinguished node, start from the distinguished node in at most $d_*$ ways. Build away from it in the undirected tree, paying at most $m$ choices for each connecting variable and at most $d_*$ choices for the next clique. The unfrozen leaves can be placed last, after their labels are known. The preceding argument saves $\rho$ at each of them. A factor $\rho^{-1}$ suffices for a single exempt leaf, including the singleton case. To justify this bound when placements are dependent, fix all non-leaf placements and leaf labels, then bound each summand by the product of the uniform per-label estimates before summing over leaf placements.

There are $s$ choices for the root and $s$ for the distinguished node. For fixed root, overcount tree shapes by all functions from the other $s-1$ labels to the $s$ possible parents. A label outside the image is precisely a leaf for a true tree. Write $\ell(f)$ for the number of unused labels. Dividing by $s!$ is valid because each pointed realization has distinct cliques and therefore has $s!$ distinct labellings. The priority condition uses only pairs of a variable and a clique, so it survives relabelling.

Combining the counts with the colour and weight probabilities, the $m$-powers cancel and $d_*^s2^{-(m-1)s}=b^s$. Absorbing the exempt leaf and all uniform $1+o(1)$ factors into 8 gives the relative cost bound

$$
 C_s=8s\,w_s b^s
   \frac{\sum_{f:[s-1]\to[s]}\rho^{\ell(f)}}{(s-1)!}.
$$

## 6. Closing the induction

Group the parent functions by their fibre sizes. The multinomial formula gives

$$
 \frac{\sum_f\rho^{\ell(f)}}{(s-1)!}
 =\left[t^{s-1}\right]\, (e^t-1+\rho)^s
 \le c\left(\frac{e^c-1+\rho}{c}\right)^s .
$$

The inequality uses nonnegative coefficients and evaluation at $t=c$. Thus $C_s\le8s w_s r^s$. The choice of $h$ gives $w_s r^s\le m^{-5}$ in both ranges. Since $H\le m$,

$$
 \frac{Q(S\setminus\{v\})-Q(S)}{Q(S\setminus\{v\})}
 \le m^{-4}+\sum_{s=1}^H C_s \le 9m^{-3}.
$$

For $m\ge20$, $z(1-9m^{-3})\ge1$ by $e^u\ge1+u$. This proves both induction assertions. Positive survival on $V$ gives a colouring of $K_N$ with no monochromatic $k$-clique, so $R(k)>N$. Integrality removes the floor and gives the stated bound.

## Formal verification

The final theorem in `VerifiedLower.lean` uses `SimpleGraph.diagonalRamsey`. The constant written as $2.967$ has type $\mathbb R$ and is exactly $2967/1000$. The audit also checks the version written directly with two complete graphs. The statement is for all sufficiently large $k$ and supplies no explicit cutoff.

The earlier conditional reduction in `Proposed.lean` separates the two local estimates. The following results complete the proof.

* `rare_verified` bounds the contribution of E1–E3. It counts the exceptional configurations through a deleted edge and uses the degree, codegree and clique-overlap estimates.
* `FamilyBound.average` bounds the mean loss from planting an eligible competitor. The proof allows $15/m$ for a failure caused by one replaced coordinate and $5/m$ for the other ways a planting can fail. It uses the deletion ratio on the outside set and a logarithmic bound for the mean risk. `suppression_verified` converts that estimate into the bound on marked alternatives.
* `Geometry.grid_limit` transfers the estimate from independent finite scores to a uniform permutation. The proof first restricts to samples with distinct scores. Their order is uniform, and the probability of a tie tends to zero as the grid size tends to infinity. `placement_of_suppression` and `pointed_of_placement` then supply the second local estimate.

The formal proof allows a fractional loss of $20/m$ in the intensity and a factor $e^{1/10}$ in the no-success probability. It omits tests for labels with at most $2^{m-1}/m^2$ external candidates. The restricted-degree calculation and the uniform bounds on $H$ absorb those losses. These explicit choices explain why the machine-checked estimates can differ from the asymptotic presentation above. The final bound is the same.
