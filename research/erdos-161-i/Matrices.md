# A necessary pattern of link graphs in any failure

This written argument gives a second growing-interval theorem. Here VC dimension measures the family of **all link graphs on the set of pairs**. The [first theorem](Traces.md) measured neighborhoods within each individual graph.

For vertices $z$, put $L_z=\{\{w,y\}:c(\{w,y,z\})=\mathrm{red},\ |\{w,y,z\}|=3\}$. Say that a collection $E$ of pairs is shattered if every subset of $E$ occurs as $L_z\cap E$. Let $D_2\ge1$ be an upper bound on the largest size of such a collection.

**Theorem.** For fixed integer $a\ge2^{42}$, $A=aT^2$, $N\ge2^A$, if $D_2=o(T^2)$, then for all sufficiently large $T$ there is one color with
$$
s q_s+2s q_{2s}\le0.55AT
\quad\text{at every positive integer}\quad
s\le\frac a{250}\log_2(T^2/D_2)
$$
for every choice of optimizers. This statement also holds with omissions in place of local averages.

In the other direction, failure at a slowly growing cutoff forces a single collection of $T^{2-o(1)}$ pairs on which **every** color prescription has at least $2^{T^2/2}$ different extensions by a third vertex. The pairs lie between two disjoint sets. For every auxiliary pair labeling of the indicated size, the proof can fix the labels from the third vertex to each endpoint before the binary prescription is chosen. The proof selects these label values. The unrestricted problem remains open. Large dimension alone does not rule out a monochromatic set.

## 1. A failed row selection

Write $n_0=T^2$ and use base-two logarithms. Let $d$ be an integer tending to infinity with $d\le(\log T)/24$, and put
$$
m=\lceil T/d\rceil,\qquad R=2^{4d},\qquad L=R^3m,\qquad H=RL,\qquad K=\lfloor ad/5\rfloor.
$$
Suppose no color satisfies the bound for all starts $s\le K$. By the [finite cover argument](Traces.md#1-finite-counting-theorem) applied just to the error guarantee, some set $V$ of $2^{n_0}$ vertices contains no $T$-set with at most $T^2(m-1)$ errors in either color. Indeed (1) there holds with $B=n_0$ since $K(m-1)/T\le a/5$ and $1+1/6+a/5<a/4$. This step uses only the deduction from the cover, without imposing a link hypothesis.

Put
$$
\Delta=\frac{n_0}{4R},\qquad h=\left\lfloor\frac{\Delta}{4L}\right\rfloor,\qquad
\ell=\left\lfloor\frac{\Delta}{32H}\right\rfloor .
$$
We have $R\le T^{1/6}$, $H=\Theta(R^4T/d)$, $h=\Theta(Td/R^4)$ and $\ell=\Theta(Td/R^5)$. In particular $h\gg\log T$, $\ell\to\infty$, $h\le H$ and $H=o(\Delta)$.

Allow any auxiliary labeling $\lambda$ of the pairs with $q$ labels, where $\log q\le h/8$. One label suffices for the stated theorem. Order $V$ and start with pool $U=V$ and empty earlier rows. Write $S$ for the union of earlier rows, so $|S|\le H$. Split the pool into its first half $I$ and last half $Z$ with sizes differing by at most one. At $y\in I,z\in Z$ record
$$
p(y,z)=\left(\lambda(y,z),\ (c(\{w,y,z\}))_{w\in S}\right).
$$
There are at most $q2^H\le 2^{2H}$ records. Seek a set of $L$ vertices of $I$ and a subset of $Z$ of size at least $2^{-\Delta}|U|$ such that the record is constant on their product. If successful, make those $L$ vertices a new row and use the retained subset of $Z$ as the next pool.

Success $R$ times is impossible by [selection from rows](Rows.md#selecting-parts-from-the-rows), which would give the forbidden $T$-set in $V$. Stop at failure. We still have $|U|\ge2^{3n_0/4}$. For each $w\in S$, its labels to all of $I\cup Z$ coincide, since it came from an earlier row.

## 2. Large subsets cannot concentrate on a record

For **every** $Z'\subseteq Z$ with $|Z'|\ge 2^{-\Delta/4}|Z|$, fewer than $2^{-h}|I|$ vertices $y$ have even one record occurring on a fraction at least $2^{-h}$ of $Z'$.

Indeed otherwise some common record $p$ works for a set $I'$ of at least $2^{-h-2H}|I|$ vertices. Averaging gives at least a $2^{-h-1}$ fraction of $Z'$ on which a fraction at least $2^{-h-1}$ of $I'$ has that record. For each such $z$, a uniform sample of $L$ distinct vertices of $I'$ has probability at least $2^{-(h+2)L}$ of using only this record. This follows by sampling without replacement since $2^{-h-1}|I'|\ge 2L$ for large $T$.

Some sample therefore has at least
$$
|U|\,2^{-2-\Delta/4-h-1-(h+2)L}>|U|\,2^{-\Delta}
$$
common extensions with constant record, contradicting failure. The strict inequality uses $hL\le\Delta/4$, $L=o(\Delta)$ and $h=o(\Delta)$.

## 3. Fixing all columns before the prescription

We choose distinct $y_1,\ldots,y_\ell$ in $I$ successively. After $j$ choices partition $Z$ by its record strings $(p(y_i,z))_{i\le j}$. There are at most $2^{2Hj}\le2^{\Delta/16}$ classes. The total fraction in classes smaller than $2^{-\Delta/4}|Z|$ is at most $2^{-3\Delta/16}$.

On each remaining class, Section 2 excludes at most a $2^{-h}$ fraction of possible next columns. Weighting by class size and averaging over unused $y$ gives one next column for which the excluded classes together have mass at most $2^{1-h}$. The factor two allows for already used columns. On every other large class all children have relative size at most $2^{-h}$.

Over the $\ell$ steps the fraction of $z$ ever in a small or excluded class is at most $\ell(2^{1-h}+2^{-3\Delta/16})=o(1)$. Also discard final classes smaller than $2^{-\Delta/4}|Z|$. Every remaining class has size at most $2^{-h\ell}|Z|$, so there are at least $2^{h\ell-1}$ different record strings, each supported by at least $2^{-\Delta/4}|Z|\ge 2^{n_0/2}$ vertices.

Pigeonhole their label strings at a cost of at most $q^\ell$. There remain at least $2^{h\ell/2}$ distinct binary matrices on $S\times Y$, where $Y=\{y_1,\ldots,y_\ell\}$ is fixed, with common labels to $Y$ and to $S$. Each matrix still has at least $2^{n_0/2}$ extensions. On any shattered set of cells, every prescription inherits at least that many extensions. The labels to each fixed vertex stay the same for all prescriptions.

## 4. Quantitative shattering

The matrices are functions on at most $H\ell$ coordinates. We claim they shatter a set of at least
$$
k_0=\left\lfloor\frac{h\ell}{128d}\right\rfloor
=\Omega\left(\frac{T^2d}{R^9}\right)
$$
cells. Otherwise the [Sauer–Shelah estimate](Traces.md#2-choosing-the-parameters) bounds their number by $(eH\ell/k_0)^{k_0}$, adding dummy coordinates if necessary. For large $T$, $k_0\ge h\ell/(256d)$ and
$$
\log(eH\ell/k_0)\le \log(256e d H/h)\le32d+O(1)
$$
since $H/h=O(R^8/d^2)$ and $R=2^{4d}$. This gives fewer than $2^{h\ell/2}$ matrices, a contradiction.

In particular if $d=o(\log T)$ then $k_0=T^{2-o(1)}$. More generally, put $G=T^2/D_2\to\infty$ and choose $d=\lfloor(\log G)/48\rfloor$. This tends to infinity and is at most $(\log T)/24$. Then $R^9\le G^{3/4}$, so
$$
k_0/D_2=\Omega(dG^{1/4})\longrightarrow\infty.
$$
Failure would contradict the dimension bound. Since eventually $d\ge(\log G)/50$, the range $s\le a\log(G)/250$ follows. This proves the theorem.

The proof also works if the dimension bound is imposed only on prescriptions admitting $2^{T^2/2}$ extensions each, with all labels from the extension vertex to each endpoint fixed in advance. This uses the same preassigned labeling throughout, with label values selected by the proof and subject to $\log q\le h/8$ at the chosen $d$.

## 5. A rectangular variant

There is a second conclusion at the same failed step. It gives a **complete** rectangle of cells, at the cost of allowing the second set of vertices to depend on the prescribed matrix. We give details for $d=o(\log T)$, $d\to\infty$.

Fix a record $p$. If a fraction $\beta$ of $z\in Z$ have record $p$ on at least $2^{-h}$ of $I$, averaging a random sample of $L$ distinct vertices in $I$ gives at least $\beta |Z|2^{-(h+1)L}$ common extensions with that record for some sample. Failure implies $\beta\le 4\cdot 2^{-\Delta+(h+1)L}$. Summing over at most $2^{2H}$ records shows that for at least half of $Z$ every record has frequency less than $2^{-h}$ in $I$.

For each such $z$ the records of frequency at least $1/(2q2^H)$ account for at least half of $I$. There are at least $2^{h-1}$ of them. Choosing a common label leaves at least $2^{h/2}$ distinct vectors on $S$ for this $z$. They shatter at least $\lfloor h/(4\log(H+1))\rfloor$ coordinates by the same binomial bound, since the number of subsets of size at most $k$ is at most $(H+1)^k$ for $k\ge1$. Retain a subset $W$ of these coordinates in one earlier row of size at least $\lfloor h/(8R\log(H+1))\rfloor$. The labels from $W$ to $I\cup Z$ are now all equal.

Pigeonhole $W$ and the selected label over at most $q2^H$ choices. This leaves at least $2^{2n_0/3}$ vertices $z$ for large $T$. Each required column on $W$ occurs with that label on at least $1/(2q2^H)$ of $I$ for each such $z$. For any prescribed binary matrix on $W$ with $b=\lfloor n_0/(32H)\rfloor$ columns, a random ordered sample of $b$ distinct vertices from $I$ therefore realizes it with probability at least $2^{-b(H+\log q+2)}$ per retained $z$. Some sample realizes it for at least $2^{n_0/2}$ common extensions. Both dimensions are at least $T^{1-o(1)}$.

Section 3 fixes both sets of vertices and allows arbitrary patterns on many cells. Section 5 fills every cell, with the chosen column vertices allowed to vary. Neither conclusion alone forces the required almost monochromatic $T$-set.
