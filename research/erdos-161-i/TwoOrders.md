# Two orders capture the one-way Ramsey problem

The [earlier tournament family](Tournament.md#1-the-family-and-the-equivalence) has eleven orders. At the quadratic exponent it suffices to keep **22 and 23**. This leads to an equivalence for one-way concentration that allows the common destination to vary arbitrarily from one source set to the next.

## 1. Equivalent assertions

For a family $\mathcal H$ of red triple systems, write $R_3(\mathcal H,t)$ for the least size forcing a red copy (extra red triples allowed) or a blue $t$-clique. Let $\mathcal P$ mean **a 22-set with at most 439 blue triples or a 23-set with at most 511**. Let $\mathcal F$ be the eleven-order family, specified in Section 2. The following assertions are equivalent. They are not proved here.

1. $R_3(\mathcal P,t)\le 2^{O(t^2)}$.
2. $R_3(\mathcal F,t)\le 2^{O(t^2)}$.
3. For every fixed $K>1$ and $0<\epsilon<1$ there is $C$ such that the [local Ramsey assertion](Cover.md#1-statements-and-quantifiers) holds on hosts of size $n\ge 2^{Ct^2}$ under the following additional condition. There is a set $A$ of at least $n^\epsilon$ vertices such that each occurrence of $\mathcal P$ inside $A$ has at least $n^\epsilon$ common red receivers. A receiver is an outside vertex forming a red triple with every pair of the occurrence.
4. For every fixed $K>1$ there is $C$ such that the same local Ramsey assertion holds for $n\ge 2^{Ct^2}$ even just in the following special case. There are $\lceil t/K\rceil$ equal classes in a linear order. The covering graph is the union of the class cliques. A triple on three classes is blue. For two classes, the triple is red exactly when its repeated class is **earlier**. Triples within classes are unrestricted.

All statements are for sufficiently large integer $t$. In fact proving assertion 4 for just one fixed $K>1$ would suffice. This is an obstruction even to a method that rules out only *acyclic* interactions between classes. It does not say colorings violating the proposed bound exist.

## 2. From eleven orders to two

The red family $\mathcal F$ has a member on $r$ points whenever an $r$-set has at most the blue count in the middle column. The last column below gives an upper bound obtained by copying a role repeatedly until there are 22 positions.

| $r$ | Maximum blue count | Bound at 22 |
|---|---:|---:|
| 13 | 2 | 272 |
| 14 | 38 | 357 |
| 15 | 74 | 402 |
| 16 | 110 | 420 |
| 17 | 146 | 422 |
| 18 | 182 | 413 |
| 19 | 225 | 406 |
| 20 | 295 | 429 |
| 21 | 367 | 439 |
| 22 | 439 | 439 |
| 23 | 511 | Already in $\mathcal P$ |

For a pattern on $r$ positions with $m$ unspecified triples and all others required red, choose a position lying in at most $\lfloor3m/r\rfloor$ unspecified triples, by averaging. Repeat it once. Retain the requirements away from the role and impose each red requirement using it on both copies separately. Triples involving both copies are unrestricted. Thus the new number of unspecified triples is at most
$$
f_r(m)=m+\lfloor3m/r\rfloor+r-1.
$$
Apply this *monotone* recurrence from the starting count in each row. Intermediate counts need not meet the intermediate family thresholds. In particular the last step from 21 gives $367+52+20=439$. [Lean](Erdos161OneWay.lean) checks the choice by averaging, monotonicity and all nine nontrivial rows.

**Ensuring that copies can be made distinct.** Let $M=R_3(\mathcal F,t)$ and $n=M^{20000}$. Suppose an $n$-vertex coloring has no blue $t$-clique. Every $M$-set contains some labeled red pattern from the finite family. By choosing a uniform $M$-set and using a union bound over the patterns and their placements, some pattern has success probability at least $1/(B M^{23})$ on a uniform ordered injection, with $B$ an absolute constant. The probability on independent draws, requiring distinctness, is therefore at least $p=1/(2B M^{23})$ for large $M$.

If its order is 22 or 23 we are done. Otherwise fix its sequence of role choices from the finite calculation above. Upon copying, conditional on the other roles, both new choices give the old success event independently. The probability of the joint event is at least the square of the previous probability by averaging. We require all the inherited events and at the end subtract the probability of any collision. The resulting lower bound is at least
$$
p^{2^9}-\binom{22}2/n>0
$$
for sufficiently large $M$, since $23\cdot512<20000$. This proves
$$
R_3(\mathcal F,t)\le R_3(\mathcal P,t)\le R_3(\mathcal F,t)^{20000}
$$
for large $t$. The first inequality is containment. Thus assertions 1 and 2 are equivalent.

## 3. Common red receivers

Suppose assertion 1 holds. Every member of $\mathcal P$ contains a complete red four-set. Otherwise every five-set must contain at least three blue triples because each blue triple lies in only two of its five four-sets. Averaging would give a blue fraction at least $3/10$, too high at either order. Thus $R_3(4,t)\le R_3(\mathcal P,t)$.

In assertion 3 take $C$ so large that $n^\epsilon\ge R_3(\mathcal P,t)$. In the absence of a blue $t$-clique there is an occurrence of $\mathcal P$ in $A$, and four of its common receivers form a red clique. The number of blue triples on the resulting set is at most
$$
439+22\binom42=571<572,\qquad\text{or}\qquad
511+23\binom42=649<650,
$$
a contradiction. This proof uses only the 26- and 27-tests. In fact under assertion 1, in any such coloring with no blue $t$-clique **each** occurrence of $\mathcal P$ must have fewer than $R_3(4,t)$ common receivers.

Assertion 3 implies assertion 4 by using the first class as $A$ and, for example, $\epsilon=1/2$. The union of later classes supplies common receivers for every pair there. The graph density is below $K/t$.

## 4. The converse with no cycles

Assume assertion 2 fails. Fix **any** $K>1$, choose an integer $d>1/(1-1/K)$, let $t=du$ and $b=\lceil t/K\rceil$. There are arbitrarily large $u$ and colorings on $m\ge 2^{D u^2}$ points, with $D$ as large a fixed constant as desired, avoiding $\mathcal F$ and blue $u$-cliques. Take $b$ copies, and impose exactly the ordered rule of assertion 4. The covering density is $(m-1)/(bm-1)<1/b\le K/t$. No blue set can repeat two classes. A blue clique thus has fewer than $b+u<t$ points for large $u$.

Here are details of the local tests so the order of the classes is explicit. For $v$ chosen points sort the nonzero class sizes in nonincreasing order $r_1,\ldots,r_j$, and put $s_i=\sum_{p>i}r_p$. Inside a class use the lower bound $\lambda_r$ of one more than the middle column of Section 2, zero for $r<13$ and $\lceil512\binom r3/\binom{23}3\rceil$ for $r>23$ by averaging. The blue count is at least
$$
\sum_i \left(\lambda_{r_i}+r_i\binom{s_i}2\right).
$$
Indeed for two classes with $r_i\ge r_p$ the contribution is at least $r_i\binom{r_p}2$ in either order. All triples on three classes are blue. This is the [tournament count at successor load zero](Tournament.md#3-charging-a-main-group), valid also for the transitive order. Its [finite partition check](check_oneway.py) gives the required fourteen bounds. Thus for any proposed $C$ one may use $D>C d^2$ and contradict assertion 4. This finishes the equivalence.

The unconditional [one-layer bound](OneWay.md#1-what-counts-as-a-layer) gives $R_3(\mathcal P,t)\le 2^{O(t^3\log t)}$ by the same three-role argument **with one adjustment**. A $\mathcal P$-free coloring has at least 512 blue triples on every 23-set. In Sections 2–3 of that argument, the copied 23-set already has at most 510 blue triples, so the receiver step and the local tests are unnecessary. The bound transfers to $\mathcal F$ by containment. Removing the extra factor of order $t\log t$ in this exponent remains open here.

